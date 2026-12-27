import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s34358 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 846777894947979284) (lf 57349)) (node (lf 319523) (lf 1080971125435793466) (lf 319523) (lf 319523)) (node (lf 50033081294923) (lf 7527172400960118521908) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584194637) (lf 122606955757610) (lf 7584194637) (lf 7584194637))) (node (node (lf 1138699) (lf 3424599) (lf 945857082320945188) (lf 1138699)) (node (lf 16040452263) (lf 819738698689216528) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 8043708267617806041160) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028083) (lf 12819333228) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182728842672787832836) (lf 3473789) (lf 828755796099006506) (lf 10182728842672787832836)) (node (lf 135802102669463) (lf 1135030259721961488) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956382669815962) (lf 828737104602660872) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 1098993765584724050) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361547) (lf 1080971123154092056) (lf 945857084065988664) (lf 10537361547)) (node (lf 175930450837536) (lf 8855419023669752184856) (lf 175930450837536) (lf 175930450837536)) (node (lf 7852564549) (lf 122607492284452) (lf 7852564549) (lf 7852564549)) (node (lf 17249018081) (lf 9002839845076273135624) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1335431) (lf 3424567) (lf 7453367392674450538516) (lf 1335431)) (node (lf 11745419399) (lf 1080973872671359048) (lf 11745419399) (lf 11745419399)) (node (lf 8634058123378647646346) (lf 9150512901047276126260) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943791) (lf 1004413779524010034) (lf 16040943791) (lf 16040943791))) (node (node (lf 13758603397) (lf 3375457) (lf 1044942872669356068) (lf 13758603397)) (node (lf 102816619602099) (lf 1008892084880637968) (lf 102816619602099) (lf 102816619602099)) (node (lf 1761367) (lf 9298239987019668127816) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 1044942878508122180) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147990677) (lf 107214463729680) (lf 945849386410852394) (lf 12147990677)) (node (lf 3825639449) (lf 9297942723055982067736) (lf 3825639449) (lf 3825639449)) (node (lf 794719) (lf 105012488142856) (lf 794719) (lf 794719)) (node (lf 14020102025498824900700) (lf 1099005867393450088) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 103914386186389) (lf 1135014318951071772) (lf 111063291756618) (lf 103914386186389)) (node (lf 97926681079912863791333380) (lf 9150404801462079504412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 122609640030244) (lf 15638257863) (lf 15638257863)) (node (lf 3383707) (lf 7453376393276635529224) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 1044916484659019796) (lf 13221568645)) (node (lf 127555698213000) (lf 1008919572671742019) (lf 127555698213000) (lf 127555698213000)) (node (lf 43435743043599) (lf 8265042165009354391606) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974511) (lf 891813887665029176) (lf 1974511) (lf 1974511))) (node (node (lf 11745222795) (lf 3309929) (lf 134148203970596) (lf 11745222795)) (node (lf 64324987412517) (lf 1116991671687872528) (lf 64324987412517) (lf 64324987412517)) (node (lf 2040023) (lf 8265105228598277226574) (lf 2040023) (lf 2040023)) (node (lf 70926621122665) (lf 122608834805830) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429642887) (lf 123151745048592) (lf 7305793456577180106802) (lf 14429642887)) (node (lf 1414197357163462698) (lf 8855256894083166552088) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 843877) (lf 860288693830090772) (lf 843877) (lf 843877)) (node (lf 909407) (lf 828737101985251336) (lf 909407) (lf 909407))) (node (node (lf 1319067) (lf 981891933230809140) (lf 909834883042984004) (lf 1319067)) (node (lf 127007486189767) (lf 8855446047466539712540) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196226605860044872) (lf 1004403883113906214) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3326229) (lf 747678904554389524) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355835527) (lf 3244363) (lf 93464662720548) (lf 13355835527)) (node (lf 164933992267812) (lf 1135026963804553306) (lf 164933992267812) (lf 164933992267812)) (node (lf 16174915785) (lf 7600959380553625829434) (lf 16174915785) (lf 16174915785)) (node (lf 16577880275) (lf 1098979471933562936) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 3277173) (lf 1044938478783889446) (lf 5570453523)) (node (lf 134702859493557) (lf 1135017065582231568) (lf 134702859493557) (lf 134702859493557)) (node (lf 1117015867253129368) (lf 9298276029010826690656) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17249018089) (lf 1044957722653294666) (lf 17249018089) (lf 17249018089))) (node (node (lf 88520954912905) (lf 900803493190197272) (lf 103366441926712) (lf 88520954912905)) (node (lf 9224227824150619963546) (lf 7896125281440327368728) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 105013293318164) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 846770197561163784) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 2214830105) (lf 981891933365026870) (lf 1044946171204436042) (lf 2214830105)) (node (lf 128106595147973) (lf 8043681231726390607918) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742795) (lf 860285396771553322) (lf 7315742795) (lf 7315742795)) (node (lf 3473695) (lf 9002758786880050085908) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 548869) (lf 3359023) (lf 8560117993903508357140) (lf 548869)) (node (lf 1400995) (lf 918844288233209928) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385855918146) (lf 8265042163909842763828) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211051) (lf 93465736896554) (lf 7584211051) (lf 7584211051))) (node (node (lf 5033385995) (lf 3359067) (lf 1098979471933243428) (lf 5033385995)) (node (lf 8781505959233624260750) (lf 927825091356721168) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 9298086864632337252424) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662517) (lf 134153036005471) (lf 16443662517) (lf 16443662517))) (node (node (lf 10182836931263069331460) (lf 3408255) (lf 891816091721449514) (lf 10182836931263069331460)) (node (lf 7010591510958326464662) (lf 7379400274593406222360) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605901) (lf 1004410478170505224) (lf 68725718605901) (lf 68725718605901)) (node (lf 9298289549712696230074) (lf 127558314950748) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111123) (lf 878300893853155356) (lf 891820490975920196) (lf 14698111123)) (node (lf 565315) (lf 9150593950447406153752) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 14966816804) (lf 15638241477) (lf 15638241477)) (node (lf 3187075) (lf 945859284968292360) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3359035) (lf 9002893894868871446548) (lf 1597579)) (node (lf 127005338427527) (lf 1135017065582231587) (lf 127005338427527) (lf 127005338427527)) (node (lf 59928551710789) (lf 8265123228703135580212) (lf 59928551710789) (lf 59928551710789)) (node (lf 8855513644349823500462) (lf 122607492628530) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13691486346) (lf 3490145) (lf 1044943972181000228) (lf 13691486346)) (node (lf 102816619585683) (lf 918829986595848208) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104422856248672278) (lf 9150512914241415659596) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986667575) (lf 107759388057668) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910035) (lf 107214866432016) (lf 1044928579286925354) (lf 1677910035)) (node (lf 11511308765289750364184) (lf 7600869289869380583448) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1843423) (lf 1098953083654496264) (lf 1843423) (lf 1843423)) (node (lf 1153060609606975676) (lf 6567707497755597504520) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12684894365) (lf 918841538044854318) (lf 115461338267730) (lf 12684894365)) (node (lf 15369609413) (lf 8265042150715703230492) (lf 15369609413) (lf 15369609413)) (node (lf 16577781959) (lf 127556167467044) (lf 16577781959) (lf 16577781959)) (node (lf 3293449) (lf 9002902895471056437256) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3260741) (lf 801731996492808228) (lf 1006706695)) (node (lf 7181131819) (lf 1117005970372755534) (lf 7181131819) (lf 7181131819)) (node (lf 16040714443) (lf 9150503894947532996662) (lf 16040714443) (lf 16040714443)) (node (lf 1990771) (lf 945860937456959544) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 3309933) (lf 846770199574429734) (lf 13892968591)) (node (lf 64325255864341) (lf 1116992771199516688) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101255833) (lf 9150593980134220103758) (lf 15101255833) (lf 15101255833)) (node (lf 13872528070710259515448) (lf 108864469827654) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13745439023113) (lf 131954482479120) (lf 8560181060790966075442) (lf 13745439023113)) (node (lf 103916399648923) (lf 7527109335172172431384) (lf 103916399648923) (lf 103916399648923)) (node (lf 942183) (lf 882810540257738772) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 945830694041714696) (lf 2105583) (lf 2105583))) (node (node (lf 1826977) (lf 1080962877555081268) (lf 1044942872938086468) (lf 1826977)) (node (lf 7896134315035445444742) (lf 9298275991627431346204) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712016103) (lf 1004411579695415334) (lf 16712016103) (lf 16712016103)) (node (lf 3473689) (lf 103364025417748) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 828760191729549348) (lf 7305658333200028598407)) (node (lf 1433647) (lf 1117015863829921888) (lf 1433647) (lf 1433647)) (node (lf 131955221430472) (lf 8265060181606887161914) (lf 131955221430472) (lf 131955221430472)) (node (lf 16309182643) (lf 122608701374532) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 3375481) (lf 882796793678037030) (lf 12013723795)) (node (lf 1098979476296319124) (lf 1117004865827602448) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 50033349713947) (lf 860268901815189512) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056315) (lf 1098989367538212938) (lf 2056315) (lf 2056315))) (node (node (lf 12416393365) (lf 927825091356811288) (lf 7748515317645549535288) (lf 12416393365)) (node (lf 139100906021021) (lf 9150503878454858579992) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925315) (lf 1044916484390510612) (lf 1925315) (lf 1925315)) (node (lf 8658067553) (lf 6789203534629336137736) (lf 8658067553) (lf 8658067553))) (node (node (lf 2214797329) (lf 1080971125167358006) (lf 1098993765584830546) (lf 2214797329)) (node (lf 13490512009) (lf 8265060175009817395246) (lf 13490512009) (lf 13490512009)) (node (lf 16040943819) (lf 103365502296106) (lf 16040943819) (lf 16040943819)) (node (lf 3195173) (lf 7231889370199221420052) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162419) (lf 891816090245054484) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 927851487487967304) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 7896125296833490157620) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960527) (lf 1004403883919212594) (lf 7449960527) (lf 7449960527))) (node (node (lf 1400971) (lf 3539291) (lf 115461338054692) (lf 1400971)) (node (lf 32439284441139) (lf 1080947480969019408) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443400389) (lf 8265123239698251857992) (lf 16443400389) (lf 16443400389)) (node (lf 16712114357) (lf 1004411581708681284) (lf 16712114357) (lf 16712114357))) (node (node (lf 10537312403) (lf 113262784528419) (lf 103365502402602) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 9150287705672744402968) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555702301) (lf 945860934235734024) (lf 53332555702301) (lf 53332555702301)) (node (lf 70926889558125) (lf 134153237332060) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8043618171440365453450) (lf 927848736091652124) (lf 1044942878306795588) (lf 8043618171440365453450)) (node (lf 1614019) (lf 9298275989428408090648) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 108864469516324) (lf 7449944167) (lf 7449944167)) (node (lf 3260675) (lf 1098981672299167752) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 909808494763917332) (lf 1409359877)) (node (lf 1908903) (lf 963882483530252364) (lf 1908903) (lf 1908903)) (node (lf 1495254456089550922) (lf 9150593965840568942644) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 13577380161132323242088) (lf 1098983324385181746) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140973579) (lf 3195235) (lf 1044946171204288548) (lf 1140973579)) (node (lf 8929043885775664726162) (lf 819754091852234768) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134423) (lf 8265123241897275113548) (lf 14430134423) (lf 14430134423)) (node (lf 16577880279) (lf 1099000917779185732) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838921751) (lf 112161125400592) (lf 8560118010396182773810) (lf 5838921751)) (node (lf 12416639129) (lf 9150395792063801491480) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 122605478903828) (lf 1843297) (lf 1843297)) (node (lf 140754468896956) (lf 7305577260705321746440) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 270359) (lf 1008913530592428078) (lf 134153036005468) (lf 270359)) (node (lf 56630687899719) (lf 7896125283639350624284) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 7248535588) (lf 1908841) (lf 1908841)) (node (lf 3440913) (lf 945830694713180168) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2617368583) (lf 3211591) (lf 1044926379994693668) (lf 2617368583)) (node (lf 129204361715851) (lf 1080981569252753494) (lf 129204361715851) (lf 129204361715851)) (node (lf 8781650092016033906830) (lf 8265105215404137693238) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896947) (lf 122607895281720) (lf 7986896947) (lf 7986896947))) (node (node (lf 149535729000462) (lf 3408241) (lf 846774597621006374) (lf 149535729000462)) (node (lf 11363716797751741415444) (lf 1135009369000722448) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 2040033) (lf 8265123247394833252438) (lf 2040033) (lf 2040033)) (node (lf 16712130805) (lf 1098987168514957382) (lf 16712130805) (lf 16712130805))) (node (node (lf 31338296188937) (lf 138551552344080) (lf 945853785531105330) (lf 31338296188937)) (node (lf 138001394393243) (lf 7600959361861928157208) (lf 138001394393243) (lf 138001394393243)) (node (lf 942115) (lf 891794096455729172) (lf 942115) (lf 942115)) (node (lf 2056431) (lf 1098953083654012936) (lf 2056431) (lf 2056431))) (node (node (lf 1826971) (lf 1135006073083625524) (lf 8560199086184591867974) (lf 1826971)) (node (lf 1646665) (lf 8264952088618760306734) (lf 1646665) (lf 1646665)) (node (lf 16712016101) (lf 91265841201190) (lf 16712016101) (lf 16712016101)) (node (lf 3375389) (lf 81370034765844) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40133315338245) (lf 3490127) (lf 909824986230177828) (lf 40133315338245)) (node (lf 1360112928808026126) (lf 1117024659922944112) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1728595) (lf 7600977402648716738632) (lf 1728595) (lf 1728595)) (node (lf 66528306159669) (lf 115461540249682) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14161436819) (lf 3473785) (lf 91266713616422) (lf 14161436819)) (node (lf 31339772796967) (lf 1117005965339246608) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825607806998102042) (lf 74773166325768) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389615675) (lf 122609640112210) (lf 8389615675) (lf 8389615675))) (node (node (lf 6789122479188201341064) (lf 963853888912646168) (lf 9002893914660080746552) (lf 6789122479188201341064)) (node (lf 1135011022429913244) (lf 8855364980474223640600) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1876069) (lf 122605479493652) (lf 1876069) (lf 1876069)) (node (lf 1056889) (lf 8560090965708674318344) (lf 1056889) (lf 1056889))) (node (node (lf 6509830161) (lf 900827140340645946) (lf 6509830161) (lf 6509830161)) (node (lf 15638012101) (lf 9298276001523035996206) (lf 15638012101) (lf 15638012101)) (node (lf 15772246187) (lf 1004410480452206634) (lf 15772246187) (lf 15772246187)) (node (lf 3326245) (lf 9002776801278559600660) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335429) (lf 3326259) (lf 1044938477575929876) (lf 1335429)) (node (lf 10847144907794593103878) (lf 1008916278633300040) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314800843) (lf 9150503893848021368884) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 882803389875388466) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476885643) (lf 3277149) (lf 134153036005412) (lf 11476885643)) (node (lf 92484965266054652776169490) (lf 837755296490422288) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1613973) (lf 8855446071655795523656) (lf 1613973) (lf 1613973)) (node (lf 16443547829) (lf 945863680263340100) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537345173) (lf 89620666875920) (lf 882798991627550762) (lf 10537345173)) (node (lf 66524279136309) (lf 7379481339386699038744) (lf 66524279136309) (lf 66524279136309)) (node (lf 12839492374438441861148) (lf 122604674056200) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 14020102025499227619436) (lf 127550597431391) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1279039888305635348) (lf 1008913529384468508) (lf 108864268501062) (lf 1279039888305635348)) (node (lf 1613893) (lf 7527082315773431414812) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 111057050353700) (lf 7449927719) (lf 7449927719)) (node (lf 3326211) (lf 882780299929878536) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 945837292856688660) (lf 4630683653)) (node (lf 1515657) (lf 963883583041880142) (lf 1515657) (lf 1515657)) (node (lf 13758980293) (lf 9298276004821570879540) (lf 13758980293) (lf 13758980293)) (node (lf 1657395039200723048) (lf 882810542673657912) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301723147) (lf 3342691) (lf 1044950569250865188) (lf 5301723147)) (node (lf 31339638579237) (lf 963869282075574288) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116066455) (lf 9150593979034708475980) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 945864786217418822) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429659287) (lf 117658683621392) (lf 103366039142450) (lf 14429659287)) (node (lf 16711622809) (lf 7527091320773662916632) (lf 16711622809) (lf 16711622809)) (node (lf 1585337444088922144) (lf 1004396185324437524) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056863) (lf 9002677715489687502856) (lf 1056863) (lf 1056863))) (node (node (lf 221199) (lf 900818886352986164) (lf 7453376426261984362564) (lf 221199)) (node (lf 98530627489893313900199942) (lf 9298077833243826683932) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 134155384815652) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178773) (lf 74774039199752) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 828755793682972708) (lf 10134560903)) (node (lf 1053944578863022218) (lf 1008926174237950042) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101190345) (lf 9298167919530025418806) (lf 15101190345) (lf 15101190345)) (node (lf 16577896691) (lf 105015709368376) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 3506545) (lf 828753598149492774) (lf 3422724115)) (node (lf 103915996995733) (lf 981894675969933328) (lf 103915996995733) (lf 103915996995733)) (node (lf 2039961) (lf 9298239996915272777818) (lf 2039961) (lf 2039961)) (node (lf 17249018101) (lf 111063492952138) (lf 17249018101) (lf 17249018101))) (node (node (lf 101715094462613) (lf 878301993096364056) (lf 1098976173398786098) (lf 101715094462613)) (node (lf 138001260044443) (lf 8855337958876459368472) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990885) (lf 1004413777510744084) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 7748380183268449107976) (lf 2023647) (lf 2023647))) (node (node (lf 1564815) (lf 900827140072210486) (lf 1044943972449714246) (lf 1564815)) (node (lf 57729259970569) (lf 7379535394676855488558) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016073) (lf 105014501408806) (lf 16712016073) (lf 16712016073)) (node (lf 3490077) (lf 6789149498030877360148) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205143287027277828) (lf 3277139) (lf 103366441500708) (lf 9740205143287027277828)) (node (lf 11745452199) (lf 1135043458626453624) (lf 11745452199) (lf 11745452199)) (node (lf 12470512453668972421186) (lf 8855355999663247949896) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936103172250681396) (lf 12617244764) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 29138736029715) (lf 3219847) (lf 9002812842170206535722) (lf 29138736029715)) (node (lf 101717107957927) (lf 1080983764853276688) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126021967331868874) (lf 860280996443275272) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16980599019) (lf 115461539594322) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959644171) (lf 1008889885857439768) (lf 9002902921859335503928) (lf 3959644171)) (node (lf 1564855) (lf 8265105198911463276568) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 91265840758820) (lf 7047258149) (lf 7047258149)) (node (lf 17249050873) (lf 7305739390291907379208) (lf 17249050873) (lf 17249050873))) (node (node (lf 15100813465) (lf 981891933633462330) (lf 15100813465) (lf 15100813465)) (node (lf 1908937) (lf 9150404814656219037748) (lf 1908937) (lf 1908937)) (node (lf 68726792478797) (lf 945860936517435434) (lf 68726792478797) (lf 68726792478797)) (node (lf 3309863) (lf 7305712375291212873748) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3326251) (lf 7231952420594004721684) (lf 90117)) (node (lf 352291) (lf 1135009371618508858) (lf 352291) (lf 352291)) (node (lf 58829979623499) (lf 7600959377255090946100) (lf 58829979623499) (lf 58829979623499)) (node (lf 8389501005) (lf 1044940128319766570) (lf 8389501005) (lf 8389501005))) (node (node (lf 2885804043) (lf 3473751) (lf 101161244229668) (lf 2885804043)) (node (lf 16040452239) (lf 837753097467133968) (lf 16040452239) (lf 16040452239)) (node (lf 14430134419) (lf 8265069196502723313736) (lf 14430134419) (lf 14430134419)) (node (lf 16712114419) (lf 12617351263) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182836931263069331474) (lf 3539325) (lf 8560118005998136262698) (lf 10182836931263069331474)) (node (lf 100617327796375) (lf 1117024657037197328) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555817037) (lf 1004403881100640264) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846250203) (lf 1099000918718709842) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550643867) (lf 1116999920173121560) (lf 101162318266424) (lf 12550643867)) (node (lf 21475885088) (lf 9150566928849641881624) (lf 21475885088) (lf 21475885088)) (node (lf 7852564517) (lf 105015708942372) (lf 7852564517) (lf 7852564517)) (node (lf 17248952545) (lf 882808890184990728) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597575) (lf 3473719) (lf 882786896999645204) (lf 1597575)) (node (lf 15503581351) (lf 1080973869248479299) (lf 15503581351) (lf 15503581351)) (node (lf 8634058124478159274122) (lf 9298086853637220974644) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 945860937054306354) (lf 16040911055) (lf 16040911055))) (node (node (lf 10470113412) (lf 3408225) (lf 107759387836452) (lf 10470113412)) (node (lf 100617462112403) (lf 1080949679992307728) (lf 100617462112403) (lf 100617462112403)) (node (lf 65426781003847) (lf 9298276015816687157320) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147479) (lf 1044942872669577284) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147925125) (lf 100066497314832) (lf 8560235099588448108586) (lf 12147925125)) (node (lf 8120639541) (lf 6715425574329711493144) (lf 8120639541) (lf 8120639541)) (node (lf 778331) (lf 74774039224328) (lf 778331) (lf 778331)) (node (lf 139105067245757) (lf 134153237332076) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12684861595) (lf 878300895061114926) (lf 1098989372370223178) (lf 12684861595)) (node (lf 11953940559313576148996) (lf 7527172387765978988572) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257831) (lf 12818546724) (lf 15638257831) (lf 15638257831)) (node (lf 3178761) (lf 7748524298456525225992) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1220741) (lf 3178821) (lf 9003056024455457079316) (lf 1220741)) (node (lf 1400875) (lf 1008919579315667022) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339945998) (lf 9150485880549023481910) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248952553) (lf 1004411580903374904) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892706443) (lf 3342697) (lf 127550597431332) (lf 13892706443)) (node (lf 64324987412501) (lf 1135006070465789968) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761433) (lf 8265123242996786741326) (lf 1761433) (lf 1761433)) (node (lf 66528306077753) (lf 1044943978019749958) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429905047) (lf 123156241842192) (lf 8560172053591711318066) (lf 14429905047)) (node (lf 1414197357163462682) (lf 9150404799263056248856) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 876645) (lf 828743701672427540) (lf 876645) (lf 876645)) (node (lf 14093889000144529899614) (lf 103363220111368) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1319063) (lf 1008905283517022260) (lf 8560199085085080240196) (lf 1319063)) (node (lf 127008023109831) (lf 9150593952646429409308) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860028488) (lf 122608164323366) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3375385) (lf 765693303332306964) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208417415) (lf 3260747) (lf 1044928579017981988) (lf 11208417415)) (node (lf 164933992267812) (lf 1135026965952036954) (lf 164933992267812) (lf 164933992267812)) (node (lf 16175079629) (lf 7896107285733515526202) (lf 16175079629) (lf 16175079629)) (node (lf 16577880243) (lf 1099000916973879352) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 3309941) (lf 103365233967142) (lf 10134659219)) (node (lf 134702859460757) (lf 927853678659469328) (lf 134702859460757) (lf 134702859460757)) (node (lf 1794139) (lf 9298276037806919712880) (lf 1794139) (lf 1794139)) (node (lf 17249018041) (lf 111063493083210) (lf 17249018041) (lf 17249018041))) (node (node (lf 101715631349909) (lf 900827138058944536) (lf 1098981675520393272) (lf 101715631349909)) (node (lf 9224227823600260169882) (lf 8043699234030272217112) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 81370236551188) (lf 1892547) (lf 1892547)) (node (lf 2105473) (lf 7231889363602151653384) (lf 2105473) (lf 2105473))) (node (node (lf 2214830097) (lf 1008906383028650038) (lf 1044946171472969802) (lf 2214830097)) (node (lf 110514274869385) (lf 8265042160611307880494) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742763) (lf 860288695306485802) (lf 7315742763) (lf 7315742763)) (node (lf 3490079) (lf 6567806583544469602324) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 90119) (lf 3408175) (lf 828743702544842772) (lf 90119)) (node (lf 1466531) (lf 927851479636181027) (lf 1466531) (lf 1466531)) (node (lf 99739700883462732043010058) (lf 8855337974269622157364) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211047) (lf 1098983323848310826) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033517067) (lf 3391835) (lf 107764756545572) (lf 5033517067)) (node (lf 1974447) (lf 963853888912556048) (lf 1974447) (lf 1974447)) (node (lf 1728709) (lf 8265105225299742343240) (lf 1728709) (lf 1728709)) (node (lf 139104933028069) (lf 134155385405556) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86321931657363) (lf 3441023) (lf 909830490230964266) (lf 86321931657363)) (node (lf 9076653869361651925158) (lf 7526974227183351070744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398229021) (lf 891817738707189768) (lf 51133398229021) (lf 51133398229021)) (node (lf 2072701) (lf 12818677852) (lf 2072701) (lf 2072701))) (node (node (lf 12550627467) (lf 878301993364799516) (lf 909834889485434948) (lf 12550627467)) (node (lf 581699) (lf 9298167903037351002136) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 107764957872164) (lf 16443547845) (lf 16443547845)) (node (lf 3195139) (lf 103363220570120) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3391803) (lf 8560181044298291658772) (lf 1597587)) (node (lf 8486322024707295297670) (lf 1135017065582231619) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59929625469003) (lf 9150566944242804670516) (lf 59929625469003) (lf 59929625469003)) (node (lf 1974385) (lf 1044940128856637490) (lf 1974385) (lf 1974385))) (node (node (lf 112160656146564) (lf 3514795) (lf 108858899480612) (lf 112160656146564)) (node (lf 133603213631667) (lf 981880382318559248) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104422856248573974) (lf 9298086866831360507980) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130803) (lf 122608700719172) (lf 16712130803) (lf 16712130803))) (node (node (lf 1677910023) (lf 109955994902544) (lf 9003056036550084984874) (lf 1677910023)) (node (lf 12416639157) (lf 8043591147639215128600) (lf 12416639157) (lf 12416639157)) (node (lf 1827035) (lf 1099000913752653832) (lf 1827035) (lf 1827035)) (node (lf 1153060609606975676) (lf 6789068426640514777096) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12684861589) (lf 927848737299611694) (lf 1098993770416734290) (lf 12684861589)) (node (lf 8412634141899923931268) (lf 8855337961075482624028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 127550328922148) (lf 16577781927) (lf 16577781927)) (node (lf 3326217) (lf 909801897694150664) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 103365233393700) (lf 1543577607)) (node (lf 90068884532267569981440010) (lf 1135020368882270286) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893197967) (lf 8043708257722201391158) (lf 13893197967) (lf 13893197967)) (node (lf 7852679251) (lf 945857083193573432) (lf 7852679251) (lf 7852679251))) (node (node (lf 927837190347636870) (lf 3211631) (lf 7231889380094826070054) (lf 927837190347636870)) (node (lf 64324987297813) (lf 900822184887795728) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430052505) (lf 9298167932724164952142) (lf 14430052505) (lf 14430052505)) (node (lf 13872496543863466164280) (lf 108858899685446) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 31337759301641) (lf 136350381572112) (lf 9002902918560800620594) (lf 31337759301641)) (node (lf 138001394393267) (lf 7600896311467144855576) (lf 138001394393267) (lf 138001394393267)) (node (lf 843843) (lf 882786897200971796) (lf 843843) (lf 843843)) (node (lf 2105567) (lf 74772964999176) (lf 2105567) (lf 2105567))) (node (node (lf 1269911) (lf 1080971125033140276) (lf 9003056050843736145988) (lf 1269911)) (node (lf 8486430125394151096454) (lf 7379508373079091216430) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257865) (lf 1004413778718703654) (lf 15638257865) (lf 15638257865)) (node (lf 3490073) (lf 882786895388770324) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122313) (lf 3490125) (lf 103366038798372) (lf 1122313)) (node (lf 25841409253391) (lf 1117015865977405536) (lf 25841409253391) (lf 25841409253391)) (node (lf 131956429406412) (lf 8265069188806141919290) (lf 131956429406412) (lf 131956429406412)) (node (lf 9224480056519836713138) (lf 108864470483014) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 3408249) (lf 9002893904764476096550) (lf 14161207443)) (node (lf 1098981675319574676) (lf 1135019264605519888) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 67626072694811) (lf 666607518017028104) (lf 67626072694811) (lf 67626072694811)) (node (lf 8389615731) (lf 1099000918181838922) (lf 8389615731) (lf 8389615731))) (node (node (lf 10805780617) (lf 927831143637172248) (lf 882806688208945208) (lf 10805780617)) (node (lf 139100905971869) (lf 9298077831044803428376) (lf 139100905971869) (lf 139100905971869)) (node (lf 1990851) (lf 1044957719029415956) (lf 1990851) (lf 1990851)) (node (lf 1056893) (lf 846774595607740424) (lf 1056893) (lf 1056893))) (node (node (lf 270361) (lf 1116999922186387510) (lf 127550597431388) (lf 270361)) (node (lf 15638012103) (lf 9150503890549486485550) (lf 15638012103) (lf 15638012103)) (node (lf 16040943787) (lf 122608164356138) (lf 16040943787) (lf 16040943787)) (node (lf 3227941) (lf 7305676346494193844244) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3195187) (lf 909830488754569236) (lf 1106053)) (node (lf 30239724199943) (lf 963880284506996808) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410416455883) (lf 8043699249423435006004) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449731119) (lf 105015978377266) (lf 7449731119) (lf 7449731119))) (node (node (lf 1663115) (lf 3178845) (lf 12617220132) (lf 1663115)) (node (lf 63225610018867) (lf 1116976278524854288) (lf 63225610018867) (lf 63225610018867)) (node (lf 14161584277) (lf 8855419050058031251528) (lf 14161584277) (lf 14161584277)) (node (lf 16980549861) (lf 909834883244310596) (lf 16980549861) (lf 16980549861))) (node (node (lf 12147925139) (lf 138549404860483) (lf 1098981674580869162) (lf 12147925139)) (node (lf 1515577) (lf 9297861658262689251352) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 945830694914506760) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558109) (lf 134148203995228) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1286173) (lf 963877533110681628) (lf 107764756873284) (lf 1286173)) (node (lf 1630403) (lf 7379481341585722294300) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 108858027065380) (lf 7986815079) (lf 7986815079)) (node (lf 3285391) (lf 7305793433487435923464) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 8560199058696801173524) (lf 2483101701)) (node (lf 12416508041) (lf 1008918479804039244) (lf 12416508041) (lf 12416508041)) (node (lf 1495254456089550916) (lf 9298167918430513791028) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 13577380161132323242088) (lf 1099000916571226162) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140973575) (lf 3228003) (lf 111057922768932) (lf 1140973575)) (node (lf 8929061900174174208146) (lf 900818886352863248) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16577650887) (lf 9150566957436944203852) (lf 16577650887) (lf 16577650887)) (node (lf 16577880247) (lf 909835989198389318) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893331) (lf 112163272884240) (lf 828760195219259442) (lf 10268893331)) (node (lf 16711622839) (lf 9297969744653746339864) (lf 16711622839) (lf 16711622839)) (node (lf 1585337444088922204) (lf 747678908379611156) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1056891) (lf 666607517815701512) (lf 1056891) (lf 1056891))) (node (node (lf 270351) (lf 1116999921649516590) (lf 127555966173288) (lf 270351)) (node (lf 47833655336967) (lf 8043699236229295472668) (lf 47833655336967) (lf 47833655336967)) (node (lf 66528037642343) (lf 14966161444) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457297) (lf 8560235080896750436360) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764852231) (lf 3227975) (lf 91266713174052) (lf 4764852231)) (node (lf 837765199679471754) (lf 1080981571400237142) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893214409) (lf 8855401025763917086774) (lf 13893214409) (lf 13893214409)) (node (lf 8255332435) (lf 1044940129259290680) (lf 8255332435) (lf 8255332435))) (node (node (lf 1224996691971784712) (lf 3441009) (lf 7231925408891845099558) (lf 1224996691971784712)) (node (lf 103916265447603) (lf 918844280247222288) (lf 103916265447603) (lf 103916265447603)) (node (lf 1843353) (lf 8855446079352376918102) (lf 1843353) (lf 1843353)) (node (lf 136905775554745) (lf 1099000917913403462) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10330428900450345598996) (lf 878287699444989976) (lf 1098976173398655026) (lf 10330428900450345598996)) (node (lf 102816351084699) (lf 7896107267041817853976) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 1004411578487455764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056415) (lf 6272640657369000624136) (lf 2056415) (lf 2056415))) (node (node (lf 1237135) (lf 1135014320561684532) (lf 8560235114981610897478) (lf 1237135)) (node (lf 57729259987013) (lf 9150395804158429397038) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 122606687322150) (lf 15638241481) (lf 15638241481)) (node (lf 3391773) (lf 1044916484390027284) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40133852274697) (lf 3162451) (lf 1044932977064558628) (lf 40133852274697)) (node (lf 1360147563759878182) (lf 1117024662070427760) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 63228026216531) (lf 7896125307828606435400) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727329415221) (lf 115461338161234) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 1098969576329019430) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 1135020364117164048) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407855819) (lf 122604673597448) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255332411) (lf 1044950575089516626) (lf 8255332411) (lf 8255332411))) (node (node (lf 3959660571) (lf 963859940656201752) (lf 891813887463702584) (lf 3959660571)) (node (lf 138551150198940) (lf 9150512885654113337368) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315726437) (lf 1098983322371915796) (lf 7315726437) (lf 7315726437)) (node (lf 8657969249) (lf 9002812823478508863496) (lf 8657969249) (lf 8657969249))) (node (node (lf 794657) (lf 918836589504331834) (lf 794657) (lf 794657)) (node (lf 13490495625) (lf 6863008549512073887796) (lf 13490495625) (lf 13490495625)) (node (lf 1126030764498567338) (lf 891817740988891178) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3162407) (lf 6789203541226405904404) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 103364026007572) (lf 1597573)) (node (lf 10847144912192639614982) (lf 1008916274136809539) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634058124478226456770) (lf 9298077846437966217268) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194319) (lf 1004410480989077554) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624369291) (lf 3293533) (lf 891820483057057828) (lf 13624369291)) (node (lf 92487031301390908245950482) (lf 900805692213133328) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2007189) (lf 9150593976835685220424) (lf 2007189) (lf 2007189)) (node (lf 9298276040563618513076) (lf 1004418178778546244) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 99516071190661) (lf 107212852920336) (lf 8560172049193664806954) (lf 99516071190661)) (node (lf 3825655833) (lf 7527055291976643887128) (lf 3825655833) (lf 3825655833)) (node (lf 12839492372788972978204) (lf 1044940126038065160) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 14020102025499227619420) (lf 127558314983528) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1279072873855819802) (lf 1080971123422527516) (lf 945866985039347786) (lf 1279072873855819802)) (node (lf 55530505183301) (lf 8264952078723155656732) (lf 55530505183301) (lf 55530505183301)) (node (lf 6912794663) (lf 122609103093796) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 8560172030501967134728) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 9002956945263654748180) (lf 4630814725)) (node (lf 1908921) (lf 981897981551394894) (lf 1908921) (lf 1908921)) (node (lf 1679557) (lf 7527172402059630149686) (lf 1679557) (lf 1679557)) (node (lf 1657395039200706664) (lf 882806688410271800) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3154239495) (lf 3178857) (lf 115455969345572) (lf 3154239495)) (node (lf 31339638579221) (lf 981883680853491728) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798001593970114710) (lf 9298167931624653324364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 945864779774967878) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159251) (lf 117660831105040) (lf 1044938479589195826) (lf 12282159251)) (node (lf 1116994424628740248) (lf 7600878297068635340824) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 2105569) (lf 860285395295158292) (lf 2105569) (lf 2105569)) (node (lf 1007735) (lf 747672307484622856) (lf 1007735) (lf 1007735))) (node (node (lf 188431) (lf 900827139937992756) (lf 891820484533469252) (lf 188431)) (node (lf 98531217785703672605851654) (lf 8265069172313467502620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860044900) (lf 860280998456541222) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195157) (lf 1044909887589253128) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208302727) (lf 3375433) (lf 103365501861924) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 1008926176385433690) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16174932169) (lf 9150666024534118629430) (lf 16174932169) (lf 16174932169)) (node (lf 16846332147) (lf 101162318291000) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570207763) (lf 3539313) (lf 882808892198256678) (lf 5570207763)) (node (lf 134702859460787) (lf 1008916274136809488) (lf 134702859460787) (lf 134702859460787)) (node (lf 16711950537) (lf 9298276025712291807322) (lf 16711950537) (lf 16711950537)) (node (lf 141303956283577) (lf 111057050501194) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10268893333) (lf 878304192119652376) (lf 882808893406216248) (lf 10268893333)) (node (lf 7010609527555859234970) (lf 9150485864056349065240) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 945860935041040404) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 747672312182259720) (lf 2023615) (lf 2023615))) (node (node (lf 1826959) (lf 927841589735833654) (lf 9003056051943247773766) (lf 1826959)) (node (lf 1477237857281687560) (lf 7527172397661583638574) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 9150666052579048063176) (lf 91266713640998) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522845) (lf 846767999343181844) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10268778631) (lf 3293523) (lf 882806686598234148) (lf 10268778631)) (node (lf 11745452175) (lf 702645106632753168) (lf 11745452175) (lf 11745452175)) (node (lf 12470404365078690807826) (lf 9150503904843137646664) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724918087124272316468) (lf 14966816860) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 15944596496389) (lf 3391869) (lf 846777896424374314) (lf 15944596496389)) (node (lf 101717107957911) (lf 1135026961187029008) (lf 101717107957911) (lf 101717107957911)) (node (lf 999919527894007962) (lf 860285394489851912) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16980599003) (lf 115455969452114) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 1008889885857701912) (lf 909828285973217336) (lf 6107389979)) (node (lf 1564847) (lf 9150548914451132366872) (lf 1564847) (lf 1564847)) (node (lf 7852630117) (lf 122606686879780) (lf 7852630117) (lf 7852630117)) (node (lf 17249050865) (lf 828737104401334280) (lf 17249050865) (lf 17249050865))) (node (node (lf 123156108116120) (lf 1008908582051905594) (lf 123156108116120) (lf 123156108116120)) (node (lf 1646729) (lf 9297978767246163886132) (lf 1646729) (lf 1646729)) (node (lf 8389501035) (lf 945849386612178986) (lf 8389501035) (lf 8389501035)) (node (lf 3326247) (lf 8560090972305744085012) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 7305739396888977145876) (lf 155653)) (node (lf 417827) (lf 918844280247222307) (lf 417827) (lf 417827)) (node (lf 50032947060747) (lf 7896107282434980642868) (lf 50032947060747) (lf 50032947060747)) (node (lf 110016824881924623630630988) (lf 1044957720505810986) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5033287691) (lf 3490135) (lf 1044936275599491108) (lf 5033287691)) (node (lf 131403384971431) (lf 900803493189845008) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309248211) (lf 8855365006862502707272) (lf 16309248211) (lf 16309248211)) (node (lf 16980549875) (lf 14966816876) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182836929063844724740) (lf 3359103) (lf 9002839863767970807850) (lf 10182836929063844724740)) (node (lf 135801968418983) (lf 1135043453861691408) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 882810539452432392) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 127556167467100) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698127515) (lf 1134996726496591896) (lf 1044936275868319800) (lf 14698127515)) (node (lf 175930450837536) (lf 9298140881439586730008) (lf 175930450837536) (lf 175930450837536)) (node (lf 6778560549) (lf 122607894986788) (lf 6778560549) (lf 6778560549)) (node (lf 1157563659344281824) (lf 891816089439748104) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1204363) (lf 3506487) (lf 8560172037099036901396) (lf 1204363)) (node (lf 12282290311) (lf 1080973874818842696) (lf 12282290311) (lf 12282290311)) (node (lf 1679437) (lf 8855401024664405458996) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 1004418177570586674) (lf 16040911023) (lf 16040911023))) (node (node (lf 112160656146564) (lf 3440993) (lf 1098986069003108388) (lf 112160656146564)) (node (lf 133602945179827) (lf 1134992876326060048) (lf 133602945179827) (lf 133602945179827)) (node (lf 47834326425623) (lf 8043708269816829296716) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 1044957722250641476) (lf 8121147447) (lf 8121147447))) (node (node (lf 6641530511650192507012) (lf 107214597963792) (lf 1044928579018391594) (lf 6641530511650192507012)) (node (lf 66524279119897) (lf 7379508360984463310872) (lf 66524279119897) (lf 66524279119897)) (node (lf 778327) (lf 122604674187272) (lf 778327) (lf 778327)) (node (lf 141304224719037) (lf 134148204101727) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10805813397) (lf 878301994572759086) (lf 115461338136658) (lf 10805813397)) (node (lf 11953940561512599404548) (lf 7600959364060951412764) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911047) (lf 6376095780) (lf 16040911047) (lf 16040911047)) (node (lf 3211529) (lf 891787499184635912) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1613957) (lf 3195205) (lf 1098959680724369428) (lf 1613957)) (node (lf 3959808043) (lf 1080977171206242382) (lf 3959808043) (lf 3959808043)) (node (lf 12322920488879339913230) (lf 9298059833138968330294) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974505) (lf 909828286174543928) (lf 1974505) (lf 1974505))) (node (node (lf 11745222791) (lf 3178861) (lf 1099005860212703268) (lf 11745222791)) (node (lf 31339638464533) (lf 900819985864507408) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101255881) (lf 9298140911126400680014) (lf 15101255881) (lf 15101255881)) (node (lf 13872528070710259515496) (lf 1044943972181205062) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 7896026202252887867526) (lf 123158389325840) (lf 882803390747803698) (lf 7896026202252887867526)) (node (lf 1414197357163397146) (lf 9297978751853001097240) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 942181) (lf 105015978131476) (lf 942181) (lf 942181)) (node (lf 2105595) (lf 882780298319003656) (lf 2105595) (lf 2105595))) (node (node (lf 1319055) (lf 1008905279020490804) (lf 1044942872669552708) (lf 1319055)) (node (lf 118211393151111) (lf 9298167905236374257692) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175145191) (lf 882796792805621798) (lf 16175145191) (lf 16175145191)) (node (lf 3408153) (lf 801722100888141844) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355901063) (lf 3293515) (lf 93465736462372) (lf 13355901063)) (node (lf 20133543978) (lf 1080987066810892384) (lf 20133543978) (lf 20133543978)) (node (lf 16175079625) (lf 8043681238323460374586) (lf 16175079625) (lf 16175079625)) (node (lf 16846315731) (lf 107764958855236) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403094675) (lf 3342709) (lf 1098981674312433702) (lf 10403094675)) (node (lf 846777897163571348) (lf 981896874993221648) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 51133398278219) (lf 12818571300) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712016057) (lf 111057922941002) (lf 16712016057) (lf 16712016057))) (node (node (lf 10805780629) (lf 918823944382414872) (lf 7305793459875714990136) (lf 10805780629)) (node (lf 103916399665309) (lf 8265060162915189489688) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892515) (lf 122605479362580) (lf 1892515) (lf 1892515)) (node (lf 8658067577) (lf 7305676339897124077576) (lf 8658067577) (lf 8658067577))) (node (node (lf 270365) (lf 1008913531129298998) (lf 9003056054142271029322) (lf 270365)) (node (lf 1646791) (lf 9150485876150976970798) (lf 1646791) (lf 1646791)) (node (lf 7449960491) (lf 1004403883382341674) (lf 7449960491) (lf 7449960491)) (node (lf 3522847) (lf 6789167512429386874900) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 155655) (lf 3457327) (lf 9002839851673342902292) (lf 155655)) (node (lf 6778429477) (lf 927851485340483656) (lf 6778429477) (lf 6778429477)) (node (lf 99740291179273090748661770) (lf 9150485879449511854132) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211023) (lf 1098971775352168490) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171595) (lf 3440987) (lf 108864268189732) (lf 1171595)) (node (lf 1966254) (lf 981868287690473488) (lf 1966254) (lf 1966254)) (node (lf 2007251) (lf 8855401035659521736776) (lf 2007251) (lf 2007251)) (node (lf 16980582645) (lf 891820491177246788) (lf 16980582645) (lf 16980582645))) (node (node (lf 99516071190675) (lf 3506559) (lf 103365502271530) (lf 99516071190675)) (node (lf 9076653869361651925142) (lf 8043483061248158040088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605853) (lf 1004411577682149384) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 7248535644) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698111115) (lf 900827138327379996) (lf 945863686504464452) (lf 14698111115)) (node (lf 614467) (lf 9150666008041444212760) (lf 614467) (lf 614467)) (node (lf 134155989721284) (lf 107758515421220) (lf 134155989721284) (lf 134155989721284)) (node (lf 3219847) (lf 1044938476770623496) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 891794097328144404) (lf 7158066364012550996100)) (node (lf 1515687) (lf 1135017070347386952) (lf 1515687) (lf 1515687)) (node (lf 59929625468997) (lf 9298140896832749518900) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129856946281) (lf 1044957721042681906) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13691486340) (lf 3539297) (lf 1098987168514752548) (lf 13691486340)) (node (lf 6863008549520194945170) (lf 1008901980485435408) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038389123694614) (lf 8043744298613848326220) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130791) (lf 1098986074036666436) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691192343) (lf 109962102112272) (lf 846777896961245234) (lf 3691192343)) (node (lf 101717107974297) (lf 8264952076524132401176) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827031) (lf 105013292859412) (lf 1827031) (lf 1827031)) (node (lf 140754468946108) (lf 846758102933078024) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 846764701413228692) (lf 963877534318641198) (lf 127555966140508) (lf 846764701413228692)) (node (lf 1630279) (lf 9150485866255372320796) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 127558314950692) (lf 15503777959) (lf 15503777959)) (node (lf 3375377) (lf 8560199052099731406856) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 882796790993436708) (lf 2617319431)) (node (lf 102816082649227) (lf 981902379597906006) (lf 102816082649227) (lf 102816082649227)) (node (lf 16040714439) (lf 8265069186607118663734) (lf 16040714439) (lf 16040714439)) (node (lf 7852679219) (lf 1004418177973239864) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224996691971784712) (lf 3285391) (lf 7305676356389798494246) (lf 1224996691971784712)) (node (lf 11363716797751741530148) (lf 981886979388424208) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16711868569) (lf 9150666037728258162766) (lf 16711868569) (lf 16711868569)) (node (lf 13872528070710259417144) (lf 122608834936902) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 18143619751945) (lf 136352529055760) (lf 8560199075189475590194) (lf 18143619751945)) (node (lf 103916399583387) (lf 8264979098121896673304) (lf 103916399583387) (lf 103916399583387)) (node (lf 843811) (lf 1004410478975811604) (lf 843811) (lf 843811)) (node (lf 2105535) (lf 1044909887320260616) (lf 2105535) (lf 2105535))) (node (node (lf 1269903) (lf 1116991671687872547) (lf 1098986069003436100) (lf 1269903)) (node (lf 8486466154191170060422) (lf 7600869301964008489006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145189) (lf 945847187588923430) (lf 16175145189) (lf 16175145189)) (node (lf 3522841) (lf 891794094777729044) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13745036271623) (lf 3359055) (lf 882803388063301668) (lf 13745036271623)) (node (lf 61026049810471) (lf 1135030262339436640) (lf 61026049810471) (lf 61026049810471)) (node (lf 131956429406408) (lf 8855446063959214129210) (lf 131956429406408) (lf 131956429406408)) (node (lf 2007157) (lf 122608835592262) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 3424633) (lf 891803991859052582) (lf 12013756563)) (node (lf 1098981675520925844) (lf 981897974504865808) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 104576584825608357357961242) (lf 1004384089891045384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615723) (lf 115461539463250) (lf 8389615723) (lf 8389615723))) (node (node (lf 12416458905) (lf 927825091357073432) (lf 8560172056890246201400) (lf 12416458905)) (node (lf 103916332548252) (lf 8043708241229526974488) (lf 103916332548252) (lf 103916332548252)) (node (lf 1990819) (lf 105013293449236) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 7231925392399170682888) (lf 8658034801) (lf 8658034801))) (node (node (lf 6509830169) (lf 1135007172595253302) (lf 134148204101724) (lf 6509830169)) (node (lf 13490512009) (lf 8265069182209072152622) (lf 13490512009) (lf 13490512009)) (node (lf 16846250187) (lf 882810541734133802) (lf 16846250187) (lf 16846250187)) (node (lf 3260709) (lf 765693306687799316) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138821) (lf 3277107) (lf 945859285773598740) (lf 1138821)) (node (lf 10846928735012479320070) (lf 981894683016511560) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113813212455051) (lf 8265060178308352278580) (lf 113813212455051) (lf 113813212455051)) (node (lf 110620845065368920025317422) (lf 122608164421682) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11476787339) (lf 3195229) (lf 127555966140452) (lf 11476787339)) (node (lf 32439284424723) (lf 1134990677302771728) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443400341) (lf 9150566955237920948296) (lf 16443400341) (lf 16443400341)) (node (lf 139104664461493) (lf 1004413780731969604) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 86321931657349) (lf 89620398407696) (lf 7305793452179133595690) (lf 86321931657349)) (node (lf 3825655861) (lf 6641611576436974796824) (lf 3825655861) (lf 3825655861)) (node (lf 12839492374438441861196) (lf 105012488011784) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 70926889492573) (lf 134155384815708) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 51129237069845) (lf 981891931620196380) (lf 1098986073835339844) (lf 51129237069845)) (node (lf 1663171) (lf 6715425576528734748700) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 122608834625572) (lf 7047274567) (lf 7047274567)) (node (lf 3293443) (lf 7453367386077380771848) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 909808495837659156) (lf 4630585349)) (node (lf 15637880999) (lf 1117004870861127756) (lf 15637880999) (lf 15637880999)) (node (lf 13758980293) (lf 9150666023434607001652) (lf 13758980293) (lf 13758980293)) (node (lf 1657386792662171752) (lf 105015978426424) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3154255887) (lf 3260771) (lf 1098989367538040868) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 918833285130780688) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14430036119) (lf 9298140910026889052236) (lf 14430036119) (lf 14430036119)) (node (lf 16577781975) (lf 909835982755938374) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893319) (lf 113260637044752) (lf 9002839868166017318962) (lf 10268893319)) (node (lf 12416622745) (lf 6863008534118911098904) (lf 12416622745) (lf 12416622745)) (node (lf 12987084341976450695200) (lf 1004393986301149204) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056887) (lf 8559955857719852957704) (lf 1056887) (lf 1056887))) (node (node (lf 778273) (lf 1135014320159031342) (lf 1099005865044639848) (lf 778273)) (node (lf 47834057990151) (lf 8265060165114212745244) (lf 47834057990151) (lf 47834057990151)) (node (lf 66527500755017) (lf 134153237332004) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490065) (lf 945830695786921992) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4765048839) (lf 3260743) (lf 1098969576328445988) (lf 4765048839)) (node (lf 1053944579064422562) (lf 1117010368419266646) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15101190349) (lf 8855446061760190873654) (lf 15101190349) (lf 15101190349)) (node (lf 8255332403) (lf 1044936275599810616) (lf 8255332403) (lf 8255332403))) (node (node (lf 149535729000456) (lf 3457393) (lf 801732000385220646) (lf 149535729000456)) (node (lf 101716973740181) (lf 927851479636181008) (lf 101716973740181) (lf 101716973740181)) (node (lf 2040009) (lf 9298167937122211463254) (lf 2040009) (lf 2040009)) (node (lf 16712130793) (lf 945866985240674378) (lf 16712130793) (lf 16712130793))) (node (node (lf 10330428900450345598984) (lf 783715955561054232) (lf 1044932977333436466) (lf 10330428900450345598984)) (node (lf 138001260109995) (lf 8043681219631762702360) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 909832138022010900) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 846767998537875464) (lf 2056383) (lf 2056383))) (node (node (lf 1564823) (lf 878304194132918326) (lf 945864780647383110) (lf 1564823)) (node (lf 40136939708425) (lf 9150404811357684154414) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712081641) (lf 1044926379995160614) (lf 16712081641) (lf 16712081641)) (node (lf 3440925) (lf 81371108507668) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740205138888510980100) (lf 3195219) (lf 97863783039012) (lf 9740205138888510980100)) (node (lf 1360147563759878158) (lf 1135039060579942512) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 50033618214931) (lf 8043699260418551283784) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867061) (lf 122609640898642) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1220629) (lf 3539321) (lf 846774597889441834) (lf 1220629)) (node (lf 11437512781245968695318) (lf 1008923970718318608) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 120410684874907) (lf 747672311309844488) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 1044950569250971730) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 963877532842246168) (lf 8560181064089500958776) (lf 6107144219)) (node (lf 138551150149788) (lf 9298086838244058185752) (lf 138551150149788) (lf 138551150149788)) (node (lf 7852597349) (lf 1099000914557960212) (lf 7852597349) (lf 7852597349)) (node (lf 1056881) (lf 846777894142672904) (lf 1056881) (lf 1056881))) (node (node (lf 10805813401) (lf 927848738104918074) (lf 10805813401) (lf 10805813401)) (node (lf 15638012101) (lf 7379517383576880857140) (lf 15638012101) (lf 15638012101)) (node (lf 62129722712141) (lf 1004411579963850794) (lf 62129722712141) (lf 62129722712141)) (node (lf 3211559) (lf 846774596413046804) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 1098981673104474132) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 1008916280780783688) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 8043708256622689763380) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194287) (lf 891817741525762098) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624500363) (lf 3342685) (lf 909834881834975268) (lf 13624500363)) (node (lf 92487031319405306755432466) (lf 918820090991050768) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443285653) (lf 9298167929425630068808) (lf 16443285653) (lf 16443285653)) (node (lf 2023543) (lf 107758515617860) (lf 2023543) (lf 2023543))) (node (node (lf 12147957909) (lf 107214061027344) (lf 8560181056392919564330) (lf 12147957909)) (node (lf 8120639543) (lf 7600842268271616311320) (lf 8120639543) (lf 8120639543)) (node (lf 12839492374438441746460) (lf 1044909887320743944) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 14020102025499227553884) (lf 1099005865245966440) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1279072873855819796) (lf 1116999920441557020) (lf 111063291625546) (lf 1279072873855819796)) (node (lf 11953940561512800755778) (lf 9150395794262824747036) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040927463) (lf 115461539381284) (lf 16040927463) (lf 16040927463)) (node (lf 3416479) (lf 882780301003620360) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122437) (lf 3506497) (lf 81371108966420) (lf 1122437)) (node (lf 1908873) (lf 1008919572671741987) (lf 1908873) (lf 1908873)) (node (lf 1695823) (lf 7600959378354602573878) (lf 1695823) (lf 1695823)) (node (lf 16175194345) (lf 1004410481391730744) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301723143) (lf 3211625) (lf 127550328897572) (lf 5301723143)) (node (lf 64325255864371) (lf 1008905279020367888) (lf 64325255864371) (lf 64325255864371)) (node (lf 1843415) (lf 9150666036628746534988) (lf 1843415) (lf 1843415)) (node (lf 2039929) (lf 1004418178912763974) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 119857706909712) (lf 103366039273522) (lf 14429642899)) (node (lf 1531963) (lf 8043600154838469885976) (lf 1531963) (lf 1531963)) (node (lf 1843361) (lf 801722103908155412) (lf 1843361) (lf 1843361)) (node (lf 1007727) (lf 765686706262540296) (lf 1007727) (lf 1007727))) (node (node (lf 778255) (lf 927848737702264884) (lf 891820485607211076) (lf 778255)) (node (lf 98531217821732469624815622) (lf 9150566931048665137180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960349040712) (lf 1004396186532397094) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3277077) (lf 9003056017858387312648) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3162443) (lf 882798990016725028) (lf 13355786375)) (node (lf 7315218469) (lf 1080983770423492698) (lf 7315218469) (lf 7315218469)) (node (lf 16175079631) (lf 9298276005921082507318) (lf 16175079631) (lf 16175079631)) (node (lf 16443662547) (lf 122607895412792) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570224147) (lf 3178869) (lf 891816091453014054) (lf 5570224147)) (node (lf 134702322573461) (lf 1080973869248479248) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101141145) (lf 9150666047623862812768) (lf 15101141145) (lf 15101141145)) (node (lf 16712114409) (lf 122609103241290) (lf 16712114409) (lf 16712114409))) (node (node (lf 10268893321) (lf 900803493189935128) (lf 103366441795640) (lf 10268893321)) (node (lf 9224227824150620029098) (lf 9298059816646293913624) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 945837291984273428) (lf 1876131) (lf 1876131)) (node (lf 1958111) (lf 9002758780282980319240) (lf 1958111) (lf 1958111))) (node (node (lf 8191210140627507527822) (lf 927848737836482614) (lf 1098987168515063878) (lf 8191210140627507527822)) (node (lf 13490512069) (lf 7600959373956556062766) (lf 13490512069) (lf 13490512069)) (node (lf 1925227) (lf 122606687453222) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 7231871355800711905300) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10268778629) (lf 3342675) (lf 891813885987192868) (lf 10268778629)) (node (lf 16040452267) (lf 783709901133381648) (lf 16040452267) (lf 16040452267)) (node (lf 12470512451469747699730) (lf 9298077857433082495048) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936101522781798452) (lf 127556168155240) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 29139004497941) (lf 3416479) (lf 7231952432688632627242) (lf 29139004497941)) (node (lf 135802102669491) (lf 1080987063388209168) (lf 135802102669491) (lf 135802102669491)) (node (lf 1126021967331868826) (lf 1004400582565707784) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980598971) (lf 122609640243282) (lf 16980598971) (lf 16980598971))) (node (node (lf 85232590957988797898440714) (lf 1008913529116033048) (lf 8560199078488010473528) (lf 85232590957988797898440714)) (node (lf 21475295264) (lf 9298122867041077215256) (lf 21475295264) (lf 21475295264)) (node (lf 7315693637) (lf 105014769303588) (lf 7315693637) (lf 7315693637)) (node (lf 17249050849) (lf 8560117987306438590472) (lf 17249050849) (lf 17249050849))) (node (node (lf 1335331) (lf 1008913531397734458) (lf 1335331) (lf 1335331)) (node (lf 15638012041) (lf 7379535397975390371892) (lf 15638012041) (lf 15638012041)) (node (lf 68727060930637) (lf 1004418177033715754) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162411) (lf 801722104780570644) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3457325) (lf 828743701471100948) (lf 286725)) (node (lf 1368227) (lf 918844280247222339) (lf 1368227) (lf 1368227)) (node (lf 58829979639883) (lf 8043681235024925491252) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 105014769844266) (lf 1957999) (lf 1957999))) (node (node (lf 2885902347) (lf 3539287) (lf 101162317971492) (lf 2885902347)) (node (lf 131403384971407) (lf 918817891967762448) (lf 131403384971407) (lf 131403384971407)) (node (lf 14698569875) (lf 9150512912042392404040) (lf 14698569875) (lf 14698569875)) (node (lf 139104664576181) (lf 134153237921908) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10182836931262867980292) (lf 3383707) (lf 882808892466692138) (lf 10182836931262867980292)) (node (lf 135801968320663) (lf 6715317487938654404632) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555816989) (lf 882780300131205128) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 127550328922204) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627475) (lf 1135014318682636312) (lf 1098979471933669432) (lf 12550627475)) (node (lf 1597507) (lf 8855446045267516456984) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 12819333156) (lf 16443580645) (lf 16443580645)) (node (lf 3162371) (lf 909830487949262856) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3277113) (lf 882786898073387028) (lf 1335435)) (node (lf 15503646887) (lf 1117002671837872200) (lf 15503646887) (lf 15503646887)) (node (lf 51132458688581) (lf 9298122882434240004148) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040714415) (lf 105015306584114) (lf 16040714415) (lf 16040714415))) (node (node (lf 13691338884) (lf 3473761) (lf 108857825738788) (lf 13691338884)) (node (lf 133603213615283) (lf 900815587817930768) (lf 133603213615283) (lf 133603213615283)) (node (lf 12617996332616565440534) (lf 8265069198701746569292) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986896951) (lf 107764958199876) (lf 7986896951) (lf 7986896951))) (node (node (lf 1237015) (lf 102265520603152) (lf 1098971775352143914) (lf 1237015)) (node (lf 8120639513) (lf 7527082313574408159256) (lf 8120639513) (lf 8120639513)) (node (lf 778319) (lf 1098983321566609416) (lf 778319) (lf 778319)) (node (lf 140754468946164) (lf 666607514057605128) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 103914654638229) (lf 900827139535339566) (lf 1044950574888190034) (lf 103914654638229)) (node (lf 13758963909) (lf 8043681221830785957916) (lf 13758963909) (lf 13758963909)) (node (lf 16040911015) (lf 14966030372) (lf 16040911015) (lf 16040911015)) (node (lf 3260681) (lf 891787500258377736) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3227973) (lf 765703198936973348) (lf 1105927)) (node (lf 3154468875) (lf 1080977173353726030) (lf 3154468875) (lf 3154468875)) (node (lf 13893198023) (lf 8265060179407863906358) (lf 13893198023) (lf 13893198023)) (node (lf 2105585) (lf 1004413779926663224) (lf 2105585) (lf 2105585))) (node (node (lf 13892706439) (lf 3244397) (lf 134148204101668) (lf 13892706439)) (node (lf 64325255864357) (lf 1008906378532012048) (lf 64325255864357) (lf 64325255864357)) (node (lf 16711950551) (lf 8855446074954330406990) (lf 16711950551) (lf 16711950551)) (node (lf 113643749955258445950943288) (lf 1044957722384859206) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1253401) (lf 131952334995472) (lf 9002893911361545863218) (lf 1253401)) (node (lf 103916399648939) (lf 7379535382582227583000) (lf 103916399648939) (lf 103916399648939)) (node (lf 876647) (lf 122608164175892) (lf 876647) (lf 876647)) (node (lf 2105591) (lf 891787497707962376) (lf 2105591) (lf 2105591))) (node (node (lf 1564833) (lf 1008913530995081268) (lf 107759388033092) (lf 1564833)) (node (lf 8486466157489772093634) (lf 9298239962830412316700) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835915977) (lf 1004410480183771174) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424537) (lf 828743699055018004) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13356032135) (lf 3342667) (lf 1098971775351734308) (lf 13356032135)) (node (lf 20133543972) (lf 1080987068958376032) (lf 20133543972) (lf 20133543972)) (node (lf 123159128408264) (lf 8265042167208377647162) (lf 123159128408264) (lf 123159128408264)) (node (lf 16846315699) (lf 107764756766788) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 3252619) (lf 882796792604295206) (lf 12013707411)) (node (lf 1098981675520925874) (lf 1008918473160097808) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 51133398278171) (lf 127556167467103) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445854497302812360888) (lf 122609103372362) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10268876937) (lf 918841536568459288) (lf 7453367412465659838520) (lf 10268876937)) (node (lf 139100906021045) (lf 8855355973274968883224) (lf 139100906021045) (lf 139100906021045)) (node (lf 1990891) (lf 1044940126843371540) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 8560054936911655288840) (lf 8658067569) (lf 8658067569))) (node (node (lf 6509830173) (lf 1080963977066709046) (lf 1044950569519480914) (lf 6509830173)) (node (lf 15638012103) (lf 9298059828740921819182) (lf 15638012103) (lf 15638012103)) (node (lf 7181262891) (lf 105015978311722) (lf 7181262891) (lf 7181262891)) (node (lf 3178789) (lf 846770198366470164) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155659) (lf 3506479) (lf 882808890990297108) (lf 155659)) (node (lf 10773348927598900822020) (lf 927851479636181059) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291233316286277107722) (lf 9298059832039456702516) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584210991) (lf 860288695843356722) (lf 7584210991) (lf 7584210991))) (node (node (lf 1269899) (lf 3490139) (lf 111063291478052) (lf 1269899)) (node (lf 1466419) (lf 1008889885857349648) (lf 1466419) (lf 1466419)) (node (lf 1728661) (lf 9298122893429356281928) (lf 1728661) (lf 1728661)) (node (lf 16712114405) (lf 891820484734795844) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268876947) (lf 3539327) (lf 1044938479052324906) (lf 10268876947)) (node (lf 9076653869361651826838) (lf 8264843990133075312664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057741) (lf 909832137216704520) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727732084829) (lf 14966161500) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14698373275) (lf 918841536836894748) (lf 107764756742212) (lf 14698373275)) (node (lf 680003) (lf 9298239960631389061144) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 122608700391460) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 103363220701192) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3506491) (lf 9002902902068126203924) (lf 1089541)) (node (lf 1368201) (lf 927853686511222860) (lf 1368201) (lf 1368201)) (node (lf 1495254455082893380) (lf 8855446060660679245876) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 70926084186217) (lf 105015306715186) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1171471) (lf 3162467) (lf 111056849027108) (lf 1171471)) (node (lf 8929061901273753084066) (lf 1135002771930857488) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14430134471) (lf 8265105227498765598796) (lf 14430134471) (lf 14430134471)) (node (lf 16712130743) (lf 1098986069003329604) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838675991) (lf 109964249595920) (lf 7231952437086679138354) (lf 5838675991)) (node (lf 136901614297269) (lf 8855247886883911794712) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827023) (lf 81370236092436) (lf 1827023) (lf 1827023)) (node (lf 139105000128700) (lf 7231790284410349322248) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 270363) (lf 1008901984982138926) (lf 12617351260) (lf 270363)) (node (lf 47834058006599) (lf 9298059818845317169180) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266164902) (lf 12818677796) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408145) (lf 909801898767892488) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 891803990382395428) (lf 4764803079)) (node (lf 129205167055019) (lf 1008923977362178134) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893165199) (lf 9150512902146787754038) (lf 13893165199) (lf 13893165199)) (node (lf 7986896979) (lf 105015709237304) (lf 7986896979) (lf 7986896979))) (node (node (lf 149534722342920) (lf 3375473) (lf 8560054953404329705510) (lf 149534722342920)) (node (lf 11363716797751741530132) (lf 1008908577555300368) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1843401) (lf 9298276019115222040654) (lf 1843401) (lf 1843401)) (node (lf 13872528070710125199416) (lf 1098987173548294214) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 31337759285257) (lf 138549404860432) (lf 9002920932959310135346) (lf 31337759285257)) (node (lf 138001394393259) (lf 7527172385566955733016) (lf 138001394393259) (lf 138001394393259)) (node (lf 942187) (lf 891817739512496148) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 74774038741000) (lf 2056439) (lf 2056439))) (node (node (lf 1564827) (lf 1116991671687995444) (lf 909835982554611782) (lf 1564827)) (node (lf 8486466157489704943750) (lf 7896017207143898185774) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899593) (lf 1004418176765280294) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244315) (lf 909808493555646484) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13745036271621) (lf 3457359) (lf 891810587452260388) (lf 13745036271621)) (node (lf 61026049777679) (lf 1135030264486920288) (lf 61026049777679) (lf 61026049777679)) (node (lf 131956429390024) (lf 9150593969139103825978) (lf 131956429390024) (lf 131956429390024)) (node (lf 68727597867123) (lf 122609104027722) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161240211) (lf 3449251) (lf 8560199068592405823526) (lf 14161240211)) (node (lf 1499191) (lf 1008919572671741968) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 105012487553032) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 115455097012306) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416393353) (lf 927848735823216664) (lf 882806689282687032) (lf 12416393353)) (node (lf 138551150198964) (lf 8265069170114444247064) (lf 138551150198964) (lf 138551150198964)) (node (lf 8929278100447367282850) (lf 81371108990996) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034785) (lf 7305712368694143107080) (lf 8658034785) (lf 8658034785))) (node (node (lf 270353) (lf 1135014320695902262) (lf 1099005860212736104) (lf 270353)) (node (lf 1646789) (lf 9298167915131978907694) (lf 1646789) (lf 1646789)) (node (lf 16846250155) (lf 882798991828877354) (lf 16846250155) (lf 16846250155)) (node (lf 3309861) (lf 8560054943508725055508) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3309875) (lf 103364025876500) (lf 1204357)) (node (lf 10847144912193109418018) (lf 1008916274136809507) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 129207314784459) (lf 8855355988668131672116) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194347) (lf 882810542271004722) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624270987) (lf 3244381) (lf 12617351204) (lf 13624270987)) (node (lf 63225878437907) (lf 783712100156669968) (lf 63225878437907) (lf 63225878437907)) (node (lf 2007237) (lf 9298140907827865796680) (lf 2007237) (lf 2007237)) (node (lf 16980549813) (lf 945863686705791044) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516339658901) (lf 107212584452112) (lf 7453367404769078444074) (lf 99516339658901)) (node (lf 31339772813337) (lf 6715398552731947221016) (lf 31339772813337) (lf 31339772813337)) (node (lf 12839366271999406604316) (lf 74773166784520) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 68727329366109) (lf 127556167499880) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129505521685) (lf 1008895937198424092) (lf 1044943977818423366) (lf 51129505521685)) (node (lf 1728707) (lf 7379508363183486566428) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 111063492804644) (lf 7047274535) (lf 7047274535)) (node (lf 3318163) (lf 7748515291257270468616) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 9002920916466635718676) (lf 2483200005)) (node (lf 15637733513) (lf 1135019269370642508) (lf 15637733513) (lf 15637733513)) (node (lf 1679563) (lf 9298239976024551850036) (lf 1679563) (lf 1679563)) (node (lf 1657395039200723052) (lf 122608164470840) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5301739535) (lf 3309923) (lf 115454895603748) (lf 5301739535)) (node (lf 1482805) (lf 927840484519739408) (lf 1482805) (lf 1482805)) (node (lf 16577650839) (lf 8855446073854818779212) (lf 16577650839) (lf 16577650839)) (node (lf 16577781943) (lf 1004413780866187334) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282175639) (lf 113262784528400) (lf 882808893003563058) (lf 12282175639)) (node (lf 16711622837) (lf 7379517368183718068248) (lf 16711622837) (lf 16711622837)) (node (lf 12987084341976450695200) (lf 860280997248581652) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056879) (lf 666607518889443336) (lf 1056879) (lf 1056879))) (node (node (lf 221207) (lf 900818886352863267) (lf 134153036005484) (lf 221207)) (node (lf 98531217821735768226848834) (lf 9150503880653881835548) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642341) (lf 134148203995172) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522833) (lf 1044909887320719368) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 801734195516096548) (lf 9597689991)) (node (lf 1053937981793255562) (lf 1135024766928781398) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16174932173) (lf 9150593966940080570422) (lf 16174932173) (lf 16174932173)) (node (lf 7718199347) (lf 1044957721445335096) (lf 7718199347) (lf 7718199347))) (node (node (lf 1204243) (lf 3482023) (lf 9002812839971183280166) (lf 1204243)) (node (lf 134702591025331) (lf 963880277192015888) (lf 134702591025331) (lf 134702591025331)) (node (lf 1646745) (lf 9150593986731289870426) (lf 1646745) (lf 1646745)) (node (lf 16712130745) (lf 945866978798223434) (lf 16712130745) (lf 16712130745))) (node (node (lf 84122774184073) (lf 878300893584719896) (lf 9003056040948131495986) (lf 84122774184073)) (node (lf 138001260109979) (lf 8265042148516679974936) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 909808494965243924) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 7231871349203642138632) (lf 2023663) (lf 2023663))) (node (node (lf 1826967) (lf 900819991971561526) (lf 1044943972181180486) (lf 1826967)) (node (lf 57729259986953) (lf 9297978763947629002798) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175145161) (lf 1044957720237375526) (lf 16175145161) (lf 16175145161)) (node (lf 3473693) (lf 1098959680723779604) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740205143286557491204) (lf 3227987) (lf 1098976173398310948) (lf 9740205143286557491204)) (node (lf 1360147563759845390) (lf 1135043456478969976) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 63228026183699) (lf 8265060189303468556360) (lf 63228026183699) (lf 63228026183699)) (node (lf 13724936103172250681444) (lf 12819333212) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 15944596496403) (lf 3187075) (lf 8560090984400371990570) (lf 15944596496403)) (node (lf 11437512781245968597014) (lf 1008926169741606928) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 138003407855771) (lf 1004393985495842824) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599027) (lf 1044957723190165586) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644179) (lf 981891931351760920) (lf 891813888537444408) (lf 3959644179)) (node (lf 1564859) (lf 8043744270026546003992) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 105014500835364) (lf 7047258181) (lf 7047258181)) (node (lf 1056865) (lf 7231952413996934955016) (lf 1056865) (lf 1056865))) (node (node (lf 15100813469) (lf 963877535123947578) (lf 15100813469) (lf 15100813469)) (node (lf 13490495625) (lf 8264961099116549947444) (lf 13490495625) (lf 13490495625)) (node (lf 7584194667) (lf 1004413778987139114) (lf 7584194667) (lf 7584194667)) (node (lf 3260711) (lf 7231925398996240449556) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 7305793440084505690132) (lf 1204359)) (node (lf 12282355879) (lf 1080973869248479267) (lf 12282355879) (lf 12282355879)) (node (lf 8634004080183119200394) (lf 8265069185507607035956) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 1004411580500721714) (lf 16040943823) (lf 16040943823))) (node (node (lf 13758603403) (lf 3318163) (lf 107758314094628) (lf 13758603403)) (node (lf 92487031319406406267060242) (lf 981870486713761808) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 134154513055892) (lf 9150666034429723279432) (lf 134154513055892) (lf 134154513055892)) (node (lf 8121147507) (lf 122608700588100) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537312389) (lf 98966985670672) (lf 8560199070791429079082) (lf 10537312389)) (node (lf 66524279136281) (lf 9150368770466037219352) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 1044957718224109576) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675347548) (lf 1099005860212703327) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10537361557) (lf 1134996726765027356) (lf 1044946176841678922) (lf 10537361557)) (node (lf 11953832472922519257092) (lf 7379517370382741323804) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16577798375) (lf 115455096930340) (lf 16577798375) (lf 16577798375)) (node (lf 3482023) (lf 9002893888271801679880) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 1098959680724238356) (lf 10000343173)) (node (lf 15637880969) (lf 1008919577168183374) (lf 15637880969) (lf 15637880969)) (node (lf 61028197556295) (lf 7896107283534492270646) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194345) (lf 891817741928415288) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301985295) (lf 3260777) (lf 7248511012) (lf 5301985295)) (node (lf 29140480991253) (lf 1080962874132037648) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761481) (lf 9298276018015710412876) (lf 1761481) (lf 1761481)) (node (lf 66528440393833) (lf 108858027245638) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282159239) (lf 119859854393360) (lf 1098981675117740082) (lf 12282159239)) (node (lf 67623924883483) (lf 8264961083723387158552) (lf 67623924883483) (lf 67623924883483)) (node (lf 17248821409) (lf 1004400583371014164) (lf 17248821409) (lf 17248821409)) (node (lf 974959) (lf 801715503818375176) (lf 974959) (lf 974959))) (node (node (lf 10551960966120767406094) (lf 963877534721294388) (lf 9002902928456405270596) (lf 10551960966120767406094)) (node (lf 98531217821735768159698950) (lf 9298140883638609985564) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196222757368004680) (lf 1004400584578973734) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3293461) (lf 1098953083654602760) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208351879) (lf 3195211) (lf 909820588183601188) (lf 11208351879)) (node (lf 20133003300) (lf 1117012567442522202) (lf 20133003300) (lf 20133003300)) (node (lf 15101173961) (lf 7527172404258653405242) (lf 15101173961) (lf 15101173961)) (node (lf 16443662515) (lf 1098983324787834936) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570256915) (lf 3195253) (lf 909830489962528806) (lf 5570256915)) (node (lf 103916265447573) (lf 1117002666804314128) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711753881) (lf 9298240000213807661152) (lf 16711753881) (lf 16711753881)) (node (lf 16712114361) (lf 1044946177043005514) (lf 16712114361) (lf 16712114361))) (node (node (lf 12416393367) (lf 900809545872900120) (lf 1044938479991849016) (lf 12416393367)) (node (lf 9224227824150620029082) (lf 7600977376260437671960) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 1004418175557320724) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 6789167505832317108232) (lf 1958079) (lf 1958079))) (node (node (lf 1318945) (lf 963877534855512118) (lf 8560235117180634153034) (lf 1318945)) (node (lf 13490512069) (lf 7896107279136445759534) (lf 13490512069) (lf 13490512069)) (node (lf 7449976939) (lf 1099000915765919782) (lf 7449976939) (lf 7449976939)) (node (lf 3440927) (lf 747678909252026388) (lf 3440927) (lf 3440927)))) (node (node (node (lf 900803497552822404) (lf 3359063) (lf 909828284765110308) (lf 900803497552822404)) (node (lf 11745419407) (lf 810731499300257808) (lf 11745419407) (lf 11745419407)) (node (lf 12470512453668770955282) (lf 7896134315027861192776) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250566708) (lf 127558315638888) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 83417800140907063963435012) (lf 3441021) (lf 7305739408983605051434) (lf 83417800140907063963435012)) (node (lf 101717107859607) (lf 1117015860944044048) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126021967331803290) (lf 860288693024784392) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16846315739) (lf 1098993770618060882) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361555) (lf 1080953530968047640) (lf 909828287046959160) (lf 10537361555)) (node (lf 21475885112) (lf 8265123213309972791320) (lf 21475885112) (lf 21475885112)) (node (lf 7315693605) (lf 105015306240036) (lf 7315693605) (lf 7315693605)) (node (lf 17249018097) (lf 828737105475076104) (lf 17249018097) (lf 17249018097))) (node (node (lf 303139) (lf 1080966176089964602) (lf 303139) (lf 303139)) (node (lf 1663051) (lf 9150422829054728552500) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 105014769713194) (lf 8389533805) (lf 8389533805)) (node (lf 3195179) (lf 9002812830075578630164) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p34358 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23ec47e88d0a50f1da4942c1f307054a0e30785ff0c6d4a063b583808a6f14843b98536a4ff02b43bc8760a4fb0e4c297852d079d49ee14480970192107a09cc64d01b219f409c829c902323dc40852798bfe180465d5277a4ee160c2bf91cca4ef428c2bd90a4a4eb03c424452738f4a2112938c035074149be049841ca4db14b4907802d02fe0772935c8351013241c404526991461f4e47e87d2815b1be437b856e815302a400a80aca4cf024c20f52658df61cb2931c17509dd49863078638a4bf024c210525d907a22a645588a8a4b7010c072802ca4b31bd40bd8342a4af0ddc38292558c2e1d82929c52b06ee1c1c3b052518cd203c4158524f85860364083524d8af2083a925c7e90f4b23e43d2524990860e8a923c6fd0ec149163bd8726a48721fc48387c2a4834874421439d87120e7291fc7170cf948f601e80a6a4770e241d25239828e041291bc425014d48d6051819f034a0772919c05900ae004c9149231869a0772917c847118f239c46352298352028a3c9c79311c219f2912c6b902860c3290ac08f2429217642e88f71085486e42e88f70fcd485600e8015011a01fc901c16102ae077282fc58100720e925c9c6670e0e0aca46fc0db020d21961c7864b01b611fa42fc10710a31fb43dec8cd0f79213e02283aa902704bc351815510031b343ffc7cb115623ca3fdc6fb09f91fd604880a28fe70fe42ed879b8daa1b843b0478d872a1e323cbc79702c604923cbc0e503ba0564092478d8be2027420f47898aea1e943d4878d0f2e237c460867b0a9216fa398c39108760fbc1d54543812209e412b40e581ca038c0ee40018002150c019843b006200bc0568fd50356425a2a1c0350066428a09cc81111ee2372038c5bf0013417c3f940018a8602d4038806f016e02bc00080090e6248a421d8573006600c401780a70122024c3fe8fcf0ff63f0409c8fcd0b2a489442788510f121e3445d885f0b7a18044094139803a10ec1c883dd0b5a0f347e480931f9e023c6988d2d03523f440ee842b02722d3a398c00109320022171c52f0c4e1142004c035006600c401780090006363c6c58fcb2462109421b9215213e1784206885d10be21943c4878d0f2e22ec46e87f510a2200490d9225209a426c103839300ce16b490182e3033e069404f879a800300cc018802f00021cc41f88fd28e630004019802f087602b40d583f121291cbe39787450e61000601a8033214248cc0198035214200c47e582110002426c1f38b93048648bc3ff520184160b749005233846241325c9c035006600c47e58d8b211606ac5c98ba50c4e0a22918c035006600c47e5802f015a48be0d5908a902700240018812a45b04dc19681708ff715cc00480030b2e486c3f987f50f121e3445d885f0b7a1804206479ba41e0772003c79b0ff5000600480070002166c10c83bb10af1fe444f8856a44323dc42e521d8f12213a90dc0070002165c10c505f91ee22ea2a1c543087648b23fec5e30bc2417a3e8c8f70ff9150e01a8033214600cc01a8543032602d403880b7006200bc0048003245a109421b9215213e1784206885d10ca1e243cb88bb11ba2004171d21b214a00d401980311f9600bc003800321161f44171824b067a0db290dc5730e2e028c012921b0d86488490e522d832600bc056522ba42e217a914c02f087602b2913c13903b9445e2f185e1222d21e63c98878a44b002400092238b2a0eea45ec78d1179486e2df85490ced150e2a1921a87e316241f8521b832600d4019802f015a10ec8268231214120563c98814a42f1e344284543832600d4019802f0a861f42409c5e108191ffe01a8033005e1f4605680a3012210ec82e47a190c2239c43b479f8fea23e4409479d91f21fd21f8c39107e210ec1d54543816a01c40dc81b30062001c00092172436165c10c87f30fea1e243c688bb0ffe22c43cf85430bc617942de85bf0eda18dc468879d0fa606623cfc0b5037206cc01980310012001c001824b03321f443eb87a10f3e20a4403834304ce1bcc2b98552a437064c05a80b7006a00cc0178009000e000c000921b04321fd43c6885f015a028c2128093242a179c206521b8b32151c2a09217032606e40d98033006206643e887d30fae1e843ce879f10522344403921b04cd487e3cb8864a43702d405b81b9006a00cc0178009000e000c05680a3084a024c90a840d10ba21943c48797118a200412583430e661bc431c8604a42f486c00480b7000202d400382190fea1e3442f8193037206cc01a8033006200bc00181990fae1e7c40382670bc6485a90dc0b5032602dc01a8033006200bc00380012436217c3c687f5042a0bc405680a3004a487c21d92219f9641ec16f908aa43f10ec90ecfcb20f605a4092521b8a8e00d4019802f0012000c90b521991ee1fca90bc0ad084a103405680a30126485621d909ca4270354908c8a70f67235c3d9520f827a0504016520d827e04ec016520b826a04cc01652098df6061427e5207816a034a902c2d501ce0ac25a1c323062a0c845a15203879a114c1e7520181ce197c15851ff8302061421051fd8e961d241c9839508a147ee2ba86c30ced47e617c833aa3ef47dc8fc9099057244fa8fcc2bd058e41aa8fbd079225a0b048b151f586420c8c4c151f380be018c0ee439f87120e7a8f8c1f30701) (ReplayFast.packedGroup 6 0x4cd61c19333a61e0342998d2f30c6d1f563ea87c702a54cbe209932d831e13fa3edc7db12054cae0bd86f506894ca63428726a64f04dc187532584ae0d8a991d30f07054c860978154a63f1dac1c1531d830a13fa98dc5ad07994c664149222a62f104c27f526983ce49a2976c6f111fa183c12288cf101220a497682748f9b063c38384fe8c771f3444846358c761cdc31a531583ca4c42989c1e70a23144495a53118eea0e0a987c7b510794c360f9930b8eee4c261c19307907a22a429c53058706099c403c80710754c0e3bb8382a6031a4c3935269a5c249a40cd52ff8f66034a97ec8d50c714bee04980aaa5f3066c97bd2690a694bd630683af08894bce41f88daa5e3180413347c58fa61f12977c7cb10790f6e1d783daa5db06e41a252eb8a6a4ba645488d8a5cf21b43d652e58c2609da3ebc0d50f661f5a952c87910914a26944871ca52714d4941c71d24f723344515271816e3082931c7bf0fc149563cc88a0a42707c49098534a49f015c02c81dca49b1e543f05249837e22da3dbc0d10c6e1edc46d523f8b024b4a91ac09f005948ce6109229816e034a911c2430689243e0788669056524362c092489217010c91a4909803a48ca483c3d7254904e61028138920b0e5493d48fd8ece4a0a47dc57b247d23e60f180cc91ef00d494948ef8df249521d2c3890749239e1c4927091c3148c93148d78716488a455c1ff2499227e01e9228911f00e492745438412150a14cc2050531092e101824a88230e34208484183de481a1dbc38b076d0ef61c583bc8437080410d42178402085a10cc201043108561008214843b080410e440d871a1032107c1ff041d0a7e102829e853b081414e43a187120e8223ec38f08f90ee61c583b887770e2c1dd43bf87160efa23cc38f08f111ee1c7847a89df148c27744438a4e110a3eec8410fb920fe420883e9063210441847cd90821f323dbc8410f6d06fe45581be8fb322ac3ec486b915621aa438c8ab10e120ce455888e8f6b22ac3da47cb91561f2a008c83300211fc641987f08f5720cc3d54819906620623cac89f0f29226e44f889a90f7227c43d48d591ae2352437c8d710dd203646b880c900f235c403481d91de2072440c8ef1101233647e88fa911723f4445486991fa21a2415c8fd1055201647e88049167241c4594799920e1e62444c907111121fe483887e90db241c4364829920e20a240fc907103d232e46688e09133233444c4827919a209a0bec8e702f9225e473889690c3239c430461591f218523f2c8f70fc91e1e47b878690e723dc4394743921e1d0a45cc9090e8522de4868742916b242c3a148b3920a1d0a30ac8cb0c29154e45a8552916322cc2a948af9162154a3f2c8af0aa51f8e45c85528fc322dc2a941bf8fc606fa3efc7e1037d1f763f281be8f9f1f7c0df47998fba06fa0bec7cf02f900463cc80108f2b1e5400847918f2200423c7c78f00211e2e3c580108f0f1e1c00844f18a4613c2276c52309d912a629284a8895b149425644a78a4a129a255c52509551116293844488170e34205440f871a103a204c38d081111fe1c7847e8a6b148429a45338a4214ca966c20925994b8e0f992c286bb0ddc1ae47fb8a561fea953c377254d4b860f88536a3e31ddc8f84229818a08a2937c39524dd49d63349274a4bf0e5492f505f8712417a5c9c20b1725499e1ca9266909f0e444274731808a1cc2144c37b05111146297845084a7082412942578412095a12ac20904a90eae1c883aa89f314ac27c4423872a108a20ec3950839106e1ca841aa40b082c902430b86f20c2a187c379061d0c461bc831086c70ddc1b1435b86ee0d6a115c207045509661048258855b082c15642b184160ac2244c39709110f361c983cc897714b425d430986f20c22186c37906190ad610582b4855f082c15742b384160aca12dc20904b50f3e1c983ce87970e4c1e543c787260f1a1e4c3930791107e1ca841e88430e5421045018a56140227ec52b09f913ee29584fa89ff14ac27f51ff872a47fa963c393258d4a661049298a4a3082c928522586f248921f8c04507e14b7e2c3869aa5bb054c96dc8a50f8f23bc3e352d980720e8a96bd29107454b562b0869a904b2094442c8ab110920864778820a5a719ec1d192d18f7e238a967c0d9256d4b3613d809504ad4b2e32188e2a59316ac2d186e6a58f019c2d683cea58b0314060802c87470e241d152c38a421ddc29a47db90821f6a960c1f325690d7637e835c8a73148429c52bf8c32185c2b752bd86f204dc18452bb914a23b647788eca5731d1c3a78726a56f0e2401c810525220e8a95ac5210eee14d492e8382a567010c3fa435f86ee0d7a958c1c1039605c2401c83310054abe0e481d702e14ab695481f5039606b2955c5ab0b4e1d8214dc20505354aa60fa8170a54f1bf41af52558ef64952952c595009e16fc951c077254323043d4c89f0f514a7e1c983eb0b420f2a94ec0b504ed0d861bb8360a5370ddc37e8360a53317c404e8258a52f15dc2df52958c4a18842b7529387b215dc1d1484b9686212c18d832717f1212e5a18b31063a2c8a1d2c57d07491efe44f884a8c87227c3df463f8c8618fc3b05291909a1f0641987c0a51f157c2b0870884531d543a8822905114a3630780b504e94a2e3b386ef0bfa142438e86372513)) (q (ReplayFast.packedGroup 6 0x50b602e83cca857022c2f3840ea853064ca11542786ee0de4078c0f10cd20ad2a12c0410755508e385837287eb16241fa884ea8430deca0fc645051950761bb837b282d506e08292cb0cf550660d5836c9b77197c1574d779b7635da6ecc6df067536ee1bb837b1bb209746dd94178122094a428c10510a222aaa0ac6bd0675504e1eb85952823013c1de540f806e5036082940b90a2083aa04c3d30b2a4a5a9ebc03b27ad501e25783eb280b16841e6540397ea0c6c5925401841e4ffe33d93fd91961fb29fdc6f111654fe640f8834a7ef1dd45ff46638cce198a38ec6f10e394fd6342869325294fce35186c4985702fc61553f18066160c163924b80ee492c10753ef809a00d403b9273073d4fb6097876f27d707b49f4c1530f8e229429c53e7831e1c1c27e527b8ed249ea9f2d30f07094f8e35b8310a7c307c460c53df874e127a9eec51303354f6e09786a309514f663f887e2a7af16141d153d58a0a32ca9e9d20d005a0a8c186525b8122082492d52f983ce05d428392f8a4f30c7c09686a505ed32de93c8cdf0c0632da9e8c14309752c4e2828b12a79f1bbc94953cd8d461b229e5c0ef01d60772258c4b1093d4b6e0f692daa79307ac3b5832107014d963b586ef0a124d929e3c377030607729e2c18306c121b6039886ca787087c144538f82624e3a9e0c24526554efe2ed8240a77b0d14981d3b907051bd612286f502f64c0c9ddc345277320ac41b5383a7060e829dbd26b04e94a6e1b4929aa76b07cc98153b38e6e0e0a9d8c183254d4ebe18a8ac8a51b07bc9468775101220d41c2537b91664dea5fcc77303e22fe29d6c7df01a14eae01e80a28faf078c3eb8198a4ab148409792550a714e8e9d1818905594ea6026821aa74f01cc0aa53a3a4a24e8c15753a58bde09623eac6ef0e3906763ea819ca747199c27e53a1807e01fa9cfc13b06114e7643788a6a7370a4492c539981ce0ab293dc53524f61c6a9cbc489093d4e560f48bf8a5271da49495393872e0e5427d5391830606b291ac1350266028491a538f8d520bd29c6c18d09fd4e2e00f81248f8b1f140cc52e7a5ce034a3edc7db03354e26108929ca70f010c0515385917a22ba0bbc17706854e0e2df9381917a21129bec03f249e00b29b1c7c710720e129b0c5a907994cb612b82530be24cb261cc881114930c661884429117222c4514c358706066c610c7d91079306605b80d0981b4d6c1d14bf98c1a02dc3db4b3190fe228429c48db91b620fc9884ac182fe0604016486d825a0552133cac104ce2fe4598846308ba306461081ef016e03443d6886d26de30e49b0873717fd2cc656081ef186a1dd461a8bf915824df405b8c2108b230342698b3100e64d8a9bfc7b310764c429becbff15810c0e0ee830305111f7e3d987dea6f7233c31b532fa65e034a94dc18325354de63bb937783e214e29a3d347114d4c260f89308a6eb05fc08881ac973b07c45ce537390ba0e8a9b8c7470e9e1cb29b7c76b17fd4db63be936aa69b21b42214b9d8eee2e72358c6b10ec148ce2008c2b8c26110a331c6630ec12f4e3098274973b4c1c94345118b7e22f43f4426795822e749198c190a224d34323845d1842099c1458bd284cf078c05b80d10f6620ec3d6886d04ce184c221840118564c7c9328c38a69b30d42888ac1269a2e729b5c6fd0e594da60b9819a98634b9c068451195822e749198c1903c614446185317816a0342919cb9d15824c5c2318c3503c61dd491953179582078c6188777262e0a2c99c8bd2a62f2b0461a8c310eee078c98b536782e61bc41a252278a5a489a133cac104ce2fe29b2c38326af1c74938c8cd106d099e0f7826724e2118c22e8c19184202dc9ab87370ed630e406887ad10da4d8622183ff080230ac9afc6fb26394d5e133845d18424cd605b8bff83de4cd25fcd30d1861045608a810b0059273e1228344939b22d444084aa84cf2b049b08c19186a49c44e789cd26be0da45ff877503de18049889357266a20f441a883710762f4c05781b9016602c405b87b51052201446a8c2101aa099413386370c6a189c000824311561cf414487e70686087c3c3829517f14d7e9b08c1926be30d461c87670bfa07bc988883b11aa18dc3068c2109a62cc49b2807308b230329b2c1ef186a4d8e988883d0f6a03529b0d35f186a2b043ba81ef246748cc988533d80e6034a919c83b11aa20f443887b508aa4cf4919535f986a30c43b981f3262f4c1c9885313830a4c5a96dc53925b60552938d313186a2b041458bd3016a2e740f2837506da49c4618933901a21cdc3d6886d08c630649af845d18414d7e37e935ea6272b045ce9271269a30c2938cb9d03ce49c461a828b15822f4c3bb9338a4e32b045ce877306ea4c4c60c81e726c2141c61586fb24e14d869348b9ca6bf110c1ff8401265a30aa997c7c70f6149c61b69335265e49c29aec20f26b71fc44265359a42214e29abc0b5048a0344946935590121eb29a9c1d302e14d461c092ef02a94d3e05f8444a69b4c5441e87b50eea079406a9335016e308422c8c0d00e6134c598534b8bfe1eda95ac1e50a264ad29a4c7070a0149a60f392e124d2229c0dc93478f6603429a2c3af26871aa49a0c13109554cfe09b830ca67b117c22a8c0d1842183499dc0b7088a0f5c31c5339816a4cd299bc0430149) (ReplayFast.packedGroup 6 0x22f442687ab045a36446778d832812343c361814f1b6a126c6964ec3a8c635dca1f83d907aa3b0aa32c0db020950e616382cb1a815056107935b074107666bb823103b1498e01d803519dd3c1636e85da9dff036c764c37706f2509c15a865f1dfd3ace06c80db1afe509c6ce4e8d858e083a735c035074649cc03a4e5990860e8a715c79310a9385e01a884d108a1eac45e8077063e4a5a685c3d307b2342a6ffc37706f20dec12a943904a507666ff81d91c2e15e42bb8d8a9c2f3a842c28da883b337fc0ec8d769c1f08bc6bb4e0786ee0de407382b49bc700fc0b383fb00fd35f63ff81529a1f013c03b4cff9a4e1b0c67f4ce5806e053c92546518ace1a6a2fcc147282907660ec85f9056e524c3288ce51b520b047154ce5856e524ca1f8d0f1b2236bc6bf864d19c9343e15b949305820b1c1168e0e8ca3362c1608e168bf30764a1f85f91d1a3a846c58595045e34141eb8033041e1fa445e85bf0d8608b471c45f983b250fc2fc864d1c0e35f46c88ec91a1e0f6432894671d661fbc21487bf11cd343ea1f8ec92912378c68785e328da37ca6bece071afa36bc01d94731a4208cc72c820f0d861fa470ec8bd281135f6703864d1cd633961178cef19ca1654102838928d2365ca368d7d0bc651fc3f045f983b217e46d48f170076083c3f787bf1e0a0e922fcc389287e498c6c88e1d1d9207fc01d94271d72192c10787e70fde1fb43df88cb11ee0e9433e94870bf21f92931c3d32896498c6d79459807630c2931d42707a616541c4837706f20dec7358d9d0c965164115855f0ac20ad401280e704b634b46be80390406178c93183a2a8b30f4c1c4837706f20dec023801d003e016c15a8cef0ace23dc12d88431afa080ca2c4e6b80760f4c618cc0d041d0766a1f837706f20764a32948528920adca258e6b003e016c15a865f1d5a3b3c6938db51e4600d4618820e9cd7512415b944b1cd6523aa4ac04f029e01da735c37706f20dec1158561056a039c06b82b7292a36d469682d7256e360c0a78e6aa92b00ec60688aaa89750fc70b8e1d1afe38bc01d9495115551261bb837b292635fc717944b0abe0974a245495986233ee1178cfaa8970ddc1bc837b0456007412e944aa9270ddc1bc837b055e0ab42b0801f045552461bb83791d5a36ec70b548f86ee0de47568e170cbe0abc16d8e64a90b50fca428e8d07ae5232a42d43f28d70f4c1ec9484a8cb0ddc1bc8f1d1c56197c15782db1cf907660ec8ea11c0f36a478b822f1a3650fc76183d50076381c76f842911ce21343f8822d041e0ae47294e07a8da381a782c42d1e0907660ec946528d552361178d04a8cb5194a45c22f1a415196a4494651a1f08bc6875465a8da08bca324de380760e24a43820506ee1f8c3f888ab05720974a4192991bc608cc67c548987fe520aa43d43f06f20dec2c785950456016c68554838eaa0ddc3af837906f6520c2af85f3045600741295485845e342aa41c37706f6097412a822f19f151ae0ec8e6b845e33ba0ecd43f06ee07647468d911d9200ec1ec86511d6610a41d0884d0fe222ac15b82bf1a9e50647354651a87e51b4a3541d983b2362c6728daf28d219446cb5469806a16541eb804f0716081421485e10742210c4268845243a1f943d594688ca300d4672859507ae013c1c5820528da35f42f1947f11821f842de85bf0cae1954328876d0c5a22dc44294810742210c426921d0f560ef49ed8076a90310b46d1547f806a0f5ca3dc7bf074530c601a83d70fde1efc4738429186107662ca83d7287e1d7c0ec803328e63a9ca3d825d0fd237b445e946d0b7a1144315947d88d6133c234547b86ee22ac15b82bf1a9250647325473a8f20f5ca3988e6a8f316541eb947786f6211445e85bd28eb18ac1465473806616541eb804f071623dc421884d108a48743d588bd11ae01dc03a85bd0b7e07a405b876d0c0218343db4c318b2a0f5c02787e70fde1fa490e87a9117a235c03b80750b7a07a405b862d186151c61bb88ab056e0afc6b694191d0151b61bb837b0be2027412d5469917a235c1de86570caa194403b85bd0b7e18349ed876d110a22daa33c033058222aaa2cc595071651b26ffcd77287e51642b885890b160dec1bc85550456016c1bb8557003a096c2ac801f056a519c02394691bfe3644764946b84ba37caa34cda91e2e381e12e8e029bff0ddc1bd825b28d635f47058de11c0e00cca3482c11bfe22ac9fed3fd11f551ae2ca838b040651ac6da8daf1afe51a424c85e30fca34b46d188dd058623eaa35c3d7006651aca37c25d1e4551ae1018595071651a4a3582c111561f9ca36d21d0fca235c2f385e3087a107c771546ba8d2080c71784990bc634ec71387e50596237447d54698c9a192c2458e22a8cf3484677946584ba33e29c2d3850b7d518e1188d76a8c3004c1d5545f8bce1032624cb6906363122a2ec7e7041d516e2af841ea8b301141f783aaa8af11f4a2ac87910a914462bc85111155514e01988aaa8a3160ca27c2c1041d513618e8a80a897094c6f0544984aa3782428c0d9057e2142a23c5831e39511643d87ee8f2b1e543f754438eaa073ca20c48b09f950fe1bc837b287b16b4033822aa87700dc162814f10a150e62af801d045550de03f9435803a0292a19c7f1041d50c6223878c876f16541db542f895e))) (q (q (ReplayFast.packedGroup 6 0x4640bd87d717292a061bb8379023a048459a8a81160e05ec3eb4d0b83b20bc42478d9d0cae0a6c40b87bf1a1533be6bf80d900720aec67781050f7a2124685d23b290236ba677c03903b20bc40a78cef007a342c0ec804700ba36442cd823d1b520f4c1d1821b1a43001c4264d0b87f6342a688c2170a920a6a673c69706e517d62fa8d1119ce36d416d8d869a17051c0a7807f19dd339e2fa8d8b19ce34446858e071a9d342e6858dae9a371e1c3dc4d0b9a163acc68d4d0b9a16346e69682d91b0d342e2b394271b3a192c15b8d0b11c6346c33e4d0b8c96342a68dc7171b453446a13837706f24e646904d0b8f7e342c212905e9a1721ec3df847f20be138c214925f1b2d33ee0a78cfa9a0b486410c4cfb87b24ada673c5f51b16204e2be8dae8beb17d42c2857f1d4d17d62fa8cfb1a0a509c6a08d111de6342c16580db19ce00ec10788130fde190c3df8105020e417c1d18147029e064c21283d11c1e346a685d4271de6036c01d837706f23c7432f8d0b056a394c6b38017003e083c3f786430f7e04141d18147029e0f4403f8d1a9ab7005c01280a69a2300eca13823b1ab60b2c10787ef0c861efc82f83a3084a0f4471c819311be04247248147029e344401e807f1c7f00740534d5b8076356c6b3820f0fde190c3df81072476064c71cc4250151383e01e94369acf0ddc1bc82b7058a0abc32f8e5e9a83359c707823b1a81383e6a2837706f2383c32f82db055d383e189803b1ae650e410787ef0f7e48ec6f9cd6d085a35826adc0d71dfd353e3369427093d3526292847c9a4f168467448138596204a685c37706f2197c16b82ae9a0b17d4a108ea09027083c32580db071e076410087e70fde1fb44398643119611f423f88df020a19ec33e86a3025e1bbc286817503c21d94366881311e6013441981bf0f0e02142774cfb8bea0ddc1bc939905b239941bc837727320adc01d8cfb19ff50cc4724cfb86f20ddc9cc82d919f608f473e4b17863a0c9c58b4cfb86f20ddc9cc82b71c0e19249008cfb0076083c3f787bf247619ec791842d1e2133ee1bc837727320adc01d820f0fde1efc16a8e070ab215841d183d10d7a0764108824119d319142ed463b809a01da2fac28f03b208041bb83790b2e34141c4803b0c76480470393990c920adc16a88ab0fce1fbc3f687e924321f943df88cb117a17d4674804d07b2086c67d82188beb17d41d14ce99a4e33fc33d45f587a6342c2fa86c319d238fa2fac1d90b2e17d42dd4d0b9d9e33a602e8de28beb48ec33d85f51e452386361867a8c77341431d803b071207642cb837911c233a402683d911ee210c426884524321eac3f888bd043601dc45592970632051c15b86bd06763502470c03b06ee0de401e88e11ae6197c15a82af004a0adc45587ef0f7e48dc91d48e1a84e356c01d81d90b2e0ddc1bc864b1a160adca1c82ad003e2384a3b83a291c300f41e888e09a1700f401d88ab0fde1fb43df88cb074619ec1e883d30d86353c6a0805d11c305bc03f463b9a0a00ec1c481d90b2e509c100837706f2352445587e70fde1fb432187bf1196342c82f88f707460f441e9863b1a223ae401e805d00fe051c0b781051c92035c36182b50c9219ea31dc87301b6192c46f81050fca11f423f867b0cfa078409784030dde142c47086c30c7605526f6c017003e01fa685c03b11561fbc3df86431a165074a13837706f237e470580db0cbe041c91d8ded0569342e01d88ab0fde1efc3218d0b1d92035c083923b1bdb064c2128d769a171fbc3df864303b2165c1bb837901b6041c91d8193084a342c15a8d77802e00940524d0b8c92197c6854d49a84e0ddc1bc82b71a430abc32f849e9a170e240ec82010fce1f942f18f229a0b0a3c1bb83791a0a0adc9cc949105963522682d4271d2e0e3c0ec859704020ddc1bc837b1a0a0ab49cc82af004a35243248567006e096c4558ded0fce1f942f18ea69a0b341445580371a920b647324d0586f61fbc3f48643117a34846829475284e3a5c0ec859706ee0de42de85bb07a2342c75682dd0cbe352415a8037003e036c01e923900fd34860ec859700d61fa445e8d210b7618aca364d218b6207641088d0b1d5a0b5c1204d0b8d8638e41698e6499f71fa445e87ef0f5201d403b85bf016a07a4096831f0d4a034417a88210f6107666bb8e0f24c615e40ec8033281233eca4982b711561fbc3df8ec328fd33eea048d0b1c1e498c2bc8d7728960adca2441d99aee0de41bd8cfb1a42076470385610456016ca3141d99c1e00dc01d81d908763522690cdf31aee33eca4982b71c1e498c45587ef0f7e15e40ec8425287e3484a464cfb9a1633ec6bb546d86f60a32685d4091a1551ae03a92a10b7937ce70781d91aee10e4a41948a9a4351ac1d04d0b9aee08bca36947f1aee37fc70792630af20764212943f1a160e846f98cf999f209746904df3909a1fc46bb8dff28da383c9318579287e51e46f9825d28e151fe6bb8dff1c1e51ce6f6825d1d4d51b66bb822f28c7383c019803b03b210ec6825263a8c63c5c70794631aee0974931540988760762931cdff1c053b0e707803303b2109476183a09c1f383ca0481d924c651b2a04d40903b251b621d8d8aa8d316542de546780b6378a915d22b08195026a318da90aee07642128d77287e08bc68583a1108a) (ReplayFast.packedGroup 6 0x36433d81e1032a0a6c66885130cf93346294852d0a3e14ac2978cd1198604c49ed80b90f9f22043e74dad9b5a3c2273ec12f03da1da496e85349b5b51d4790858124762124325884310e611e423f80db1ad6035c0978899109a1fc40a38e7f00d600fc6d682b7276e04940c98e7c9cff160491d884d0fe239fc6d6c20f1b5939fe68f85812476210c439864b08fe036c6b580d728ea11e40978849113214a429593b729121c4c33a8e7f27d6135466b851303562ef29f5c2b71ad651d40a385290a5a14ac29793eb0a2e32440c983d5024a3b1c00983c8a913226446585810a2a4fb433b54878d7a1382a3ad4731dc23c6c2f094831d4a10a478494751dee139400194871e42192c23f800f000a103c42e83a4a90f51d477b8f0928e63b8427294831d4a3c6c0018b951c5a521c6b582dd291236b2001c4290bc221dc43c88611092103c00183a4a913521c6b594831d4a3c24a3a8ef728e63b842728f1b0852178401d83a510864884439840f172a022c7168e050cbe039c15983471cfd521ea418ea51e1251d477b94731dc2139478d84290bc200e406d83a51086213491088730f82103c5ca8101020a022c7168193056e3814a1c8e7ea8eb3c6ca398ee129063a94214852d0a560e5c93a8e2d091e35ac01c80d928ea0e92a42c05d24f9520e2458ef7092e3c84a398ee11e361d4c3a5852b1e121c9c21584e50e2e10ec65a54818bc210ac2728408a8ff1e4c4244b99982a2e642838c12a8f30fcca1254778ace12226a7cd4f109951d642687c1020a0afc6d654738a5614bca38c43724dd51be295852f28c702742f88422a8ab197c15944a5894a128c220843f249102f600e80a2817302e405e8786a89749c438c5449868e0dbaa05d40b01fd50fe296852b1e5150e61a3836ca86f141c5b154338d2e1caa965d2cb0cf92e16186830f054a089c2b74b0d961a50cc5bf8513170950ce283850d171550a609081aca84f498c7704bd3817e2f4aa0cc7530e96502634b8726a7a33ca424f53b7858e36b29cac3ed1de54c6e01d8daca5fb02fc30993b6a5b7036c325924ca4c714ac297926ea48f1dd430681ef1e7f3cfc1c25239a5d218e291bc77506fd3cfe97e883a9dff21343d58eff1a1d3ca61cb92749e3b0b2c1074f1185de0cea77fc845117a21343d58843243a16546c8804f0b7a4e5403a4ef380ba0f22767c6a3025e1dc4193838510721f1c44088ed02aa12ac1eb86cc9d931c1c0c783609d871954378829c9d73019c98d4b1386ce4a9a586cb0d16262c3a759c77b248d3ab6198830e9d4f14f42364ea18aee119c23684250c563a5e1ce8e87a70216f273ec51b0a2e1c4c96d4e77867a0962738c0550431399673282c105863c9a732cf2905963cfa72fc5a10795394e2b382589c9f0d1c94c4e4990e61ee2717d45508f1389e37d84f89c4717c42104d119a220a72709c16d02be07726f9c597009a08626f0c347056536462ca83d7009e0eea6c5c5972751360e00387e28f3b1e743c54d7f90fa353e3e081049a8b1ae49e84d3b8aae155422383cb19df007420f4bf3a54a48ea3ebc79d0fd11e7e3eb85f51a9e1e7c5f98e1319de0afc6a24cef9c26161401d8d45041e03643f387ef10e6190c3df8107247612347388d3b1ced2fce1758bf31c263a1c6a2864d0b0a00ec0ec837901b2083c3f387ef0fda204432188cb0536041433d82f1028e1af419d8e348f3f353c3eb85f519de1e7c5f982e90b0a00ec6b387ef0c861efc91d875506ee1d346f9872706e2064c08380d91c4e10b4717479fa83a35fc2c2803b1ace1fbc3df923b1be600ec6b387ef0c8650741bb879f1b06064c673836c9b07041c06d848d1c45359e2c28d418076083a3cfc0d90b0a00ec0ec87e70fde204443986430f7e041c91d8d4105e21e7c14d4d41891a39247278d3b8a162e523cfc65701b207643cf8299091a09146fc4cef8fae353c2fa8cee9a6f2cd43644cefa83a33bc69b825d1ad933be6a08bf3283a359c677946f1c1533be06c8cee97e72fcc69d82cb1c613506a0e8d411aff35fc6b682bf1c5d35fe6bf825d1a6d35fe15f825d1bc135062c2803b041e1fbc32187bf247637cc6a080d91acf378412e8e2e9a830b841bb8379020e04140c981471a81353e3eb941d28e535061b8868d067533be3268cee9a2320443f3479f9a221f9c10785450a820a6c3cf82169a2348644088d1099df00dc2c18cef041d34b698f87991069342e1708dd8986b079461a4cef86ee1fbc3f686431196041ca14867c97e70b0415f8d72972b038432b847e966b20fc47a47d78fae361a40cc29d10321f8a591c1eb070921ee3b886c911ea20fc1c248138ee20e123ebc5f51afe362c3eb8d8306ee204c43d94191a5921ee4098b3511c62c8c6da864d058621ea591c03901b20ddc1bc836d1646064c42687c10202051c6ec4b3580721efc591cda31b5e2a0621683a490270ddc15b82df05c234b46da80d90072193443d88e30c86041c0c9881306e521ee6d188fb1b5d204e3aa874d0e4d0146100808300a200423ebc8130fad205e272847e8faf35fc6778d2d10f61f5c24d8db5102e19340ec82f101c20a6c40888dd064e19ea43dc377056e50646c347d79a5a1f5c0708817891e36723ebcd2d03b20bc42478d0b1b3a00d432b829b102e21ec23f837706f22a045918bf31562)) (q (ReplayFast.packedGroup 6 0x36fa1fbc5970b2a370467b943f07ee51d43c480311d7a036c67d4ebd8a5a14bc6e792c71d791e263c492af8b62337a3c4c5970b2a37043a587590b62312c37386c304ce1e24327811d28e11e262cb85951b82312c361874b0eb216c437383f728ea14a429680f50062053c95784e119f60f44006878900ed0fde2cb85951b8215042a4874b0a5214b43ac85b1291234d4a41948d2922312c37386c309c20f441fb92d31a3d524667b943f0b2a35ac75e94891a6a520c06d85410a92125c68f94910fce1fbc43986430f7e11fc083923b0a162e52a48d4830a82523e1078ec2a91b33dca1f85951ad63af4a448d352906036c2cb8dc10a8214a42978147020a1ef4321884911c6523462584971a3e0e8c91d83d1084a119aa46c5410a922382a44c16728e133dea448d3519ee520e01b8ec299ef33dc7614cfb829e16542cb85410a9233ec0828d1f0c86125c47188e1189533dea448d350b2e16546e085410b1e14b4297820f0fde1ea4a4692c71ad633dc0a79482a91b165c2ca8dc1291234d470f80d9291a50eca3a548d8b2e1654a45c22f1b9152260eb8759061a165c2ca85410b1e3b0ca38814702ce51d4019820f0fde1ea4a418dc909ae52241ec87911a3d5226294852f00ee011c115828b08d9520e296852f078e49f41e8804700ed51d6296852f1a1a4b1c67b5471893616c476185970b2a37042a085490e9614a4296875918961b9c36184e109320f4468f803b25a54fae021852d0a5e4b1c93e8dc3003a06ac0514dc18a5a14bc72192c71b814ede90c87a2a63748647888216a49701342df800904313b0e296852f1d8535c604882569a9b06ac7634d398a5a14bc7794cdf8936193a3f0c04d2495193e6b893b700a6193c66f87911a99193e69881ff1a72193c6ba931b00a634d42bc838d0fc21efc3c88d4d007610a41d0464f80a64fac69c864ea84f14ac2978093084534e62f085e31ab251bc69c53eb99be4faa327c64f091a357a327cd3100a6193c9f5c4971a99193e32793b7a8e6356240dc091014d193e0ff85791a6a0e3c01d84290742210c3f286570c9e194c42288bd109a1fc4336851f041e16f494b862d0c5e22cc40d8323059d4c6e296852b0c9619346af8f291a7d4b760d58374a5970ac41b1525d89ca391a790c3211dfb4d8c0a94cd99dce139477e4bc799b22f1a78dc0e10cae2062784d381252d354e6fa92c71b7919de38b867699db192c33d4cdf99da0f4c6a94cd999b2141c66f4ef7851a08b41444ee181ce0492769c3d911cd385e1ec8e169d8f0b7c1ba4ec38b2e165475bcd7b258e3652752c1f30eee0e1492e92e28fbf1f7c0694e7f8a5214b41fd8e5782de138223bc78708ee1f92676c52d0a5e0f441ec83c900ba33b2716c471093d34d6296852f0b2e165469a92c71aa536b6296852f0b2e16546e592c71d6d35ae296852f272930762bb8c1c9a3f14b429785970b2a33566e392c71d2109ae1c682dd01c209aa625c52d0a5e377c9638ed2983b0f642df4b958a5a14bc2cb85951ba64b1c76043b589aa11b216ec4e51729016e32f80e705ba0aca029c0530a5614bc2468ef71e120ed402d84e51c590ed6029849b1ad651d4294852d028e0ed41e884e10dbe395c0a78d1f0aa300f403f405b80a6126c6b594750a5214b40a383b507a2138436f8e57029e347c3488dad03ae1d64295852f00ba016c763830f075e312c18b8c1c876b014c784848d1dee51cc77084e528e63b84a418ea500a6126c6b580391e1233541cf884310e64884a3a8dad025e123477b80db071214a428f852b08fe153c2a8864f1cfe02e42078089076a3b1c25583e5110e32440f687dc876b014c2468ef729063a9424d8d6b00723c2466a839f108621cc06d847f0aa20e244268dad1cfe0ed400886530a8a153ca3a851f01123c6c448c847118e212444c88910a2e14540f08715094922460f68891094939fe029848d1dee520c752849b1ad600e47848cd5073e210c43980db08fe153c910852b0a5e329420484371dc136b6295852f1b5a38b6a388ee09c0b1b1447688b49b5b520c7528053093635ac784848d1dee036c272847b00063c6a66ad4831d4a1094213942691231dcc3b48604911b01542cd83ba9063192c96588de80a7014c212852b0a5e49bc7708f1b08563c22029c0531d4a1e4621d85290a5e0fbc233426b90f21e42029d31b1062014c07a84710732127a10ed2bb0d99014e79088310c96160491d88491196014c446867c80a7224479088310c9636b42c0923b109222644218873243248741c494750ea61d2c294852d0a3e0c9433a8f0909ca139c770946f1c0a087428e81e100a61c9c66a4053840604bc351847502a61f0c43f87990956020c0298786843b51d49f685290a5a51d40a386bd09c20f443b781ed0a3e14bc23e800d01ba054c3e187cb0f3223cc36686a10d4a0ef476392c71bae09ac10e48919e4220c43258581247621244658677111b3c2438b8f1a906336b4790858124762124465884310222134a3a852d0a3e14ac77b839724ea38b4028848f1ad5014632687c10b020e24161888f01b219f433d81e102ea3b0c14e829b0a1a13b4096888d1122208441887dd24f201449b34dad9e42160491d8849119621343e0884310220e24a3a852d0a5636b477b839724ea38b4102864d1e12123c6b582c3111e) (q (ReplayFast.packedGroup 6 0x40ba750cff90596452a73fce7f22ae0b2c7fd4e7f85820afc8214e778cc60aca4bac1eb02a5209609886a9062a0a442548825271d25ce4b989750add29ee0f281ef03d629ea736c89710ed387e70f842d0852467270fd18f0856462a6fac60d016e20f441d87b510e2235499d80d29be3187c2b74ddf816a4d1c9704ddd8bfe1d9c31b4dcf816e18342224dcb812209626e4c7490ea21c9a6e3c6fd05420d9c1af81cb0611370e28192e0833705d40f3819a9b7f07949b44dbd863a0c6c5c44dad8ede4f326a9c037059620c214dc64d05352cc63b781ed16624f6a69ac2cb05863602692c3d325b1347e2828b6a902f036c40b4cd58a5214bc2364cd185ae0ac263ac0db01b2389232ec52d0a56197424444a581b6503a1c5c497094a0e2c7554c318cbe1a6a42fc03710be083a40cc5290a5e0fec233438b894a125c6c78579091a3a6c02884e70716012c95780db03fe09746f88e69012209e42a182530bba0cf41a38e1b0cae0afc40c4b9583564aca448c2c5041d12962d88cdf094a139c1e9804b0aee00e41d18845117a16fc2de876d109a1fc40288db3041e0b1477f8e5d04663492443c7e50bba509a329c76f25f11296252822d00a116d670a82bf1b11129627383d30aee014402585290a5e16c424d864f00720e8c42687ab0fe212946c28ea107f6525467944a5841e0b1415f825d1c22379471b83470122065e13c825280a316c4028864f1af6123c6e7857903fe139c1c5804b032e377c32584991b8e0f4c44383a310861f942da8ddc832f16c466f80519ba6139c3c88dc707a6221c2bb83a3108621cc91080511b9e2e54295852f032e12949378dca894b14a428f852b0a5e1394213847b196211fc6528c750a9e194c26b84d5081e2d8c659808903da1dbc252419789ce1e446e383d3110e15dc1d18847118e21343e0884310e648840288dcf172a147c21294731b96139423d847f0a9e194c2078409011237744488101032e129431787150c090146028848b1b8d014661883d109ce0e2c2bb888707462124465884d0f82210c408852d0a560e5c93a8dbf040a11c45ca851f091a374c6ef82c30c9a0142618c4e70916371c2bb888707a6122c6e3852d0a560e5c93a8dbf172a14a42468ddf0586193495b92d3028e521a5cac52d0a56036c06c8dcf1e5236fa4e6c025002e028a443c03b1af51b06018949489cf139c36047cf81ea127a028c88f25a64adc33e829b032a065c028851319a11b06296852f1d6d16d62ee85e1284e372a273c4e70b62193c296852f0b6a4b1c76687cf04ba06ac9598df48b6b16c4273864f0086377412e8dbd0f9e06ac3fa454d8a5a14bc66a44e78a9a1b04a3a88872876139c1168dc08a9b036c06c85b51d7a19a42a644e79b920e4c3609475006615e410787e9117a1fb446587ef0f7e14a4296943b281a37040a389cd07a2138435e86df1896139c33d49cd809614a429683a30b7e371c35e83df09c1221e15b82cb058a0afc6258dc10a9a197c3e7822d1bba372412e8dbd01220d1c12c82b30abe007c93e47cf8a5a14bc6e147898af20b14a1d800d19c91b066b5948a8b6b14b429580d701b6122475e454b83564e1a273c52d0a56192c3268ebd24ea15321fbc0371e3901e640882050fca0a742ee8e76809716c42c785970b2a012ca3a948500f2193c1fb8dc10d82126c62543f7a90a387a03cc5970b2a012ca3a83f71b923b0c16282331b81012e1fb82b70b2a165c2c785b1139a01e4625804b0c9e3b0c0b4804305821534073812503564fac736404b8b2a165c03c8c4b0b6a347c1ec803507ee164c2a085490a3e0b0c1d18843109a21cc3e087ab0a9a50fc75e84e701b611f4080847f02ea012a273c5970b2a01e462583f705861534a1f8ebd0b6a347c1ec80350a820e8c42188730a9203e423f814d0b2a165c2da8d1f00f2312c1fb80f90a96052428f85930a920f6401a85410746210c43982c30a9a50fc75e847d0956221c3ee84e717291536296852f0f11152e1ec80350a820e8c421854b0a9a01243c380b11cd501e62ca85970b6a347c1ec80350b2615042a4854b0a9a14b428f852f093634d424683a3172a3af442180db10e611f423f84e509ce36b4a378079029a052425588870fba01243c380831aa501e62cb8595091a3af45ca8549093634d406d85b51a3e0f6401a85410746210c439847f09ce11f442687ab0f82164c28f8101009701e403b81e3009601243e784aa939b16542cb85b11b821b046258cdf0b2a165c6e083f7058a3b0a360c3f7058e3b0a2dac5b1139a16542cb85b5092e312a2dac3f705963b0a1fbc5950b2e163c2d883f70b6a347c73f8dc9046651d436089cd8932193a360c5950b2e30c462585b51a3e164c2c885410a92147c0188ec3041e1f9c3f787ed10e6190c46586c109163af2360c0db08fa041423f867b0cfa04bc36086ef139939fe296852f07be0f1a618c5b5092e347a2dacc31007215041fb85950b2e16d462586df1cfe0e8c42687f1291d39fe2ca859707ee0f6473f94748b6b30c401c85b51d85500601c83a31086204406c829b24f24ada2dac5410b6930c62ca85970a8216c43278ec3093600ec62585b5986215042a485b52801520e34683748f771e943dd5471806e041270fc2331b91370e73692c71b8533ee4238cf7918e18123c4ce1f258e) (ReplayFast.packedGroup 6 0x4f3659a93cc85ef049c17b512da00244b415f9078aaf307cc29c51719f020f548b853afa75e0c841918a92a75f099c1938a7e95634ebc191831d15614ebe9d78266aaef045c95454e78d4a0c74a62544d80aa539a564cac9064e5132564ca9306362b22a53c771294d01a61e28068a947078407e94a2aaeb06dc6105435802650d2ab9c2a50cd54ca63a88749265155c61e99468960f0c74583556f863a25624f5c31b13d553a63af875d01d253a2ab6c775070155ae2d283ceaad33f541619074aacf197c158556585823ff2a62c7712989558e18e8b40a98f1dc4a635561993e0c9c5ac4c538d461a946294c55a7f231529e9cecd27a5557e6078c090a0a301aaaec5a5078d556e010801d002608949068068aab32d5c1938c9aaaaf0c9c6434c3f825e04b461f51f5a3ea099c1938956aa9f1dc4aa74efd825e3bf2aaac32706462c92aa9c323188555463b88775193d553e3b58ce0aa6315f4a464c2183ca54c46108198aa9b17a420f554b8b723edc8ebd1d707aa4712aa4c08f011a0772aa3c045014548c63af875d2a725454918554580c20f2a222c6a3075e111425555438bd6095aaa0c09903b954fe0fa8117066a4ab40d6807d00f605fc0c0802d04160b92a9ec2a11626072c18646698cd2127aa7bc69729ed54ee3b2850f0a694f76287850518254bde28992f727b954e62f58254800f001c4725537910a20f2a9ac5ff0c02306aa5fc12d0d4a52faa99c021079554c60f283809afb04b43528d7caa5f0c84133552baa560c42a96c327279219d469b4f1b840a3c6aa95c1cb06c554a623893daaa4f010c092552583060d94150835eaa471a5c6e45521840e082c185551f8bd635c295dd2bb0d9554762ce85da9be3188c6f8551b854e0d7a242c485258d523e9fa8dc89dfb07ac77e51d18656087c8e850a98b7242a277ec0fd1df94746152830a8cd3082c1cb86690add42a618e948e8d9f42a41ea90a08d971b3c39a86caa3733e848e883d92371545e3b49516aa33032c0ee55178a1e14caa8ac09504ad534e09794d2aa270c9c940550791da2334a83549b864e526aa83c6752a0d544606d885eaa1f122c25d47d5919a1f52a86c6931b9135f66be86c8aa171dbc29c5509804a007c065550585424892a64c143062141be73f8ea107ae399273fce7f20de54148624e659cca5322a83c7190e761b22a82c2c3059641ca62dc3270636316a921d24302a9540e2898ea4aa030cac17654ff825e53f23d2c12d25f11e2e3d2878aa9fb0ebca7dc6a3095523ae46688eaa9f31dcc29c506f9cfe3f4a750cea120dd1f160f087c502a511160dd8444a9ef0dac39554f587b20f5c84d54f3807648ea950c04f254251a2a78c0e5028953be6b89128a9db1a9418f86cca9d71a642c654e981da0772a73c59b077d539621483a4a8eb10dca3a47ff82aa1ffc36454e382860c3aa70c3d5223947667dd91c907aa4762a6fc3690e5939c62cd8e70a98303b4a6054dda05a0f5c82054b98dca52e23edc1750fb61f52688c64d1a2139967328f39057e3dcaa6dc34705d1536694b93810739535e3b894d29bc30b6c6f054d5a30a3dfc1ec916ea9a707ac9a850ad85863f0a837d0ad1f9a0b0c83754b3811e52ca10ec76f043953462ff860118f9533e0c78362a13b427485990a3084e42fa400c6a5100221b2a66c5971be6532e00485bca99339947a853f98ee207ac9fc54c783d653161c08b350d993ef6a508c2e8f1f3ea47de83d31f3d05f60be878ea987019425a83cca9830d2415954bf8f8e208447692f902a60b0c36454bd8eca19d436454bb8d4a04b492454b98dbe1632a5bc76f296b07b429c40bd802602f2a57d07b295e3d02a59c1a3014552c621488e6a92f010ca4b54a9a18652a47a74361802a0d8242dcf5107aa42b21edc3af07b612ac43f885aa7f349e49fc8380a95f0f5483e54ad80623d12a55c34d04b152a61eb90aaa93707aca4d54a783e60872a52c3af0955528e0a981b7033152860f9949aa93f039c158549d81ca04928dec3d707b246f2a4dc777260f4c1c8f852a1a54201d2a4cc4d10769525e0d58125004a028a0cec1e1033952569e58488843b087429c5493843e0c3aa48c21f1d59523e35286cca13b523c84f842b2139523e214842d215d523601a807524e749cc473548ba57614e2a44c18306bd521e47688d28c6323543184d1b9a36041a1b0c01d00fd02ae1b093c5031602aaa42c04d1be64edc03a54758892499aa39c05d079550ee32680d905393a1e74383a0a81b0f4c846429b81b20a6a486c38912193c6e1c78f1a84d70814135525583da4952470c57511c13b0e0f78ec28cef15ec33b53cf8a0a4f3a428c03710a133961628ce4a7bb079c9ee486d83d221b299cc1ef267104e61618138920b0dec4824ddf83e2377a0cdc5070335224601b88909a4b15dc6924ea787f63a9a759c3771d6548ce05f9232a7d707bc98b53698b0a4da2766c13f1d993ab609b8eaca413079498f48f7871223da6ebc52b241101460288dd6a6d300ec1d04ed38aee3b4a97dc04508724bea99dc59d0b3e1d8297cc6a505e94b4e24092c7830a13f2957c2c505923d4293ec7570ea219ac95f52758ac6156c2ed518b80ca0f227fcc5a507953c7603081dc9d9b08941874ec386fa49ac94e4ebd81b2217a75bc59704313a8675082c1057e))))) (q (q (q (ReplayFast.packedGroup 6 0x3b041e9823d00a53c561e8852d0a5e0f641ea80532bea3b02714c0791c03162c398407980f2065eb0a8e0080f33c54b0b82cb1de239eca378edd071a584c2c1809126ba5864714945d102201e414e858f2b2a0cf40cb8dd2a8bb0b2c01b858328b9586604882cb006e51bc76e838d2c26160c0ff834704b2094c2ee855f04f2374caca87e528b95656296852f0096166c0298ec107c20f1a9aece9f2c2e3c54165803728de3b742c18f0f08524d741d24cff8b0633fcaca56179cf62e546b2561584ba3c3a778c0db01b23bc2b09c64d0c963bc6714943f1de1575e3b585ff2bae4cc2a83c76b06464a0441c9507106d55ee325847e91d30c6414886a50de255ec47494bcaaf7207c414957a8c671c6439e8632ac230614b07c1f703591a0e34786830add582e1bd86250ec157d62d083c6831b0634b054b3d807a57d2481c9030e3113fe193831d1679106637f856f083213fab06c18f0e0e0d7a481c903107e0e0ab05c1890059105e20b84f890030c7c4005357a6ae0e029a4c18f26911bfe37f87030add582629385230a4212f4661560790c6226428b5605abf23692a17c3ed285d580e29385230116179c20856018f9a372a9d4d5ed275257baaffc48b1a2557f6049923cabf700fc0b3807ea437486c208490d876e487448655f98596514a338c6710fc9392672488deabef192c291852508f139b629185250c9657bc7368478abdf148c29095eeabeb024c01655f3811e480c2a855f1812200b2af7c7170a2957b629385230bc210221dbc5270a4a0edaaf5c039073e4a9695294f98a46149406d847aa7534884449440f8bc2103a70bc597009a210c70b9219275130e6a7c8c390955442e05f910aabd30de435787609c47027471155e780ce57a2a7ac36b0e5d47ce00c8027014d41b68f9822a9fef41b416582c11fed53861ec94e0a22b445488d83d71ec51b3eaf394f50d9d57a62d683caabcf3d347a283d31e8d4e961a793a4a0db3f2c161906cabcb198c1574665a07a409c21390348cc3199433087608cb70b2c42f46598cb619643b053cd83de1dc49e68384abc71bf41b155e18222047c96252e5817e4b92aefc5b92ade1cfc36655dd8d5a1aac2b755db870a06ec41c87c725dd57660f7831b26c621b2aebc73d0e314f960f793e4a9f71a8c36653e5a7ca034a9d3c12f29f54bbe0f493a68b9f4bbcab645c78b8e173aaeac77326ed173e2e780acaba71de439350ad8e7e18e282bd0ad20ad57461c9805d00fa49b2ae7c3c72aba57362d48760a2f34cec2ed5171a2e245e2ae5c2070511572694c8288ab8f07bcad055c580c20f22ae1c1ef07054bf62dc860f25fa4fcaae0c1ef2b7f1dd46fa8382aadf1db4ab755bd848a56ba885c6131856442c13b44458c1a1db42dc863911a623644408444ab774f9406855b9826e05c2a05c037281556de11e823b02e14efe10385650aba4efa222c87108894c8e0f79323019956d62dc86ccab672cd41bf55b18f9a0dbaa99c5652a6555f630695a0a90f4c8c06a53bd823206b2983c0b727ed4bf6a4386389b7f078c3ed4343907220d4410882906860bd257cc68d0e5d2b363b6957c95771a5c3974aab8ee207cc98345cd8df62aac2e686fb0dd21bf45668dbf15762be26dfc2450eea183c6df8275036606e49de4dbf901620244158835068a06bc9884abb8df61bf456682450dd24bf457295b115da2f4cad7880f101620243ec8805105620d4ad98dbf06820d1454f81af06d60df412f82b9157556ce2158264ab631bec22e930d15ed56be5e98c2b221721c440745cd8df21bf412a86fb15562b341229111051a4bf4885910c8b8b17142e680aca5fb118c22b8af715da4bf49da510b95ca10ac92f910aab5b0e2c02953318eea4cc41bf41098b0a1292081c109000a040a6a9c5831aa5566e2c2959aa3a31acc8e847a5863e1e929a7c613269d121637f8484a9c71ae4a7154758bd251d29d8c36927613bfe1eb8efe88ef0e3c23b430386f60c0aad5c69705d95626ac494f8889b11347fc55a981320d4c0768190ab4f01747fc55a582aa4bbc1be4847912e211aa0ac58500765052628c12d025e3142975c77325d618daacfd59f2ad9568e842825d22055686acf9310a3b70f641ea91da9d9f07ac767559fa5e655faa2fc08b28bd30362c2803b1819413e026804f209d56762bc91eeab3715f42bb90c2ab3315e42bf85852391565e326867cab2b192c33e46f596ae2d1c58c86f516a9564e18e8b3a850b0a14aa1426b811609aa91fc039247d564601b8f2eab1f15fc107558d8afa49da455cf8f2366425c8c980351da64d6c4554f5f9ebe09747a0558ba1fa097483d55898ee648e2a87c3f9048135f6a8784e098cb05d40b98c6497430c7c6be4b07960e2e82ac3c1eb064e55b2583c327160d561618e83271681560e1228bd2aafb53e42dc9238aadf16e431c4dbd9b7a55f41938b3e93d755bc4f54b39863a0c9c59c556f864e55ba974d2e90c69560609082ec970b0caca908b84aaff1dd431b4b0f83e607ac0f28b0e8907120c27054e98ea2061ca74836297432e8418d8b10aafb36f462b49eb93d6260a62ecb9106363172a45c76f291636b2abdd2f9068706dc1a1525582ea49525f6c05504350f6e03985b90d4604bc1ed4823816e02d45f6480d901a208aa86c03d01494ca6a869329257d) (ReplayFast.packedGroup 6 0x24dcb208463097a24fc49983b112750e6e232845d0ad600ac011855b005215a42b1801b07260e541cd895312c625bc25e964108c625cc4bb896507630ebc2008509239d0e6e22e8023070e0e4400d8393072a0e5c03f84bd11e2264451c89111422118cb20812100e628bc51d85091f563ec47d28f331f321014201847508e60ec41d9803907364932478c2b707220e54478898d2c82118c50a8a09080214248e09459215d23c61c88393072a01cc47883af11063e4c7d084631f4a109c51a48f1897a0e544c9964108c6293451884010a123eaa441c073016e07a409794fd25fe220a362d27b00460e4400d8393072a0e5c4c38a79134259040908a63093e19b426784bd145a295c3628a7508ba118c525895100fe28dc1d7807308023e82362c6a30eda16e436288f311e2221446a94ff1496591c93089b4ac4b02dc05a9676a4f7064c014801b0145256e1ca839712b526561c88397093d054e4ca92b502a536b61c9839713ba351451c453387260e5cb2841538a660e441cb81532c96254a0a9c53307220e5c0a9964b1339054e0a987c7114a52da0a9c53307220e4c1cb8dad1a8a0c9cb2581ed07220e5c4c9812f0f9e054a6d6c9eb03da0e441cb849f01ea04840a9812d131534de35287a52c4a1b224cac9870e3629e40f6853307220e5c24f80f5296e22943e3832702a51c6e1c98397025e04b4b2c45338cda14cc4c38a79296e229447683270ede0e4c1cb86c91b5a1a94b2c45338a6619b438d87690a620e4c1ca83970a2626544a9899d272613e40f681cb0e9e12ec4c986a32a260c9c69b471b872a0e5c0f992e324f6228c45686e90dde233441f84f92d0625da299c66d2c8214cc2828a5f293625da299c7690a6659043b488a3115a233441f871b03da5a0ea89967114bd1c6eb2089770dde1c6ab40c5d5048159fe3bb876b14dd1f6e0f287750fb5377e6ef893a93f31bc437789f8acfb0ebc9a7567b8eea18e2b3cc60d0c1e59de5219647136159d612b835aace71dac1bf56718dde1dac38d566f83a21d825f9c03b0b0a2fcab36c4d1138d2fce2138bf305b959ae357830aacd348645f656678022219c208566585620bbc10d566394de142452d56618ad6156c268869a97272e4c27c52f78ed24bdab2fc7b527d5537e150830b06121d3ca6f4e179c2e3b4aa58c57d296126a6307860d1352591c517565dac8e26ca939d27300ed50ae272942a97db166c5f6565b8e9e1ca2b2cc9ef1a8a295ab27d2c10a261414b27534783e2034229ac1f1268e14d2ae5c9952c9a2682adad5cb2b69595e0f892ea92b725dc9a4895aacab0e4c1cb812d025e594e4f28d45149d59464928d451275593e48d9641127d5936537850714c526564ca850d0a26296a4cac9990a0a2652b25c121093d59263d988a72ba93ece2728fb29c4f0e541cb8e26ac8f189c1c9839501921142b22c1cb038606b2b21d1af221a09748495641830a4e4ab1fc391072647147cc91bb87ae46ea9f0d3e126aa2f4a171c0c905c558f61508d64ac770a2c12b54dba9b60bb2b1cc1f5278d58de36c8784ac6b406c84b82cb236d58ce19194a0ac635854187562f895e127ab0ac5a90d7250b2949c51303ce4a4aa8cc4352c293fde279849e9d3f3fdc74f5341a8aa0c42921d5492a3119462ab86508d531aa4097924326815666acc959b214615cc850562d86f6030404d81dcac57095c12985ef06bd57c6104805d072600f4af856298356549ab13c03907415896326829cac4715dc2cb8e86a8b31614a2c539d816e4bd49ce95d4aa1707c4a8552d7a5ae040aa64c6b929913c261ec8f091da53a7e74f90a49c5f38bca0956218b5a08b4912822aac3f364442b8df2ac3b111caf3561b813a17c412b5619812e112c20e56178ac215642ed56159a76111c1d58013002a516c1e55613888e0f2aae5c2c105963fd2adad01d057e44faacac1e52ada20f43da81ef1831521e0f79486aa834c3c06755318d4656d2a8dc68d0e4d1ac629686b0a9e3198c15a541b82861ae410f8310890f192c06d941a8313062424384faa15b1804abf41b398b62e32067c0cf03660352366c76d107220ec47688d5215a1b323eec12d0fb9537e0e5835ea5cf1dac0ba850d1869373e37e877d29bd222e0f780b725ce373a277c535111613ba9ddd31502e64eeaa2ec3e508a14e069c088f6a72b1c04a8d53638aee0f64735523984a60254aa049678c1e1dcc91c95d492cb259c4b2802c9e2b3c54a978b689e2b0c8c1938b269e1f07ac9b14ef19376099c4de94ff137d3b762e485d10add3b06a7881dc9d3f3fdc8a382bf205139ee2be85770b0247ba728c6010c06338a714c5550799374e2af85570bb5369e10495ca9acb1abc18642a385460c223cec79d043134662cb85bc85ab486410a419786ee0de416a82ac811307ac0f78a8e810b0e7496888e080f3369c0cb8edd1ca2346478a8e291d3e161401d838900f207fc28f8f0f296210a473d8843109a1eac6e9941500ee54c415b814703d2525c6b28ef102921e1c04480852759374e02695ad0462374a0cbd46f032d39462978e511d8214b49ca4e51832e01e4a2e95ad00aa014c0258f151c523a7c2c2959526d250544218845243222f410d85bf063208e47285595884a024491e545d87fa14a4297935d8c8a11b278ace291d3e0f4478a8d191a72)) (q (ReplayFast.packedGroup 6 0x23da201c1530252389c2b580230ab615a41c8856300360e5426984bd149a133c50989730806117449d807f08c628e40398a3108023eac7ca842d1f5d100e2b4856302a6134c2ad856b097a25cc2678a1314a616e42018023003601fa201c12909a6133c25e8a1324ea389c1ca893b080601cc7d643b182a604a41d88a4e87030da41c043b1898625f41c983971a8a279418f812d1c4e296c4a281e907621f0c43684bf14390ec64a296250a46207c3cc86c525f205ec14793b113f9054e0a984d70252054c26986a1143a2514b1283b1138e1a8c1c883930ee207bc19193cd27ca531433683d707b2138c8b246a18ede4c240948153076258cc4904653aa1622b441f93b487630e441cb8697023a127a0a9c1290d42054c1d8897d1c4e25dc3298952876312840a986a1025200a400d84cf07620292362c999128a05d4b12879882a7054c3e388390d3f0c9c3b88b2282a704a40a98697025e0e441cb83270f9e25d2167c5751c56235a0a9c2cf0d42006c015812502a6271c8fa869e82a70e441cb849f099e19b44dd8921110626f4b23845d1346054c4e546a1859e04a41ed895723ea04bc09483db09421a7c4e384cf13761a8497789208d4326ec3e187c90f9621fc46a88f31de211744e5876d2bbd1a7e0978391072e1dbc0f6948b27d219b43e743db87220e5c34b964a859f0adc8fa82cf07b617eea50897c87b70b3c2508129099e0ec400d8029014d0ec64b18e270046006c231807f24ea0ec422a896e859f04bc35182ce873727c4039892887031dec9b542cf83d61dc41928391072e0e04790883901ea23b41cd86c882a71db497e412982a604a44e98a79059e261c38d856b0ab61a6c1c883970ee207ac3e78f2085a33f0c7f182c11fe10b3e094815314f2274c19184d3294229ba14fc9d90b7227a20dbc45d139504a62b5855b02a61a6c1ed91f50252099c4ab81eb2a2620e441e87c711520a7c4e38391072e127c25e80f5036e26fa14fd2e30a0a540c4e09641131104a60a983db23ea156c2b5869b0252260c9e48839107a1f1c45482cf133a0a7cb208a6b14be141497142cf80560e4400d839703261b1214fc391072e127c25e80f514aa06de097897482531dac09481b72b6652f20dbc56b0ab615a42b18393072e1a8c35289731a8a2562094c6750ed60e1c1c88397279207aca968839106a541c39d869f0d421a943e3881d105217ecac6849f01ea25d416882cf036e04a40ff825d0aa60d1440a829e8d8b049424f447583da54ea1edc1530ad6156c34d84d300560e541cb83db26925904159837108ea47dc271c391072e05a424f4475938e4ad44c443db8ad6156c0a9869b07220e5c1ed95cb0232127a1edd2c114d6271c52d8475064619d4b3888eb2979054e0a984d30d8a138c1ed47ff942a59044c644e38ed24a1c41e88a92af10f6e36281f302a6135c51684c314ae29e436283db14ea16e44a88967273a292cb2389b487b70f6c4d081530986295c53c86c509c619b4a45815303ea1b1453c876f023a0c744a889ef26ee48b4453806b0f66210414589b489c7054c08e899487b71b1453c876f02a6135c2618a57066a04741c8839707b625449bb88a511da0e6c9f943db8ede28b41ed85b100d60f64958963f272659321edd48712a10e6e336849e82a7054c93d839b13320f6cb208a5a87b7054c1cd8a6f14d61d944be84e3064e0f6c519966303d61f561c088370c061f52362c9452c4a4dbc53743db82a60e6c535927b13320f6c533812114de1d941c88397093e19b4535847512fa59541c9839708c2251450e84e103d201cc6a287ff063e27921edc62b07b511d61c983970d461a94b2943db82a60e6c93d899902420f6c533967914de29ac3b2897d07220e5cb20849f097e296c3368a4f09d21bbc35188b511da0c9c36443db94ce59e45378a6b0eca0e441c98397143a16e4b20849f09c2296c3368d450a461bbc70286a513c90ece21391e28737133c93d86c50736008c1c8801b072a49d403f84bd12b60ecc4a9898d1236266c4c988830b7201cc4c88fb71f363eb422a8427131d0ece4ad8023003601fc25e927b0d8a0e6c93a891107220e4c1cb9641024211d427483db093e0ecc33688b7135207a44a4892f126e24fc22a954b0a1224ca4d4c3910726258c4c0896f12ee16e4aa584551c0a14244d4495b897a1b1493d839b12220e441cb8983133a253409081e9116e127a488c7670eca29ca478c94d149202d4b2e48b7ac820f6c23a88b68767008c00d807f24ea15ac2ad85690ac60e5435189731276294c5098403076522de336802900360e0c41b80a7119a1c6422a85ff148d20061b2939089d314942918a4c88eb1ba437886ef13f254944ad8a15127e297452f89e108e716e440043db8046006c03f92750a4e0ec44b18a27144a284c4978a15025e1d94351860d016e07a437788b72492221443893db09d2110a1d8c39107260e5c1d88403075e0f6c202847500e62524239894c88eb0e441c9839713062604239c5b92a9613948e9440587260e5c7d284e51f450f6e49f8a5d12ee0f6c52f44038ad6156c2b483910ac60e4c1cb897314aa24ec5298a4d00e616e47d9954a876315ac2ad85690ac60e541d883af12e6295449d8a53076701cc2dc8fac87630e441c9839523710e6e1c9839508ba11941cd891b125e) (q (ReplayFast.packedGroup 6 0x34c05b9311148d05460f5964707260e5c4f889d9125e28446a28527016e284c31c812f0fbd00ae0a88393072e13a41778029036e15a412d80230036051c03f831302520e1c1c8839504ee1b74118966b00563d5c7cb8f931f2a3d8c7a28f9f040201542cd821b0c96179c2c18d82805715ac0db802b05660adc1c9855b1f523d447ae86ed17d9156e2b581b700560acc15b81290d7a0e4c1cb85810ab619ec2a4864b1eb23e8c7a4805504361bb63eb8d668ab7237447292190fe2350479d8bed1e8d09de09484e90d5e06dc189856b005609dc6b282b30d221bb40944277825213a4357831303a609dc373877f0f0109de2ad8151025213a434881b7062604a42b5802b056659ac10881eb0642248405a88410f5a1ecc404883b276609da2adc4e90626156c19089a28f0304a43c091fd08d9156e09486af0dd6156c2ea828c8ab704a43738691025105460a8891d00e6269a0a8c55b0046006c0a3807f02a201cc01481b70ad2096c494824504620e441c994e122291e661ec911c82a3156c108814b02a20e4c1cb84e91a8a06dc4f8892f142602d42928639037e203c3b7c24504e118e60bd81730ffd156e09480230036051c03f83130ab601cc4d3863904811bb637386eb8efe0a3231cc5b10baa28944b384d11439156e0db8129062613a4b35814f005215a412d8929125e24742b5802b05660e4c122855b1fd60b64884455b87220f547f482d9220d13a60db831b13aa0a7c49289a50dd621040f6c1eb02521eb43d988a726f2279426389df0a4a04bc3cc817b02e62784b20898a836f0c6c37681b7124a07b44d2871b13ca1ddc142829f26ee4844420428589aa04a20f6d64713ba07b414589e883db24940f581290eea07b44f29377114e1ecc06984d5053d07b64928129098e277c0f6888b075e136c4ec41ed8252136c14f41b7864206dc490812906261bb42688129054259ac10f963d03961abca9e8397072a4d240f68a5b050a572c96041ed82521abca9e82a12cd6087cb1e81cb024e0e5c1ca93490726351427481eb03da29bc142878b13310a1601485690f8507b609486af2a7a59fc0f641b782521bb419081eb028e0c4c0db82850ede10f40948393072e3514011801b137e0a2c4e5855b0eea1f2446c86390b621f3c035807f01a6136c3d989c7114e4dda3e7c21f04811f2609488a910e2575497a89c709b626ea142c1b70dda0c84189828502520a84b3582110d5e54f438d967f0f924ddc450880925ca2e744da47c982521abca9e967f054259ac10889b125ca202441a95c28e37134409442858252268c14287772cd90a160948397072a4d241c98d4509d226fc09789c10d5e1c6c0ba89890f922f4c40788a905091f26094824325361f2445382848f93274c43787c9173a271a3e4c1290f02598437384db0baa26ec97a89ca8e3707ac094879911420a169bb966c836f1bb419083130e360a144d189bd036e570c3e4883c836f1ddc3ba81b7138d1f2e41e95c28f9322a43da95791082271c039845913750a16094802907260e54b1e82a10396074cb3587c9050a11423e4c129054258f40e581270d5e54f41cb839526920e4c6a284e903d600a42b48a3b14961e2c4c887c386ca59d23c5c1751a591c6e09496470f151bb6190831b062604a437696470e3602dc4ee878b8ede26f238dc31b124a0c6c19086ed062604a438d876f8542087cb35471b86422482376c31302521bac357871b0dda54f4490471b815e04a4014856907260e5405a80b7134626acb1e82a10e351bb64a886eb015e0c4c09480290ad20e4c1ca964f123a2484b1e82a10dda1c6e0e584510ea24c92376c129017e134452142858ea20a141b146eb934a02d449246c98d5e0c3a362c03524e51a8637686eb115d194e352831d0d91158e1c9839713ee35144ea450b82ea142c61a455b939618344de44e39c3e46848c98427235d11ce3c5807688071db423943db83d655b21d8c4b70d75054e7cc8fa507a63eda094c1530762260c4a681e902522924b2389b307b629ac22e84cf14e6289c9888073107a1ed442043db82a604a447883da8253054c4a680b702520f6c535412982a625341d889830252389c52f802300360e4c1ca84bd099e2954513807f00e60ebc2028fa087b7054c1d889830252389c52f8393072e1ddca5089eb23ea35141ed8a5524aa26721d8c15309a64c3453541edaaf222b441f928482a707b426184030762054c329893a853f2764039892483db100c1d8949b0252389c20183b107260e5c0f68d45053e008c00d84e3114e1ecc48b81f112ee00ac014856308ae2594281855a8ac7245c60c896e89c752dca858916853f138c1c9839703da351420183b113d60e4c1cb8d450ede0e44abc88a511da158c336849f01ea0a7c4ac89812152258a14fc1f307260e5c6a2876f27d2049c09684bb053e1a74a5345638d921b2c352829e8ab727ac75244e3897e07b620183b102a604a42b5855b0ad2158c4b984e309c207b47138a4d296e229c3d986a11462140c529846b2c8e377c4d646a188a624ec60c8a3889c7100c1d8815309c615a42b1855b0ad625cc0f68023003652dc45387b300fe01ac22d893b245228e2271c4030762054c09484e11c4e29341e8839107260e5422d846107f228e451885030802473c8e08fab23c2013c2ca83bd2482) (ReplayFast.packedGroup 6 0x250c493818f127a141c96045398aba25dc31c8021123224d44a181e702e609145e9880f101622a441589cf0e6614e22aec9770c7200842ae8a3f132e09140f18bd326aa4c5a4bbc63912ee25f6986894292ef00640108973261a29b451f836913f60914ad78bd307fe202c9af882b278229624b9c02112df1dac99c4639a3e60084134863892d74bb4493496780ca3c724b2c50d1b7d258e3b3867506461c6493892368723060c1c8495f816e07bc5ff840101a21cdc9a687ac92b710842f6872c85e718341794959809e49324abd0f520d6097489e4955a1320b0c835447788ee39624a9c0c700591b660c286d88fab1dac3ea495181b611fa4a6c32b066252722e1c7570e921b9a2e0c5c30a8217024a4c5a52b9925161df885790ae39c249fc2310511006e00d8edc8d07006c341493b80362cf220cc01b08311bfe00d86fe831b006c0c649398036578249bc01b1581171600d85c48b8f006c2e3493380365772497c01b170924b600d93289253006caad492580364f4a491c01b2a7d248600d8df0923b006ca47491b803649f248bc01b27e9045600d8114922b006c92d491380364a52488c01b2469242600d937c91e7006c95f48f1803649fa475c01b24d902b600d80ac91cb006c90648d98036482a45bc01b241d00b600d802c8adf006c2b748af8c263b0a456c1eb2b4922960e7966e9117079c97b488383de0e1238ec76b0e3921be307967a90db019cb1048418eda54c240fc6fb0e4d1ede3b887b68f2b09f43ca47ff8af22242044c1f301110a8e09d82a28fbf02449d247d787ba54620cbc0e7032d1f3e00d826900424b123e5c32718a91f2618c94be8f6f0c9c77e47958bd648c238ac327298d175619394d68adb5074484435d86364fe2104c57d0c0900661048021003209140fe8645221e47cc231846108ae10eca99910722120f4c4968a1927c2283200cc02104d20a3400c820904160d748f9846313f6249c2aec0210eee4ce2179c6012b410a4630087b684271df493241fd8042009e134828c803347cc1048021003209140fe802704d2444438a828d08c2115c322843b2a66443c883910907a64ce4496401980420064013876b2672249a0fec019004e07f48d785ff0c0627fc4f98463258227ea0fec02104120914886417981b20afc42f4027929e008410580b50032280c122802713da1c6c53b87712b8620d4404882904ea1cf41a28173133e05e419585d482f3008410480191406091401389ed0e36416c10590f50ada157434d89d10582444a013c0210412006450182451bd2416c10590f5040e43240f780b5122607f4178821305e60a4414a837d21f6274441e823904760cd40df8f61221e26140bc806f0f2a514a00cc20b004e082400c835b0306028a38dc20b040e0cccb3546d983ea4ef2142d0c9209609748714021850a0a2c010930d14ca0a1436c8a3f260e250a2b2cfd5057641d22b1c69729e90546af1836c82531dacae14021850a1c6c231845f09a6008400c807f0f921b64103815104820c4c2b28129148a25fc05b80730ac6134453841298db204a44b586a98eea01cc2a3412983de1dd40944565850a1c6c231845f00420064269807f040e1f240a8824106261b645068a21016e07bc1d7d3332ad9054636c820b0aba081c2b285b10bb608ecb3584c702a22834510895f13ae0c6c92341518db20544522897f13ce29440f7807306360ebc35441518db257044b5815113b51f2636c820b040e24d44a3892d122a18340f587c904824efc2d8966b04ee0c6c49147c98c1a0c4c13b956d0b7220e44a588810666131c491934512711f0e0f7956c8f03006401380a28e6b1d44396472183a60a2238fc1ef2af91c6e14284cf051611a436cc0c90c4e369a142d1f3051a0a1436c930a8ddb115c14646d983d607cc4aa84d3135d18e6231828c8bf746c484982c12271175609082e48b9f1434b38456b823a0ba2142c463135d063e0c782848ad3188414445638ee24f922adc7210e661c7a2a3c1eb2a820e12299c4af1d7114062f78d7089d31b4436c8760880b024c99b439b8a8e33ea1cbcde3242a016402b890a872b32745d4850d19210e4e75c9615264d0e461b481ac870f165c2bc85be853f1ab42d7428584160824383836284ef1dd479f425b84b63e0c1eb919084b70f541e98f8c825337d4ab640d583d6173c4ba401b850a0354094871b003507b62c083a2836f0da49b5401bacaa287400d89452c4a01cc0f4932f25dd05463ba95d882970f5c8b241298252136400d871b0bf5035600d94a081a73de41e98f7c80570f541ec917480533d7c7bf401b8e364c3400d897d09b204a2011c77f0baa1b9a00dc285036e0c4c09480290ad20e541cb802b0636006c0a5829f043e0a2c364966b0396074c147825905121d44280839b03d6008c4a48775127e4c0c92c402383d6591c0398a11144a18e429380b70eea06fc3e5401b83d6591c1c9839702a2006c29980d30ac636b46a2802281a7591c51c828b2b7e294a00dc1512c8e006c49489f505160ebc4458a00803705440f59647003627744928023816e07b4069401bac8e008c00d814700fe04a410f828b0d92072c06a8393072a24dc1d78fa12726101449f40d5825e07acb23825b10fe03543d9883b07064c4439a94a5148d03560f580d484b707acb2387ad106a)))) (q (q (ReplayFast.packedGroup 6 0x5ea028c17b0dbe01420e8c57729b1014611d875d00a211040bd864f00a605d41d387530e961cb4acc86511b1239a43a9874b0e5a07240e881ad009605d41e884250a5214b4295839d28b221142da88bd1e5239d474285bd0bfe135c586942701fa39bc2728bbe8ebb126c0bd4441927a36220edc03925ad014611d8175074e05ec0eb875905c2118426b833b05de0c44028828d0eba076ca1c828880a314ac2968f2900a6012c0288175084a1d740ed8193051a09a4144821728de0d1c3fc805b06de1efc44d864f0e162064220851a92e7363c4288e1a873f00e40839291073d25ae2e5856e927b05d41d3817b056e0b847348175084a129a3e9c52b0a5a1f4c794893d1abd250e207800f2af51e4e2c182c12b2d0a76325864d128636820bdc23b02ea014c498829d02f603d401b843b02ea109424f943f0fa6251c1078eb11d56386c3f687170c9a1e4a0bdc7530e96193c0bd8e8b0e4e35320bdc05312620a74327804302ea1d4c3a587271a9a3a140bd843b1cd105ee38b8175084a53cc4a38849056e0b0444c8e1502d2123c7708e7504ba064c6f5851b28de05ea4a3d4f326b6359a14ec053129e0a743278947035636224a3c053129e0a7432787530e96251c6c4429d9b1e36e44988175084a03d424f8819287e210c42688491b021f4c40887c111960364326888f053a19f40c98d89067a508a4a7c43b02e9251e3938ec6928750fc6c04833954a2a7c2828aa0903315dc01c923a8f5f33f47698e1a8f23417c01c8d4e8a3f0fe427044f187b24fba253cd670b0a4d6ca7944419d36139474a443f80a6385cad6441b816e18349a5417b89ca39ba0bac41b0ea61d2c294894302ea3054a0489430a52106c0ba8c150f5e1e44a1f84710a5632c42978ca70a5a32bc28f8973197604841b286ef18d21dac0bd844116ca136465c86a3094e20641968c472ce604c441c883d106a220441993fb095a10fc27844a783ae14a43ac8313063a129a220c5290a5632c4377852f194e14b465781d70a3e1d6409781eb08824a04189831b094f0c346234441907220f44408833037e129c22084f08f5f07240e887af285225ca3d7c7530e9650ca3c8c791128614a420d8175283230523c8c9430a52106c0ba8c150a5632c40eb81c903a21d642978973024206b4937879105b61a441708cb9061a311c18e925d1c991e463c8849e82eb14ac29681751e5214a420d894319621ebc297926f19b225ac12e894f09ca39bc4a38df6929f14ac2968f291cea37f44a3c34701220a2c12941758a5614bc0ba926f129d05d60ba8d5b0cb905d60ba85290a56106c4a18cb10a5e49bc4b5894709ca39d471281ab057e357a4a3ce6f1c4206ac15f8d5882eb14a44a1841b12e61a3465c87530e961cb415b81d1128e05d4a37836306d9251e6bb865c82eb14a4295841b128632c44b585290a56106c4a18cb119b22ed40ba87530e9625cc39682b706461dc461082bf128e1394710496b9b3613946d0494f8a5214ac20d89431962253c3e9848f12d6139477582c11c4125ae78182c11c49253e6cd84e51b4250fc24787d2928714ac20d894f12d626044be897f128525f64a7897c930350dc585497da83225ca4a7c96b0f5e106c3ac852b29420c4c4c0897d0642253c19389830d22008a4c0d4a112d6106c4c08f150ea61d2ca8d498595d6141457249818ea61d2ca7b44e7809a139a4b5c96b130252824c1d3d5197d20660eb81c91031260618981d70392046440cc81902e125ae4b5841b0ea61d2c4b984d9176e52841919409128525ae20d852b12d6141c4c084d91965260629587530e9658cca048c1292ff0c84a50497d9a3e2d8a4bbd30d176925ce20d85290a5625cc65d8cb10a1a2ed24b9c96b177214145d9496b8a0e144c65a494f883614a4295894b8336306a4a3c36d12860afc712834704ba37f24a1c41b0a5214ac5cc493d9e060b2c6d047d38fa635d469882c11a7d1f4e69a8e33057e36e23d7c5290a5e11aa20dc52b0a5e1ebc20d893d1dce1e443e9493d8856109c3c88eaa926b004c71f49318aea15e46dc491fa87e386a47ccbe30a1e2f9a3d7c75d0ea6498c2f987af0fa63b9c2138eaa8fa710b42158e948f5f011440d47818d1a4ae22fcd5690596559229cc1a90fe9121e073962884eb0b240a7848683fb1604216871728fe0e920cdd3dd182a1424614418f831e17e448f801903fa066c4a7418f8bf214e40c782750eea1ddc4e4845d138509d699c8020831f00640c7819b86d61e020c7c1ef03fa14e40108269003209d4501818f06ca0a34530899f02ea148c01080b50f5e23e403587d3107a1f640df81990336052453684d313091f4e10395c306fa1dc4189968114ed1ebe530899f0f5e1f4c0cd845d14d909d601080b5048a24c43d687b3101220ec13a87372b8524c698b8020924f09d439e89ce83fb07f44b980211262249c4a3860f251624f40c7896a924f24c429c845d1286246628792c083fb07f422b85388ec70b2c7f9471b917a362c2aec2ef0ab917e60fe85390bf2117438d89432c66252a38dc53903fa17e49868021016a117453486398ee22ffa2fcc1fd0a72008438d845d12fa4c344f181ef062a0df498793168abb16fc2fc80768a73157429c8639261a008405a89fb17fe1d8c3b5877114da29a437e951a8abb14e44bb86391232) (ReplayFast.packedGroup 6 0x36846dc864b0109012e0288247020a051c29481c909ce14b427083d1091e12644b980531262012c0ba8425128e3ac474d86c30c96075a028c247039212644b98053126201440ba84251b0a251c71e4247839204140a38051056e091c6c28e63058238442438e36848f04140a385290392139c29684e107a212644b980531262012c0ba8425064a16fc46087bf073a363c1638eb083af16fc4b98053126205d421288c1117e1efc465839d11c23ac20e4c105028e075c4c0943f08e225cc3ac80510e961b9c0e4805302ea10943e982e91262099c3618db90916251c75841d7820a25cc32781c9029e051c029804b0a5214b4297849703ae0c5c18f82471ad60a746c78579006e224428887e907a222f427085bb0c56526214ec97300a605d421285771032251c4228e1d1b29091e4b9805302ea10946848cf30aee251a0ebc497039225cc02995ad020a193c0a78175084a075c40c8843109a48643f88bed0ffe36546b58cf283af363c6848579112235ac3f396691d2107260ba842512e6193c0298051129e38f440c884d0fe200e4082814703922604731943f088238420e4c175084a25cc327805300a2253c71e857703ae1d64ad68211061e36144a382b70ea60afc708865f055e0d1c72e825d1bc90416082849700a213c414e897300a60414ad6849510a2384407a85790a5614b47948e4d01b6503c3a9875903ae0844187865f056e0abc1a38de5071e00dc0e48d0303fe05d42128e3d29e635ac421884d1c86486402a8e71048e004224ac4f100a21d640eb8973020a56b4108830f00a60a742bc81ff009605d4212864f093a12549008e3d1c9a38441c494f317e6195c42188871c8d13c64b9810519be01443ac81d712e60414ad68211061e014c14e857911220b14a0787ef01ae190c32e8c750b6a197c3ae410592e6014c14e857902ea10944a7810509e203d41628851093e251c48f44f1820a0a740e489730c9e13c415b82c7057234ac71988c31d1513c64b98053053a04144a7875900a21d2c373857902ea1094294852b128e3ac43618267023a04845888b830a0e2e22082c94f12e6014c14e8579039201440ba84251c7a340c731803b29e621343f881050c9e13c4a288e1089e301440b38e37087f0b64243410582ea10944b98053053a15e4028894f1c7a53cc42687c1007603d4082849f287e384214ec29d129e363a14ec1c912e6014c0ba84250aee10fc01c8cf30a9a13c469c8d9507a60e74968829c89e325cc029857702ea10941e884f08a9b25cc66f44f18a9a0e7221fc97300a615dc0e48175084a48ec42488cb087e33cc69c8d9507a60a74ad6849b09e10a760288d8512e6014c3a585290eb214ac3738db90d860a7464a8c9b0a0a47ea082c05101b2041415d82c31cc51e9e16192ce887f0f444b980530aee05d4212923b0a9a03d421f84f180a236140e48cf312e6014c2bb8175084a48ec42288bd109a1f044219219009616fc3618d6b1b7236542468bed063213c22a6c0511b0a0f4442288bd12e6014c2bb804b0c9e16fc361893c887f01446c28849119625cc02995ad1b721b0c14e897c839305d43d383a70392363c01a843e839325cc3d781750f4e0e9c1e881c90c9e00cc21f854d009a4fc424d8eb08a9b1534ad6804f27e23ac221fc97300a61ebc3d383d1009605d4212843f11ee3c249f7884d0d861ef23d7c1750f4e0e9c1e8897300a6014421287af1c791e9e4b981c90c9e014c0288175084a12643d38e3d07b21ebe47b803527de21343d78dc08f4f25cc0e4864f0a52139c29684e1023a126424d8053009605d421287a713061b0c1638f091b1d260e4b981c90c9e126424d805302ea109475883d911ee00d49f7884d0f7b312c3d7c7ab1a1d1e9e4b9805304ce1b0c7588db90d830f64a2c44e792e601443a5875909361b9a0e4c97300a21d2c3ac80f51306261c27381c9091a1b9a273c0f51306261ca1f897300a601440ba83d1074e139c71e8e110aee036495b82bf1b09139e0ba83a707a203d44c18987287e00c4035897300a6109427387a70f561ef442687af01b20aec08244e7806201dc36084e6839303d40e481d700d601440b885290a5a13824c3c1c903ae01ac028817112e605d421289811c9a10fc24b8e9a930703d40e481d700d601440b88471130201444b995ad042209024c0c97300a205d43a585290a5a1d6437393df09c125fe0198cfe92fb19dc6d949738a5214bc1fc935c927b126c6dc48c382ce121a3aed47101ae31d416d82b08ea736246a382c51c6d16d6a3880db1ce913c66d094651a611106a288d8487171614162894680a308b4028417ba8ee108a028c5290a5a05ec028838b0dbe395a1c5c38b19e635ec028817b02ea1094294852d092e1b7c2708d8f028e110427880528883363c6bd8cf302ea10942208d9507aa4fba220c52d0a5e57d21c5c38b0476014a1c5c17b092e16d42bc804b00a205d4212838b073a211445e8752871714a4028852d02f61b7c270816f028e16d422080370af20e2c0258d09009a01dc3d588c30ea716f43158cd48b6b11040bd80510a5214b43ac852f0dbe13840a3816f10a216d44b98d0905ae197c1eb8e910792007c75682b08b6b15e41c5804b02ea1094296852f07a653cc4a383d910860adc6868cfd24320f2432f8047003e5992220c5b119be)) (q (ReplayFast.packedGroup 6 0x4f221cac39513122ebc2838c96831b063427d4cf386ae03b415a4cdf86f2239401681dd01da0c42456c12d11591ad635a85ae99b30ddc0ee4cd58d1a574a65dd09504ba443a52bc1ab14ae0dd265ac5972996362a659d04b04ba4322658d0fb20f209748b04caf86e60dd4150836298eb10e49334c698076588a627c579189d316e7a1825d1ec131562ee8604989f00cc9504c4b85b630c252bc2d914ad09d6018827498930dd41b982d314bd310e3858604985317bc12a4c21809e013486e4c138bde139a4dec04b137a07725ead1931f1e0f648d94bbfa61a30525dcc3c707921554a304bb3803a397a5cecb9d16b60c7459b4ba785520dba5cec31b064e310a5ccd55716a12c265ae8b0925ce2d525c2d4a118ed2d8e59c8c48967b1e5c2a54b31943a4cfa591cadf06ba2b1258cc09929552c4616f949695cb0d1c560c2af0ace372a519c65914652a962f9856e94d30dd45348372953f026412c4a798b021614ac690c694ef161c39187a694eb024c2284a738b461d72084c14f021129c61508372922b1ae448a47018e021c1400d4a6f8df60dca296cdc90a5929261bb84e70a522922089c1130059298e3a78a6294db45bc7bf83d522ed29ae4d7836094d30b4c1b14a67a5921b9c357822a94cb16fc2444a638be62872530c0f1093d297e38394ce942706a45094a5d85f60ac24ffc01d13fd296e0d187971186296600980a694af0d8c1b94a5580960f32529c4d509ae0cea528cb311579293e50e84e6949b422483482c31f8d28268438a092015292e19a810c94931c042b746b18d621ad42b74a4793362916a508ada94870c745634a3fa28a0afc8134a3b8a7a07ea51cd3b700ed28de5a388e9166d28d629e84bd13f928ce330849e94630964517c55f140528b6820902707b23cda513c34d03460dca512c9090795288651090251e6a0f548154a2194420f641e98f3094433cbc1eb901e943b1adc359856e94333eec7b3825d1e99285612c85670569284e6ad80a7028a1e5a508c5ed09cd2836170837494130afc8994a038ace1aea36dc6d30db6139a3e5cb870f963372500ce9f1cca0f6473f49ff804a05124fec1dd110e05142df849e93f729fc55c93ed157927e61a6836c896f12dc0a249f790a20cec4fac6d70dc6139a4f9c4b309cd27c6958884a821b07140e9810d02e10586032816093df025406549eda9c613824f5cbd506362c7a4f4c8b72315279e8ec89e5a37a3e741e98fa68f3300d42bb92a082cb44540b287991ec905961e983d51ecd056e0ad816503b9273e12d89cf2311278e2d780ac93c30244b1549df811e028a4eeceff11ed276e10881d903ba23943ae410b839a042c9d549d9839a07140d645ab8e9e1d1437344df896e16ac183814509be1aea4e8c09113a24e1a2a0c7a30a8234124ebc1fb03b92756162940e93a7011421d881a93a302442b681a500c618ea32dc0db0cb5273e8cb83d91f09272e16594589393458c1659000938f16544dd410b807a071406287cf035a042c2a849c3807a15449d589c191b222fa4dfc5790f434e04a3442dda0b6424c847906b212224c43d082dc937b12d41e449bb8aee3a1a4dad09507b23d0a4d9c43b109d26c61658cfe935f05740b581dc935b0b2484c49ab96320c9c5f249a98f2e029a4d3c93703b92696073802c934707340e980f293435154157813b132d267e0568726933b1a44a41499b958a0c7456f41b398b6558c0d949998636313a4cbc6c9061e167c2ed43f78b060fda4cac31d1881264e32593fe9323197415844238bda108a27bc4f71149263e1ac8258931b1bec0c84943921e1f3479445538af617841c684e50c9622c42a9886110f2250a4c5c25d20f926262898505174d25560c581870059058625c9360822b010c0ab81610f2e0454052819f0b69046e0e29352821b043408d87ce890356d44aa8fc8865b0cb4abb44178902105a4c3c24d1d91260e1a3890e822b063c3cb8043022a02924c0c4e7009611324bec58529e525ce3e7828892cf09e4b0d453387ca14ca4a7c06300be07724a6c04f07ae053c018807692934f8c09d8488928f160496c429b85860a6a447c88f252207b249ec19f03b924c6213942a924b02640ee491fa9a231e43018ca0922b0cac492404b8096259a485c04b129924260258948872f012c1cb44e9809613a2478c04b2bc923be025962c9187012c92148bf809658e2443c04b1d811e6e025879a90a3012c70947f3809648e23f0c04b29e11f4e025960a8f7b012caf947af809639da3d3c04b22f11e5e02595488cc3012c3304659809619623b0c04b2b9d1d76025906c8eb3012caf447538096480a3a5c04b267518fe025863e8cc7012c759465d8096198a327c04b278d18ee02589148b7f012c9e545bb80962422181c04b060516d6025924e8adb012c485454d809623ba297c04b255514b602588f08a57012c2b645298096495a288c04b0fe513c6025879681cb012c07244e780961d820eec04b03b9125602586612929121e1b586972b011106025819f29390a7602589670795091e2d0942e83af197c6f041c989aa099a0bac00d2815041601987e0810b16043d34079806618ea029c02504b10146009938a809701e4025849b0391012e0e484e712e604140a3805302ea1094294852d1262126424784e107a2091c028804b1b1e) (q (ReplayFast.packedGroup 6 0x8b418850578e7a4cc2815d01721260b2c8d84fa58a761e1273dcfa51cf642942ba90a0a04f129ca06501fa31e129c8494ff385fa0d2c2734feba01e0b2c8ca4fe386ee0ab26bbc8990a3924ee0c78d771275136e02584da9edf0f4c7b741038f82040a794c4bd272d337e4948cde9dc3069477049fb93f6099a55cc06101951eee3dd807691d32bfc4748abc94a32ae45288a7e99af335c67048e996022b1c4748ace96472c8c54248ef93fe23ba4a4c5611e5225226c4c03500723c9a532c1cd038212fc53242ff929e0bfc6c44fdda8ba11aa1abc2fb05fa0d5c45281dc9f473e8c8d349538186254a7e7d3d105d53f0e3a485ae9f6f1d1cb2d46b587861ad23c9c8cb0f253ece8459137058246527d8d399240a199e33393c486af07741ab8e209f5f23941884fab855e12027d4c6cd07b53e9673d85830af2472a26dc4db098e0f227d1d19f227646445f990949f433e2c8c783d923593e66a9b93a69f033e04ab64f97833630ca7cac18509f53e4e1e0846a9f034bcc31a4f7da11e517c82d46b18e9e1d5c3ad86b081db03b41584f7982324aa2457cbe915ce22bc6534f658bda499a594c267064e2ca27b0c1a51351263600f898c8f1f1e3c8ed91bf07ae472a4c7c099131d014e2f7835500a61f821d9c3b323d526564ca8c9a9eb33d646044f5f990e0c7461e4f5d9d921e363c687cc9eb30c8c64d4eb3809a165c7594f5784d253327a8c49b0e5d3d260468450862b0c54133831d17ed3cfe55e8f3586462bfa799c44f0539315e301867c8e5302b43944315862a0c8c62b4f3198760c7463d4d7591b24aa25facd7517e9249604a892497eb2fd4133410d821a0a225fac31d17e933de67b87ea99df1e5c9c3427581ce1eba0a5c6c30aea09d2069c3c70792157c677402b829600ac06942098e2e0822790c77126713c769868d649e0713041e44eff93ce059412e86ce9d231c8c2744c5b8c960b3a509c0a9014e007450947818f021b9a202c4370809240e3b589028d5b0d5474846ab8d5a1aaa508cc5b1f1d050621b8a1124bd01a60a080689dfb1304778ca33272d3606aaa8d8104cd29d60468a74841308241d24069818e01a242bc8571119304ea0e8c131b953bae56f83271509052e8b6814b1eed3aaead191849107220c98793ea9ab33aac1908d589dcf16bc5244eab84ce0c9c5964d5986462e224ddc9bb1d5610b46ac4ee18222067c025802c937745bc8c1842722fd0e6e1d0839b13750826917820899af143466b4eddab1645ba763c64504813b0656f93eb17c934ae69582ec9d674a8c2de4eb19aee549a756c6850d2615ba755d16b0856459a74dc93711853a567c082cb1e553a462f787089ceb579c73a4e8b8c4e11aa69ac16108a11aae3a786ab1a693a1e9868c9a9d0b059412e89e684a309441444e778c4e0b8c06495c89ceb538c1e3918b0b520c3a734c6271cd10a6606c829894b30f3400e8a589cdf02f40548457079539a6064828894b30f1c1e6845714b1398e21b80a69cbb139c48486ba9cb328741854e578aee15f48c24e4d8bfe2e42723c1ab0151390e5ac85ff16b938fe07482b48cff536c6e546798cfe151433c47bb8f76040a4b2c5ff0ece2592089c123022538f60f589890e7a567a71bc0911c6709f4aa14537a5d214da715c83b11aa3892713c50d15ed38962ff86349393272483c4e2181d20aca70fd3e724a25832532ca65093d0e16ab683850ee23372341c5290d0537fe15f913685a30b446ff82bf059643e21b8d3e706e1386e70d83cc9c3b37244f1434f869e0dba1a4c2fb069207726dfcdbf2129386e94789089c2b189cab54e138352068c0ee4a638eae298a6a7c55525a903a60748d4e9c2318642d74e058dfa1d2a6ffd05720cd37f68049085057e44c26fbcfcf216a0b0c8384df5a94230226f8c7cd121d3366ab3865f01db03b40748cd9055d37ae508842086e34b1c1b84de98ef21b9a508c5e914213796a2084209bc30c9ca974ddf888e516ca394a4f86f2293a20fd54d083e107438186da94e30bb453882e89b831d5c3a8866b1241369e3b88da69b7f44ec15f90189b7343dc15f8fee9b6742c48a682bf20651e7606c879c8f330f4c3cc44df80c6137a4e8cdff13a136b6019944e92ff0b1c4bf4da7864e534a3eac5090fa90e5e1fd83968f1707943c547bd811a1ef2627c3d7189d27a6a9989e8911f00e444746538ee2194a49fc627127d347e3338d1e882f1c0c20b4cd18cbe3342196c137065933ce3338cf28a5f08442974da183ea57426cdc38d2ccd1e76100879c8f17148c3c547bd803a1ef26cac1eb1e411f6e28687da9b1f24dc9d54d89819607726c2cfdd057e434a69ac18f1a69360e186952111c936061908b5a9af7328c1938b5c9aeb0c54aa94d6ba2d645cc1ea8f7a968b0c9c18e8b449acb35945968315167d359618d832117ed357ea01831506422cda6acc42922f5353e07681dc831700940c592ca9a9b1dfc3734d478ed64d5a6a0c76b28964a0269fc69311e534e653082ea9a6b23cc55247698a1e1da494195168d631ac42734d3183d6541a696c77b0e5934ae17483670569347e1a582ae9a1f13842478d449a1b0c4ca504d098eee52d2682c12f26a1340e3b8837e82a305441ba4cfd85b20c22297c1d90a5d33ee2af85670d7614a252ac90914a926263b5871924e2) (ReplayFast.packedGroup 6 0x12bc01e89a2a1fb097487e51c1834611a4269836b0a7a1df421b80a1013e473c340d1d9031e1df4340868b8e4e1e0437c86f700351a060c78e910d161a048e051d99ea21e7a8e9c3790d5e524c76688c2a39f063c425837911ca07740c7828d20fa09ec898874f2602298a8e0c913051927ce1718e690c4e27cc75c51bf8efa46f49328369253146f6711845528c5211e423923aa37306ac397505ba0b60cea55ac267164e30048b98ab4a34316e47d44d459cea35127a8c1ab1ea125469d2828709cd110e4a78240880f036c0188595243a21cc66b87e51b22254420380b9088534d60e98d34a32b0e5480f518fa7861aea8c4c7572c2a11427f1c1f1240d0d5e0e681831fc503b61ab80eca2eb08ec8ba517fa4a24f9c9d1490f893e06b41b4890ea2f7189c14651798f1a1f0a8bac2311d8d13ae1088270867f0caca49417d83d61a8c193887a81bf0c9c3b686a30c1e02d40f4812f0a4a561c9468839107a20d43e38881037e22cc0aa93db010e13ac06f833f00da01bc0be4fa9864e3ea28b9c1e900e61dc419395db27c945ae17d80eca2134e94884486f91b621ba3a4c1fb110d1cd63a4873494a350145285167a422033a1f3c5a107ce584a8b2c42d094d451627382fd11e138162b78e051b9544f6161943aa20312d4880513b80ae032a89cc0310f75449625a84e09cfb3e448ca83d9236930165928c09181e557c73e8c0497932f24b15511984ae094c2f79488a20f17bc12b4feb856e129a10ec73f04390eae2c483aa9b2b55d46ca4e299c520eaa631cfeb21152f7e6318bdf2b0631fa773cee723d544060328144977312f45dc4e1d85f63872728d4c9028638766ff81dc997b394465f85ff1979250e24f84af12851ab632e86ad09cd30fe39392b91c392cde61f8b5302622cda84fc597043514b66e4829f0a5940c639d86c69fc72a7c14448a592120f32394c0190b1a1ca2365c5b90d950d66452835918253f3e651831d18893e8e2fc9159218e0afc8224a7994f249da6bfcd7f10c93d7684f825d22313bc6880908304ba460a773d0bd04ba449264cd30d19313ac69868c9c9ca708440ec95b925621d72716d30d1751285604c80e906a628526ffc09906a6394c71044bb8b9612ea6efd37126821cba67dcdff211532de9868cb689eb3ae41448e692ab903be2c0947e813703bc04d417ba9422ed204dc09b09ea05ea65dc4c31de505c624c817094a33ae41204a2fa94214724fdc703218615ec86247038af215d42b990c689f34f9c94c82590e0613e23d0cd030f1b16e436645d7997646ca16ec37506da1bf4ae94181830247fc5178dea84eb1cbc1b686fd0e4d065e3d0878d09ae065c3978461115d065e3d082dd032e0f942eb84d509ae1e340c78a5323f20bf4323864104ea163477342dd88c21e8426b878d05ba22be0d58eb085bb118422d85d70f42123c26784d509ae12fc07a878d0c560c4c1e8828b13f617ec7d980431036029c0498fa309c60b7463488ae9293588c7d147a188c2116c232878d07a2063c25f84d709aa0fec1fc83e514a6191c320822d051616343d0881f093e1c9c4a480ac8f430de43d08d5b1de11e862c683790c560c4c0c78ddf05fa1e841338e2d14a129a624a9509091129960c788e505fe0c424f1c25d220d1e3619a818f07f20f942c686470c821e3411687272572278a3c6c6410c8e11841fc8f5d0b1a0b7c16984bf08b6063c195828b045a1e340d48d5b126a1e7c0a28a5a8f1b0f941fc84d5097e118422d837314760ddc67d849f146615bc2d7874f14ca1e3452f4a65897e1254532951514d13d762308f5d024202a27aec32b097e118422d82eb0c8e19046ad879f0fc23d747e748afa94222ba7d5c42d085240c27b0cc331ec254dc8f84f6197f64d0c6134e7b86de3eaa079c18f005a03cc05149919fc626424fdce7b13f53a7e05480431ec129465288e7ba94230cc411936e8f4339ec73f8ea11d3e1e847325133811a032a87dd0fb093d1f4e35b87d29f2f0bf4929419b83363e5a7e1c5210a4a149c6604dad8a5e08aa4a5c7471f85066e4a5819b0a0630b24c2c98515ee44cc57349859b5a2612899c5091601377e27385af0dfd36b6287850315f534de4998d4c93470a244d1897281e724dc07945538856154a4dfc3d3137d266619389988883073c220441b8ece106a49dd435127529de1f48dde8d6b160c6d646238c461ad2128c0c104a124fe064893e850f17ac14349a58416269218fc31f1a6d268632f89a09387063c4e149db8e4a29da103c20713b511060e0844092170de4485495b8126256a456c31b1159335e304860b0fc92f267198052977b335c5e18bc90a0a2ef2390c6b1293e47da152c2a5143a0c3c4898720a263524c0e993c2a22b0feca875111843e25ca887c22d221b39a414651099c66139a08fc11f022200b266dc9cd2a4d335e66b85130a0e336a49cc939051943ee0d6817f030a122287ac0e7293e199c15650dd85c60a3225cc4b903b943266ad80a925360ad2029c05309cd1cae3be872aa16b0f9417150a9843e0a32143c2872a2941f6141828ca0db25cc14649c9866256e24d6c21f29c5248683682668d63272483e89ad1f91172e3a386b0878328742b789210b96089c1e085aea0fb0b14163901ca0eb1d5c4b95071844e0c3a836c3271629419e07482aca0b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bcc32e874d03b2084412083791c0e17d42ac843b28f10de624d82e706f11d36a0e849b0eaa1d340e7872714ad0de60b383788de750740b48b111b0e3a0412e8de686f30de4379884b1c691bcea0e81cf0356054214bd16322ba1c5c8b0407180e2362a0bbc6f3052e05da282c1ef06fa20f43da80d1016e2f342828ca70a12330a282c9190a0a32925e6ccab198a140c665475b84f2090232ec75b004651b225cc4b909cd13fe6de8b070a0e13fa076c65d01d90b6616c830a96572adc12682a10eae1d44a9549ff93fe249258ac79701220bec7d84ab7804a0054126897282130b1408449b18b0e3c124a6c4af280921b62c180331d191ea601889b08abb0f94af343e380ba0f8c03f43e7a0ee15743f787bf10da451c3d4907710da451c01d91590aba1fbc3df894d002600f47b983e729ca453a1f3d07710da451c01d91590afe15743f787bf07460f641ea915707ce452a4a6d07722b2206c58a47a9884a25f22aec55d22ae41dc1f891470b0a44fc8ac825d21f202442a58fff112208ec89a455da0ee21b48a38d67056e1ea44a68f730aba454c2169158929b08e401e82b720ee38c489a91f70ffe52cc7ff94970a9602343a947a9a0ee0f441e983d922963dcc02e8551156e05bc3ff91348abb41dc01d85790742211445e884d0f56210c90c87a921ae165c0268e171b16157489a486da0ee274c4a647a98f5209e487c886d20ed2ca61f2961c963f1abc6f44b1584ba43e23d4d13f20ee1ea40d592b3129b43e4436c25d22b11ea61169135045e3dcc118915720ee3ffc3ff87ef0f5225348a585ad00ce21b41f283cc8883014402b8013088206942da4ab79bc63ffa552c439109d058e0d48f331c25056658881ab02c605646774a6d886e50c2490c43701512276aa087c28e633f74237432392420c8c1908b1e8b8b02b455244dba57652da200c08901a10a763b886c68437134426984010efa136c393829d031e171411694f504720c4c7a884631b9e1bdc52a8d5b0df64ae4536846508ba18ac19d82ef06225324794918b0e6215c461486fb043641bc55a82670ee2340c41c883d110221c444e93390b9a48cc55b489d979e2c54a7f8bcc8437086c44e8ab4843739fc1688ea11cca1654a34804f1176487490c8d9104362ca45ed8aa712be2f82594c2450c263b0c5654895abce3b1a200c53d1ea20a742318dcf09b61cbca7a877d0e4e1bdc52a8d5b08ba1d5495c86fb028229b4232862b032624d40d189511186074c4de8f290e620fd402284bd09a615c4509830b0422225478a8d8120de24841338b29221610041938b2a912b1df43938c290df6225465680291d560f5c4c5d0ff131645da656cef1113a2824168890f885609746fb48958a621c2c4878eab1de23a84837851d28d222f444a44db853a119423184bd0cda1a5c26984db1e2a29b44128d5b092e373c22e8935282e47642a883c9195a0cec322802a89b70a7422e8463091a375c937869709a6356c24b8a6d1b9e505c8ec8cad0676136a656c29d08ba118c7a8848d1bae49bc349818f125a1a5c6e7877d14c6139c39180ad2c8a089c6ef4a6d85160a7252acd5b0565243e2698ab4913b300c559895f180d20965698c73279a31ea332c4f505c50a7614e866523b23d4429e8825035a07349b8877d053a116439a961108aa256c22884bd06b213d41464825853a45ec14e8459104a068c22a8d5b0e4624d429e877d09ce227425e84d3091a375c86e91bf2c32384c0a28307221922762598a54904b0a7433284590efa1cbc6e492b90e4e0da48ec8c130df6050486e844f1c26530c296828c8ccb115422c877d092e01146e492b90e4e12f440f80a7126a1d5471481411e910a7614e83ef087611a2296c22305110a76267829c89b7212c4dd439d8cca3eac811842b20410c36292852319590a7614e877d1ea214f40d69371061a11a439a835902fe0284836430d88d23d4429e81ad0032028449b822184420a3217fc92906750a7614e853d0efa063c17f86df0dca1b5c39387550346136c11694b90a590bfe23484d3031e0a741b58f510a7a0cec1bc839d2572068c050809f05fe239418646b79eba471a24ad0cb04ba43a21cec29d0e460e743ab846909a60dac19d8379031e14f43be81a30142027c4a882ff130241f466f439d88d2134c14e836b06760de4391818f06d23d443be84e7228a1adc180848d1d5a10dc2f980a1013e384c07980c5282d0c36487831085ff087c17f429d853a0dac29e81a3061a063c23484d30142027c6af8d8111ca474a186c30d0e46064c1b4829d23b20e740d1895108d210dc0c786850d260a341208913044609e42f98eac88e31a04146430d83260da414e91d9073a1df43c0877d0e4e1bdc37d92b91b9247640d1829d06d60da47a8853d097a3ca424f890f08e21254075830d015e20949fb8bff0ee2327a412cac515662b5c4128aca8d0309fc120439d89a21df4298870b13b6374c95c872714f2372c37d814113763bc428e889910920e7483d916f10924f5c87e429d86d60da47a8853d0efa14c438581932382068c8ec8681053a25440158d6b14da276c6e994af25721c9c8b88dcb0df605044dd851d113a1fc41fb89a384ba3f924a8c53d0b6a16962698550853b579c73a829d137a012c2b085a50b5216840e9808d12a20f2446182af0482) (ReplayFast.packedGroup 6 0x67481784f5008201fc32085fb8876029c53a84d308cd067601e8443033a15442fd90290876130c71445fb9ae600f42fd83d10aa205ac0ae8797031e0a2c4d480a308ae3a6a2fdcfd7047a410c3158c690ad906762fd819d205117ee2128935084a50942ab90450082154481f8425031e35cc215903701264bec63a925f0896236470986d8833b067481f44f59fae40a411e90430af218ac1e984f52ae1170e11682a68adb08bc7f0456180ba09ec96694170abe0d1ca1780f28887110c1f9902889eb23043df93d6888741141e88fd7007a110c11c822f1fc20d6c1f6902e888710a421fc0c7206d100e1e884d308d90d6e806803b0b0a0e844219219282a2fb412e82b70d620ae41778ff115ca0f9a17fcfd7054f0a9c7f090450af200cc026859704ba3fc44e9902907b23b4ca0a8e171086213442282b70de64032153d04504ba3fc44e99029050f10b481f419d885a41120c6d143239644f481241258ac2063c50e93e30cc60aca040c79f146501a675c8e692b8a13d200dc49b0932123c1bc8043018e006c0348091011a023c0ad8081099e0fe41f281250356048404f818d01c5049604084cf097e0de4034808f011a056c012801d008602a4092874908c242a41959114831b027c09081a5035602340c78379032e2c542c6891b08d5020602180c700360de4034808f011a056c0ce84e1010205640c7848f003a063401283970936126414380a9024a07ec212872f056e1e5c11d9125139e4652143c379034a04843cb8143067506761bc808102b201a4047808d02b6010c063818f091e00740c6809100360e5c24d8499097a14ec29e8a350f2e0bec1ad8287033a086c70d823b139d0a1e1bc81590626023402180c7033a048404f821b09c62ad463e8c7b0cea20920cec043121502061bc8069011e02340ad801d0936126404081ab087e02a40ce92b9054e118c14342a7893602040d5819d1b9201a40478379011a056c21f94971626010c063818f091e00740c6809100360e5c24c80f509c22c3c0fd9225167a049c892845108da582476382110c8a3bfc7168b23173a31949d687c5016e2d420cec081035602a41bc8069011e02340ad843f0086031c0c7848f003a0634048801b072e1264153846309c248940d580a908ae3b1caf3846306f203d40fd8b3d0c8a049c77f8b09072a38b45ce819c854f0de4034808f011a056c0409497035610fc02180c7003a0244012849b0932295c1b9874f0ea20a9c17f8a352202275a17fd5051d720c2a153c45108da0a1e51a90a9061502061bc8069011e02340ad8043018e123c012801b072e126c24c8287024a02a4063808f011a024415382b714f202a4212808f011a024400e808114220a3413482ff097a28d427a82ef043e407c1428c21042a1fe490c921f0fce100c019820e8807425c848908f09ca103a17fc02509c211b40fd89ad05c644043cb42a788c6115c76384e103f626f46a2828b14e632c477f8b9c850f0de4034808f011a056c0488043018e006c24c8121013e038e65884e31e2901a603493870086029c22f846306f2063c08f819f034a253c24d854b0e5e4dd408c81211dc2031c00d839701c6090414696170f9e24a44258721052e099c6078c3716662b0c2018bfa81c7010c0538069270e118c1bc818f023e3b84063801b072e038a034c379031e4e1c08f819f034a253c08c812100863b8405380c700360e5c03484611d8e343c19d406980860de41cb80c700364e1c08c818f023e067c0d2894f00d23b8488a80e3823204840c7893905fd01a6270806908d9031e0498e628037130426884d509b20de41cb849b0932123c0c78043050e1b5422186452932031c00d801d017a3b8486e401b831e010c0c6940508a20b8c3a8861f054e038c0a2802d013e0494ab9801a854f547c6e487510c0e10942d8818f06f2010c2b68025013e1e5c09281df056e006c335843f054e4654508901f161a01cc2e1844d152e2a649768aa28b872f1cac48b00889b144c71340c7831e0de40e281d3011a031c08f8cee88870de474f893508de119c0e994050c7a1142143c4d90dd6525c66d81a526ea067c1bc8397093612640c780430b1a113414385c30b56110c5e685f312a62c42221c18f0122110c01642878dd6113424d84d9292e1cbc2478cdb1f2a06949ba819f06f2063c02186d70dc617ec048802d050e2f2414582e329310a1e4a7813f1f5e077414386ac8bf71bac226848f09b2336ca4b81a526ea067c26084d109aa0de41cb849b0932063c021888703a602343e7895301963a7ca4c894f084a18ac7ca80f5066643d42fd48878dd6113424c849b0b1a123c26c8cdb1f2a525c0d29375033e130426884d506f20e5c0c7804301ea077444380a7005a2394212894f21ea246ca4c862b0bf5246e6e084508bf70c4c39789cf180a0a1450885fb1f6600d44a44887834a063c1bc809f162a11bc233891b08a1113626c8cdb034a067c26084d109aa0de41cb818f00863b840258eb9089a023404f88870e620ccc76346eb8982134426a84d906f2126c24c80430242277c3fa9387017a02342c68bcf0b562f3427a86eb11492f3e1978748979b063c2e185ab08a217cc588cd372931299e09f83088e9b1dfc533471b9086213442286f3a4321eac38d465d94c64cfa2fac3f908d10de6a3686450936)) (q (ReplayFast.packedGroup 6 0x294807901b04ba274c7f34201808a031a052c2ff1e5a08bc7ed82ff1e5a406c7e48317014a40441c69019007a04c4212881b06f504c62cd8055007608042be838926d231a42ef9415108617dc12e921d24321f9446b83bd1ce22fb45e98319052604c440692f8814b0bfc79683e9062e3f2401d901b0afa00f411c900107360e842128429014a404a1cdc17105fe3cb41f4805d2036154442687f11ace097415c8fe719763fd40b595f1089e03a21c6c2ff047a3cb218bc2ff1e5a0c5c11e9018862f3f2480d831706f709747f3431782e20f4c80882ff1e5a01741e88019062e113c01e80910aa2363c4d7431782e20bfc796805d003251cc779855f259a02442a88da127550bfe7e4831720320dec7698845117a0f64a0a82b7203609747f3803505fe3f6c13c8543051a18ac1cd85c10e161af433a865103390bfe7698845117a210c1ec81ff0afa0e24634859705fe0e1c2fb867086f7406c12e8fe7062e40641ec857d0852180480989672c363d5c7ed4317871a406c2be83990c8a08ec1fc900106f6161c36e82310bb63f6c2d0804d20220f549b494150d8a210c18b9668871b406c216901686f7403c7e486b1094d0766348958083ab124c38c40718b2e01c20e7c61d1d15071e08791c882e3073c379841d03aa1d7c0e381d902e20104261807b08760dde71485fa83b31bcc20e81cf28420764108824106c210ec91e41cf8f0e0ddc1bd84f1039e3c8c12e94171c15073e2789421039e3c5ca10837706f60974a0b8e02839f08e40e743799e1e25d20e7c4f10fba1e7c1bc81d90b2e08040e784391ac23c2c68a8ed92bf20e342f087e7104a1f943258eec88730ddc1bd8439282e33e221cc1cf06f220942a98ef91ada3b8c32595f9288a205a0e7c6f3083a1d540e78093154a10e42ab8de48aa71c5c1bc81d90b2e20942a98ed50f5235522a9c1d90402154c40c48258916107240cc41d0876206c12e8df889e31bcc20e8daf284236a40ec85971b6a08046d1848b288636742a98d97012613c23eed4210af2511a3cfc04508391e1e24b841c8e932664ac98b728de70fbc20e44f1954a10e4278462d8d7a177a30ac07b00fa00b22efc577270510761bc879e868b515ca08429b851239a4ad3426f808a24dc0d642058de6464a0f0c567084103be0a68149249102162bd864d006203bc4a3923f0e221c344218085108902960498447014a119cb08841c837f111c93340b988ce065c2354085911e02140f08811227a05cc14d864d01b2081401c838901720d142f187e500921d242c894ba80930124041878681731a9409680d9040a00e41c4882d105e20ac41088ed037e22e4a0094ed0172164431685df04de18523e2c3d92c451ef606d8d7e874f0e9c0cb47498fba23d4a7641ed83ca204a077c0ef03d91cce711960d25311bce4f1908a8dd737742ff8767251113c62ab8420893b586c3f98c292a72170c27344938e6640c2220c0ad0e59047617c8cd0821f043c214842b238a274c773410f821e470c21691e0822b1904237410f9dbe109402286eb2066127424991e523c2477c38b90b10882046408e810f022a4cdc7d6808f011a25fc278917c8883124c8ef91e1093a47943798fad07e64e84707812108811bce38b897f22fa467c16f88ae8dd742c471c91e103261bac24b91e48dd71c5c6a9848b23bd19ae165857b0c96219443988dd18ad11061bc844082b30de40ac466581921992331c3df177118f61bc8e9e822b0de408a439786f20e5a31dc3790f7918861bc863a8c3f441c99645d38efa207a1f1c04107c5172e11e91748b871d5c69a42518c4209422dfc043014606941bc893c854b082c152439b8ae60e6a1c2d1f1070915b62c389a08217010c77040c18182042a104c42d0411158605089528a23174c4b544f58eb60a32221c5cb1266138221fc2432775100e213881888031dc43bb8c9a86b707c49ac8400850f0ce42a8419d89ea40a48228287033a3f5a17fc04d006a15f476983d90b2e210cb11948d0d8a3c2490c862f03d22e846c542a79a42239a0cec4031e7213d481490450afa06741e883f907ca4da4821902f108a16542e1804f117a505460e900d064a1b120ced0450a2213d481484031e72407412e8ff1282a067482182a704f20bfca0b861f20190676822851109ea40a412e8ff1012238cc80e87df087e40dc0ce8d73088608ec3cd902f06b6374c2a18fe08a2310fc81b84f52052100c79c83d907aa410c8178443833a40fc2d094c3208a13d48148d7304ba3fc480e80910fbe38cc2888557259a372c7098347017a0f9c4a68bf3207510fe2018f3909ea40a40ce843f2086110c1ea902f088e10dc2fa4443886e13d48149369108648742018f39087e410c0ce8469087a111c817888d088510fe82282a704ba259c7f84403807a10fc11c83fb007a063c0ce903f09ea3f5c8148d730ada40bc02e855102d605743cb802d0ac2100c22785bf01d240ec5f983e68ac300f47eb904509ea40a46b9941504ba1ac49d58ff10ac2384a2b6cfd7047a410c82284f520520f4c1ad856c888708c47f042ff845a0bfa0cec4f5033a45d48218f391fae0a9c116900d20520f64145904508863fc4b0d9417206e10a4a0a86b10c3f0ae41a383e689eb110c4e98ff088873f5c12e9044833b067402e902f09ea10ec49a419d8886) (ReplayFast.packedGroup 6 0x444afc8ed7143a1f9a11fc5532bee21f43f88247047e581478342478aa636c4afc8f18847f154c325804b0a46149411f81111b56366471787d71b25034e04d804b0916034c1f885530a4614946b78d691aba358c32581111c5e355c3eb8d508137012c24580d30aa6148c290809b1ade35746b195f70e2e044443b830d1aad026e123809b0096122c2a985230a42367c6d88da52bee1c5c08888771b320c3644b92fb0326146204dc04b09160fbc21d855301363bec1868eee81370b2c01b852301361ef40c981471c1d0c36025848b008a154c088823f018e3b5a11fc523047d091e02585530a4657fc6918cf11a2e08fe3358e6c81a71264025c04b0aa608fc2c0803501a60efc1868847080a3b94213923b048e21343f8886c880b010c063430d847e012c01a80d300863c3451880c71db5091e2a988471cb6056474140d3847e012c01a8553048e1e444a3922110e61014afb80d3084a28d482f884d0fe20fdc6d840d38aa6149c2918893108e3bec06984af1dca109cb018409061a38242ee960091273c347778a3101a63b6a3c8c23f009600d42a987e707ee0efa202c5531d7e211c76543bf8aa636944238db0848f154c6b188471add08fe2a985230a423aa474e871702223a4c11f8893048d08fe2a98ea91d3a044474987170a46148411f82478a32064c490423f8aa63aa474e81111d26226c471823f080a06ac733423f8aa621ccafb8e99243a3aa474e81111d2610dc0258d4b047e034c747423f8a4e149402783bf0a9223ec1658d8c8097154c0258ea91d3a341c0888a031d25044621593a88097063c0258f0d1a2e08fc6b18da5007628c476d8093080a067c0d281110a9908fe78680391462280c76d404b8aa6293401c88471a46154c01c884700963c6411b8ddb01ea160411f8e5b048e3b2c51288590fe222446d84247848e127a025c03d0aa600e4423818f121a3b2c1fd805d00fe051c0ae816f02d6198472d802d0592237406b8efb0f22012c52b4a4d94b6154c6d88d2f19e229346f19467112601746bc921d144a364a52dc5530076211c6b783971a45295e2138ee4908f16044234a4d885a57ba4a3c3d5077249044a34a358aa6160491d8849113228c4af78eef1db63afc1f2804a908f10b442395ee9467345c2168d2291c3024c04888e0946327fc42e94e4944b149c292944c943b48743eb94131d75026e72495f6809712bc22383c91f86026c29e804a91c337bcb018e9291bb57dc325887311ba2382069c3e5095e034a486c3d312190ede92083b6942b0f4c1db45538aa63c92509c7072639260e90e884327ad17b621b8a768aa736dc50a8eaf1426260c3f3921d244227fc774843707723b440df84470bda28741e883d901a611a478f84b30aa5287650a8eaf181a260a1dcc5270a4a013c1ea83b893ff10a4af6498393063c7c2bf89ff00860674448823b1cc1260e50a8eaf14260f64a2982b704ba383474480910a963c4c0ce842d057e57ac1f389831e01285602289fe942734a401e89fe940700f406349ff8a4e148c290825d018e3834774881b0fea178421281931e26581c20449fd860e0c0476349f7aa6a305c3018c3693eb193c416485b90b642924f9d25f0abe497c501814093c7394c76349df83de56ea4edca311265275e6388c7d15a602dc9b749bd831e01f403d8316935f063c227805d062d26a602583c8934f38ac09449a18096397a4ccc5ff25d5203629e880c8b5f4dc42d784409303063c14689131ded25fe140828c8bb714bc6d6856f122617ca1d4c77d0e5908a624b83a9031e1df42ed846308be11543978727133e0a341118c3f045224a625e83c8845300749d282288bb7118c3be845f0752063c2ed85c9133d176e1d485db0b461df4a8e96171ba6063c10d89cd1252011483647638a5a0a32312ca4d0c4a067415f83e68c4b0b043b1452d8c4a14b24b5c28d065644c24a9c9252749127607e829282e305c424e495182e238fa25cc1710971253e0b889fe929b05c4535416382e2058a492c171124925260b88a5a927b05c44a8493982e227ca499c171221124a60b88e04923705c48a248a582e22292485c1711c3903b60b880ec869305c41a4490982e2394247ac171142923c60b88dfe8d5b05c435648eb82e2419a461c1711fe506060b88180917305c453448af82e22992447c1711425014e0b88052821705c4085488d82e23a42443c1711df905060b8814090a305c44d4482f82e23972416c1711c4120960b88dea81d305c4074481982e2384a20fc171083d20360b889bc8fe705c44ed47e182e227f20adc17102b51f760b889ae8f5f05c44fb47a782e2289236dc1710db51e7e0b889f48f3705c44a7479782e22602025c17100951e1e0b8890889d305c4274476182e223c23afc17111851d760b8879a8eab05c4428475382e21fca3a5c1710fc11bce0b887ae8ce305c43d3466182e21e5a32cc1710cc118fe0b886588c3b05c43b045fb82e21d722fbc171244d16ee0b887528b6b05c43a5455382e218fa2a6c1710b7513c60b885b489cf05c42a6449382e223aa072c17101c910e60b884e683bb05c40ee441d82e2063c922854d1d590ef605e822a87370c745cf438d858e06721c4c1e92679087656685b904390dee19589ac862f05c40fa89a681a7111c06942ff88ce045422842939f92))) (q (q (ReplayFast.packedGroup 6 0x7d4838831304720a2c11d8c291ab610ec2308425037a0d06508820507b2175a0ded5990dea28441028e87006a0e8c74b88491dce136c6bb40e78a320a34050809f26e2082c21b852504f609e40de81a52402039c0cf854d0216337a0dec519051a10dc292827904f64dc439a80ef0142027c32f820b037a093c4e0856f0d1a086c32f834108da0b8c1e184e08683082c28883e5129506f6b2293710a3210dc292828d04f6090c9af80a10d1a086c32f828f04162aec15982af105a007c0de949303be0c4c1a08453097e5284346821b070a2bfc664930719b90e16346821b0cda0e1443d883d0d461ed46608c1915e90d0633694a10a4e0e1443d8839106a1cec4768829068214ce648932b18cd0d06365834118d9149e57f8b8919ba1aa464d4525851a1cd432f820b2536016c4ec852d0b8914669b8821b0cbe082c28c929b036e206c00b8043051a591413c824f0ade2aec15894930476252c7c9846e8a334dc432f805b2c8a1464048881b04a6005c13c82b528aa0b5c18745198e6a4dc432f851914a9148e05a835a8a43528455e888317a1146632f896b2191129613480211225123e956964513b226f2077c1b71825000e00180ee810b000c042440b80064dea204c00327f5101600193ac87bb000c45a43bf80061d0a1dcc00311650ede392872308710c361b58922846f1de43454235809a165c38d41d780b24e820dec137062d06d622781dc82c70a2c3a64109993a2b6c5d4876b17fe06e461a40d3ab320814b138845117a17042eb409b90320dca03fc33706662642025c01b090100160d181628007000c00283eb009600362c385a10dba33a2002c0051b26001475f800500960ee400280031d960fc4747842d009625f4421887329f21482001c005009601fc0018e011d1d000e002807f1b263b1400183d9001a034c6a881690135034e002807f1d8a000c025840b07710036025848d000a01fc76280031b263aec006840b080a354203fc1b501a601fc001804b037a075c72a8ef50212126c6b441d7837a0f940da80d300fe000c0358235001b0f6401a85270a4614940eb88f70d82210c4268845244221cc3d588bd08f611e4007800d0a9e152403b8411252e0c947224235ac3a09020ebced7046e3bea0dec1b501a6000c0258dab1b3e102c24d8d2e836b01fc001806b0a660902069c04b01a606d42468e98836b034c75180031b1a15e403f8e3b0222012c069823482230b140a784a480ff000c025807f01a63a8c6c6849b1a96044474c94f910fa21dc3f8886128a60c3415f8e671c32356c75481d704ba37ba04dc48f036901fe025849b00fe3c1c6b4809b091a3bd204dc003006a53e443c884915023c6203fc04b0936000c088807f0816026a03fc00307b2367c77d83bf04ba3b5c5368dfa8007012c1ee8003047233c4519849b19d625f4421887329f21234689400387ba0014025852300fe3404720805d0812378c7228d43091a396c725800329f101fe1ee807f0aee06f467883b70fde1efc519897c876f012c44883b6837b01fc1ee8005009606f428c85218936354228cc07f000a0f740de8d9300961ffc3f3887329f20ee62468eba837b0fec047818f007a012c02e840901c20ee46f1802d028e035c24681bd007214646cc8a311b6106f60c7803d1a5e06f46ae45198aee275203fc3dd000a3b1468e8dab07ca017401e85851bc601fc0c7808f1ad2051c0b7802d1caa035c4ea43dd800a012c28c84971d1e36341fd805d01c20f746f1816f10ce352c71d87f10ffe3a8a28cc04b092e341a28bc08f0771109e04780a688174a9447b43b9831e03841f4803d0771102604985ec87bb063c070803d11c20c341dcc8d92a1a134c4d7846685230f744d94237a96221744ff40e187d201742a8409b8096148c29288f710864864439847b01c2035c69e8cd105de0be404d41bd800a149c2918525084a10dc4be8843244221cc23d800f01ae102c016805d1d6906d62bb80350746211445e88491132210c43987410a4606d40de87390a4a148436082b7046e11ec23c800d01ae152473596292a4e16f40c982910a2e39e211bd4971ce50016025848d0772034c00285230a423a641e983d51dea344c11b8efb1b9a289442a8853113221844ff8ed7086e24ec0c98eef085a145a1dcc00501a6044474c83b91dae3bec6cf83bf885227fc42e9368877300140888093086e0ee491e8d128773001406981111d32367c4c183b8861b109421b8ea92bda3a4a088c48d0095023e046808f1299001606980050096044411ac49b1a95044600280db29f221d490b8a251b8a044411b82351a0e3aa471d814f1b1a15fc4ea4111944a37142938ea31b2208bc683409b9b1634ca002c0051086487443994f9061900162918525013653e423d800502210ede24d8cea822304446b78a811ac5026e43a921701360c3650a8a2500960c341db8237093634ca1dbc22f1ba90c361dc811119d5026e43a9217144a0ee443e87f101360c3468e8cf5046a348c680857d112233c2186c039013621d490b8a2510fa1fc41868dd5046636ac72a858511210c3651282371bb62a041dc8a251a2e08dc6e842478c8e10e211fcba508aa2ea2088c49b0095038632b80e11a91034e24b804a81370f4c1db8d248097012c1f885530a4a122c04d80d3047e3bd477d8eef1b3e) (ReplayFast.packedGroup 6 0x1440af816f0c8e1904322893502c6018c22788a5079a018440c88bf0db24a3a031c6410c8e135c261893502c6134c23381f500a2057c330816902de007c031881903ba114436c808112b610840c090fb065a1942031c6410c8e01440b7816909a6135c2338935045a07d426181631ab6191400f818f015e073422580c913920cd40d6808100c604940db94171dfe10045ff8a46824b119c06486470c82191400f8d4f0ca21aec96684391dfe06d4374822a80c7163424f8c3f2b621222028c1f509a6191c320801f00a2135c08c84c308ce018c7bc92b1023656e409a81631d8e3ae409284510a5e27cc2798ff70ff6353a0b1c04506ed049614589e280a3135c0288517022f130c75c8ec680a3134c23381170c8e1904322801f031e29d42618427065a4ac408d8d7508a201144f994eb1d8e121c242841912ce14bc374828b036a3bfc1154023a2ce542a00fc4d909aa014400f808d00c6049414586450efe19040b1874f02da008c0df86e900a2007c04680a905160644115845d1eca138a0b6c1bf031e1dfc0288645003e023432080a904660a2c03184d5024a058c28081b50dd205b4115ceb10c0608aa119c88d0f0216341168c3e84571da40e8cadb12de2f8a0b6c051003e191414580a90efe018c04684d5024a19040b18501035606d40d48d5b0d7a18ac22e84c71eca25240a282ef066605b20dfc28b0efe1914092801f00c61904028808d02c6140477f41b59dfe06465698bdb261a4ce463b876b043631f20b6d599073a42744dd82c511221fb43f48827117a0ca42e0816c804719143bf868d00461ca4116829e82db053c0878fba82c71d643cf8dad0481049600f8934811b01141f780c7014e134404682fe80c70fec213401f803e018c092401f8dbe007a031c1630466018a0b1c4d90472118c230801f0c82058c32b83610aa64eacb2286c90d223c74658416385161404274412580c63b1a071c819139a07ec0ee866106a229bc0c8401f80a210ec23184610c8a190400f80e3045a018a071c58d0efe063c14f8c3f1d8e0cdc19983130b1a1dfc0c786d714920dbc3b089cf009637d200fc43b0c8a115c21b84610b1a0a2c320877f04721b9c35786ab011e0e5ca0b85112276270ca6d8183003e14ac4c8962a81a7017c89940638c8a19043238051087610dc2318461084a1af40c7862b051608bc071868d0d221a3c03186d109d2136424d8501024a089c524836f0526273c0694125845604942c78d1f1dfe357c6fa8a091bfa0744ac540638d22007400f8063044a017c05e899109b2206488c8125939e357c65840e38b56058c009801d003e028c00d931d110d01fe3b889de80c3018410d81930c821dec1f28051003602040db828b282e01fc763831301c6138452c815f02da157c2d48787037e1bec092872f093e206422788b8824b1904acc870b076e138c1028a112c8600d491d88490217226451740e3831e12bc25984b50986127c273869702763ab49f18dd880ff1dec0db828b282e006c1f280511d7216b4af3961d045a12d4261800508ae56ac07140618c820f9473780a9139a02f42aa855f0b5a115c1e48ec7095e12d400d84c3093e1a5c0928dd880a3006c02889350c8a135402884d109823ae408a85170efe22941e6855513663b1c6ad806100fe3b1c36f831305d612046fa828b0a0208144da8fa122ca2f52030c05101520a2c19983390352068c88081b50ebd014626c845708c23c0c00e818f065e0184085805080c3130419784cd0dae1b7c372843b08ae10dc23184611e060184032801f050e0c4caf384250efe0eb430e955d078e127c4a1888701024f8c37d87cd09ee26a451d828b103239ec4558df51cfa14843888f60865f133436f843b08ae10dc2308f0300c2019400f801d0efe0cbc260861d2aba16fc44386fb0f9a026c69c44cd88c2115caf38ec701c21334779428780ba0a1a365c641087106fe21b81be8d531d5c53a809f08cd1a2e02b84508cd72f8c4418ada8caf0d840eb93a100ae16fa30cc57f07ee1c5c67b45ed88721bfc41245cb806656422e2c2e906ca1d2a286c0370a191136419844d15f6141c5804581a16640d4286c3f70fde190c3f38873059633fc432850d11bd154e1b0803d0aa213c6a59889f09e1153622b913a871b0b141c64529926e1d7a293c42d200d109e01e8426882f105c0c845258b0248ea28cccb10a2302449d544db927e4a641714389816a0e22220c93908d10f0e73486ec870b172c338420b896620ba0dec1bd0cbe0b6c09d89cd05620abc1a3828d0e4a1c8c3e9820b1d5a245c49085f2855f06f4392820b055e0edc29486191d590abe09d81bd139a082c32f82db056202a41a38437070906f632f82db02762734159413b8cbe016c1b58369056604ec21b8d5a8277016c32f836b06d20acc157801f004a1c94391813b05fa246c49981bd07861a4c4c043c38cbe082c69f41bd850606f483e413b8cbe016c1b58369055e0acc09d801f004a356c40c83c3076e0c3c140907d08ae032a1e1c05b06d2197c1b582b3004a0abc09d881903be082c1c2c69314c5077e13d825280b71a4c02d41bd8c36032a073c9bd2aed016e073877b036e016c55d8dba80b7039c3bd81b700b62764b22865f04164dc4220858f09ce34b4932862b0d1a086c0c9866d0e1624bc41682b303be)) (q (ReplayFast.packedGroup 6 0xd2c22882d120de243c4eb414b8186497c1b28dcb0e1204460e982ff097a134c29d888f022210e43208441051904461838301048101464fb819b08ba014425e84d104ce044430189d718223b3c5934111983630b4611895f158503764278557008a37243978dd70436030c92f81d30221012601890b7218242f485790610ffa429c1c780db0c961654045820312b1000e05480dd03a6213c2ab848b092e011c02480031b92375c10d925f0223114423340498932064c42785710916125c1fa80472952124ca6e80490cb647541eb91e6809347bc1eb91dc8007126406e96450326213c2ac85710916125c1fa83ab00063cdc7df865b1e9d000e1fa84970932122c42785710ab203740c996450756000c86184cb23d5000e1fa84970932122c42785710ab203740c9964507560e3c24c96450326213c2ab8571092e011c08882b706ca372c0a58fd5217e431c855906501b600c4418864b11be165402782030e261c3c1a287b90f76346c25180490fca021c2f28002829700cca2987e70fda1fa490e88cb117a54440ce903d205a192c67f867b0b2a013c1dd94690e261c3c35f860d0815044624c81d30386213c2ac85710916125c0a590c723da067408883ad230e0afc8b583e682971264b22884f0aae122c24b82fb1faa42fc018814b072e057c1b793e724be16042728c9716aa1c4c0a6930485f7064c0e981c3109e15642b8865b207a0eb42fc838d01d20ac417d8376875b3004607850904023e5460343aba3d242ec81c91e71f6a1e24165918110be035c06c915105a6297206ec48b0932125c02280a901ba030e0d48850808f0f7c24b804709161264022884f0aaa530c06180dda36e46bc1fe8292808f0f8c1ef8497008a213c2aa94c3008e0374061909881bb011c1ef884f0aaa530c02280dd0186424a06ec7d707be213c2aa94c3008a030c245804707560f7c4278571075a133421e80dd211d030e49a83cb014e02a4061881887570f7c4278555298602a40029090808f0f7c42785550756011a06ec42b01b90eaea6180050151011e1ef8497091612641d5884f099a10f43eb857108f20f74023850d0525011e3eb819d234600dc06d81ff008a1784272948110c621e423d84a11c52011c6cd808b1036444a1eec3ad23620e3c0ff864b05263e2c8ce91ad01b657e42f087a90fce1fb43f287110e1a21cc46585910b2611f41ee88812056503c9d38cec88f31cbc8d291ab1f12469c23c82cb202911e60198717041e1fb4465867d0cf2153c80a919b085618642dc8c7c81bb1c5c32585e109ca52044319221119621e444c88c50cee11fc23c85150a36181435180dd03ce30e2266c3df0cc6119a1f1c3df07c6130ca12855528590eae1ef85890b420eac674801309825012265d1ef0a1a4102249cfb51e6e3efc2868fb8890f0a341188568890b3fb47e8825d207910662c1857b217d0ff684b850d23510fce380875c87d727343fa897287d30d2c1b9439d8596421a1cbd1830a1a421a197d10504ba461a194c9fd1b590386070832907fa08bc1cb432986ee400c07083d1200e402c2168fc706520cbc12e8fe507d20e72194c0e107ca40141bb9003200e402c216864520121654315857d07a23a5a070c3772006401c805842d1f8e038446487bf12f903861bb90032016401c2168fc706520fac4be884d0fe200ec0c7857d2b1e097415b90011fca1f7c0488e3309d20fcc1208427007a14442a980e11222134c03d831708da09ec37643f38a860fa42ee86510c56310a1f5c23d065d0ca61bb90031f8e00ec803900b085a0674292884d0fe209747f283291acd0fa613c828c878f48ac6c8439d9f8e4da4421921920123cac7ec80271be50cbe7958399065e40021bbd00b0876011440d83771fc903867e3822f1fb20a2c804818f0c56109422b803d0876400c63483d3200a017477980e1011e05ac899849301450e5e1f4900507e6400c1e8900b1fb240247e3852702610d4632289b0865f0cbc7f2837720150cbe1cb8351065e402a1a8c64520060f441ea90050b42530c1a8879512a61d746e992cd163207721a8d003201619141e88397006a14f4237842512fa400c2c2884d0fe20d44107432fa006149c19743978c8a0e5c7f2825d20150e5e36e85870fbe0fe433887f31f490cbe7e39003065e50521bbc25d1f8d0d467e3832f93460ca63588625056e077e1a38dcb0122159c0ef82b3105a005c29c429f853e0e3474a429f9e824abc793428787d626c2119d4c3000908ae0c786890d3223ca0dfc5ab19a9016e02d868d062606de0c7823680b7016c10d81be80b706dc189805b051a1cd49b88ecd0455016e0c7877b0e5a1cbc9b886f900b63ab4113830a8457524c89881c303a61884b2241d5844a299a0dfc36b261a35620dbc313090e212a0dacb1713d506460b98245124d05ee5f58cbf25ca49ac094416d836a05ec0b684d3161505b60c8816d17623b3c2678ba2836b06441938b0b261a134c5da416d832206d4193816d161506d60c881b515562ed20dac191036a2e8c2648b0b22e62a720dac191098a2ed4265949b161506469868bb709a22ed20c0c767030223b40ea86c712021cfc31841818ece234c47f863282db13244bb416385a6264209ac3b7069e1b6a092c3ad05c5018e60785ff181501860f7887a80a3134c26b84670986) (q (ReplayFast.packedGroup 6 0xbee4768652853b191c3c24287866e0fd2137c565210d09ae16282b91ff9014e13e8052838b356c49a81450c79069e0d08065023d069614e8b351025006600c826e801b0fe40e285870dba0bfc29d853d070a069425d82fb09a6126c25e8801017a27340a2800d259a015c0ee400d86a2168ca0f85870dba1914a8e8289015e071426981a5001a00be0d993f715910036a0f8645001a123424b8287038a11542c386dd0a760e141a885a32a3a0bec55b93e7084612ec29e849b10020fac01793ab067a0adc11d858f084a105426d84f1034e41fc840904f20b2420c1359068834f129c0d3916922de44bc88b8f1a89b741e4253915a85f712ec0e2853b283e0d442d186450b0e1b74a8e82ff091a00346e58289039a1a5c17d843709f512ee11d85870dba071429d83850c8a585c17f92df0a521bf46e584bb196106962c386dd0c8a507c1a8859f2a3a0bfc0d2823b1b9644c225dc1c506a21b7426985a305fe19140c785870626212c2b68e58834b0d442d186dd0c8a585c17f818f0b0e12ec72c93e3034a0cac0e592a725bd12ee0e286450dba585c2c384f105424db496f41c589b6123432282870dba126c0c785872a3a0bfc2368451038a074c25d95b70a3d136e21b800c86b700dc7e5414b816e0d6a006c6450bea0fe436e83510b0e167417f85a3001a11bc29d83850b02507c26d8ab7029516061fc800d05c6507a273d37109cd105620a8f40834f16140d3457d90321cba2b4c7c7110223b41dfc5072642013c1df44098b2210221dfc76b29f64e9c0be86a30aea51a42ca866f117622f490e87e50d42235c30883be87c30cec1b788c329910b262c483e11a4d0a7e189829f071a216c1648fcd07aa3f2a11bce7708d903be00f821b0d1a1de40c792b91b9208dc077910f08d9091e3db80de813b025404e8450822b11bc08a82468ab315647b78f708ab30f541ec91488aab24d42d2450d886e1142283c1eb1f32204a0cec1e50a0e4b0a0b3d3151076235441b8805107a21ac3da93070eea180428590ad17fe4bc406786350c1202c43609453243610ba03dc18f02ba05ac03e807b0ea625544f787dc80af17bc4c74041a18e08f40b383fb0aaa015c020818f2bf6023c2a8819d005a05bc286918682cf015c1fd855107f6015c01e8a7902ce05bc0c7808f033a461c016850d871a143202bc23d23de08e402b819d00ba47748c387ff0fde1efc0cf8d252399015e02b8059003a16fa2aac57f2b39153e1938c9e8a731424b3842bd8d2e1caa15dc62505760b1c15e41e39c9a2e320d8c19d029e3efa030c1e30f6e02cc05b83270d3e1a8c6d38839107a0184a628073110206c462d93a68a57208c5ff45298dba0d446a7859f0b3a0eda293c09112650d8e1b18ce702a1148616d8a608953063c29441b1910a1ed425481bb0362034228dd41b0675145e2ca859721d9145605781b924460a22289c64f11d5143606b8ded028e503a0dac1b51b7a2b243bb852289ff0364a0541a585c21fcc0d244f785be0b8424f439786660e5a073c33501cd13ce01a87c48857005421542d18eea0b42278c1bd18950a1e2d08286899b00ec2e541c1839a070223dc1cd08f5101e1c78406899722bc6c144a38d7a13fa24cc1a912910b764ce82dc89270fec49e447f856e1c820e0c1c111e911ee0e088f086130a84184443f93220c1402242bd857a0b247e243e7aa1648447f142bb833a0f9c15d862486ef0ddc23f41e783ce144c2ff89990e7a4a4a1bbc43f169e11ec1bb443f887e2dac23d8b67150e269c2dc84d116d110fe23d8b6708fe086c0b693151076235441c88ed03ca124c5a784d1097a2da45b085b910821114ab78b3910de3c545af873d0c0e2c6c55d836701924f0c21f8b48892711ec23f837788b20dda23dc47b08ff4c345b2447b88f62a1c05b801f0c722da223ec7b310760df223dc45d16bd11e69868c7688830244aa3442b804a02444b940a5858a02920ebc2c9058e3f520c8c38326220b420abc15703ad005e40488290321004e00b8013066a0cac0a2441580523dd421589d3082910ae15b81df1ed20afc5ca80e0882b10542538f76882b3ddc7bd842d1efd0ff600e801309e10b0e1ec80350afa1fe490c87bf11760e843008d18810b0b0c04243f58d1a08da1f9c6e107e61b5460941a5ac2e4b7a0cfc43b0005039600c92b30122067c0d289a5005a278413d80e487df099c5978da718490f8e4c983f687bf0a4c89682c5057641aa1eec05d0d150f2e236846f082a11420c4c18917250eb601d8a80875727644fa42b3804a2adc15943978bb22c7a0d3c57f22dd06860d081a703b90dde5b38a87260e2d7a1a2c03b1b1100de01c803729590c1e425833b01c10bfe2af855719d10bee94785b485a31dc43b58ce283372e3464f8073160505363be82748297108427984f9120904469fe83f681bb4ae41b9408d8dc61e12028c7031969000e1f784270005012615686670561011621c834b0de5000e0548003091608047ca4003808e125c24c848b0152064c001884f0aae15c41fa925f008a274c024805104ba449a028c05104ba4482024cf4b00923f42028c65b0909011624c80a900a259140228047011a214405381f703ea1aa46be4051909e155c92f8047092e126424580a901ba000c2ac83f5008a030c0a5805113a6074c1b781110ea2) (ReplayFast.packedGroup 6 0x1dfc0c786030d06317a16ad31f106a202437889030c062b4c5ed80b50edd0af6189805b070a4ab2030d3b106d204ec397403f99320af463c84d12aa20184649803f0a162eaa15ecadd09a2554422a9335190900fe2688c9f09a62d6401f821b1942287c51182a5097a3232152c1eb054a204a030c2bd19421bec66a8add19320af4650821b17560b545ac84bd191a327caa8806117fd0af616a8c99097a323456e84d105790b562698c98857b327c3b28b5903d2287c511803f2b860a9641c883f0ad1095e006824084a304b435383b90caa0bd2010c0211b0108de3e6861f18524e320bfc17f033e46420bfc5d7212a46cc0bf9165235908ae0f784f083f30bbc16a417f803642541498dbf058a457c11690e1059646d415b89d3232246b421683ad1086486443981f904d239c48cb8a6d233e05fc7c6804d043208542a482ef102e49448d341f99c6e02442808257051a1b6c696865081cb010c072417f84720e2c8af416b88c2008a061ce572c4d028e1fd8022811f048417682e906ca148203dc3fb0369008e0cf807b007a08bc32281b503aa063c0118137264e4af43a780c714c6163404783fd296606f41458caf0a5205fc4de85610185023e011807b031e08bc0da9327007a19140638a63026e1acc95e810d02d6023c05194eb0755008e0118049811e4eaa011c1d5036a008c1fe803d29660a2c024817f83ea063c23389110ebd012622b8426804706d40fa807b021a07e40ea806b045601241ef801f062a2ac40118266809301240bf81ac845706d40fa807b021a0b94176865f04561d3c9e28951039a06b2115c10d05da0b940da81f50456191c21c8cf3035901ee01e881b08ae01ea0fcc427007a07e4a5981b50fba023c145854c83f306d4086848f0a3101ee0da828b00f506d60868553003e08bc6f681d503f206d415b86b113da559a0dac01f04a201ac0ea83611bda08bc0fc82370516063c01e81b5122a1382128c1f900d607541b08ded045e007c11b82ed06c248f4212849709b508de1458267046e1384a718cb10562159cb1d41f9803e0a2c0ea806b05ca0f7c13381f9046f0c8c6ac83e7275d07e614583610a32446465841d588ca118c2aa415788c6000a089c14f01b22752086c657023218ec9d540e787ee129c3f686030f25037600a83ca807f0c34ab04021802a0c341464015802a08f400a82ff01ce087c9868313007e0434aac802103f2055c06e875705b10086073821f0626005417f803f021a09a4986955900420a84a6f81d5022603720abd30d0626039c00a82ff007e0434aac821f04b207e49e180dd03a633f2086c21f026e524452583090eae09649e1403f81ce087c1898015135a09a4186801d16560434a028236802b039c10f831304820c4c0738251007e087c1518269261a00840ab86152ab20374a6f82590029055e134802106c204341c9403f843e0a8c1208157007e524c18487cf0eae4f0c12c8a9f0b760d82128c0e70626087c15182690042094415282410c2a195a152c0e7043e0c4c12080e7043e094418982a304d24c3401086152ab203741ee86f90579005618980e704d2008400a82a501ba0f7434b9500854b087c1518241274200fc83a8ecc83f30c4c0738269021a26b410f82ff047a003412c82e700d20a942b8858903f10f76073821f06260374a6f8269021a008400a89ad061a35ec1ee8b5b150a2d645a38e4303de269c37886c312050f76186854f1af60c4c07394df0bfe0a4c0a7842b1732189c7348e7704b24a642af8f8f07ba0f32215c71f1dd50e6e5428b5916a2390c38f40dd84d2043401080dd04d2008418980e7002a087c181c5530481037618980e7061a0bfc00682e90542096449f82e905420c0c0e181f701ba524a181c21f05460c0ca4987470e9e1d5c88893c3039a0e6ca048cae8607072c0e988e506061d44a918caf07370284a3e410d8626039c010930d079600548e889ad043e0c3400e8361021a1d5c3a886271c2a1294a4985710396090413e858903f2548c657809f28f907e607382ef050a0814508803518420854a3d87f8821b039c10f842a802b087c1518137292207e43ab810d002a2494888410da9221d5c10f813706120a8c30a839b02190f2e6c084d31eb10e6e12c82ff04810e4e18980e7043e0a8c18694910eae26b403e83930c2a1f3c1e5430da61a0e6c186828b17c5148e08c848e87370e6c186840126710e6e186930d15b50c36269828b13563bac18684010a465562186ceeb03de0c3414589ab062611745cc86130c8a4c5c3d68809253a08442aa8240861b118c27084c3061a1174aac840101ce0c4c4d689ab0a463baa186c4c31dd6039c18989ad1356538c1088b9925ca597c40740e787362e745fa80e7061a02a21cdc99b073602dc7af8455261a26521cdc99b0b0210045ff40e7973a3f3c07384d31329039e1cd8b9d09a626540c78bf50b26163c0734593973a04643b5899b062602bc08d806b2645163e48889191e610e6e95a839b256a2eb22c0c4d3173915b60f78129261e48a20a9c15323ae0f648dd4565816a02dc5ee453798c24b945ec43ed87da157476341879bda061c3ee452985462e9c9cf43e38b060f8a28fd05712c513ee01a83a289e3236c31a44bb8c0214da211d30d17150fae4a78932870b046402d43498f9e0d221a8cd031072))))) (q (q (q (ReplayFast.packedGroup 6 0x267c15d8227177e4c3418a89ba83db0564322801f026e02a40518241043624d43bd828b055e1c8c6d6852f00a24894270845b093227f420e415982b21c8c3bd81370152086c0f68213126a0a2c3c3824508b6126425a83ce848b1e1c0d181a908ce1e5c00284470b85084e14580a90702505c11c864504263bfc00b42138152068c49a828b0472116c24c91330eaa190468589fd076d07b609b800282b304dc1168003026e191492280a90dee086c6ad8e470df6063c3bd858d133e30fc1f284670c464e5a09bc4610c8a115c145843b026e34b428081592bce07b4011824083db005c32281d184720d020accd2d05161914280937109ce1cbc00b818f03a208bc7088eac826f191421d8017026e49143ef818b1dfe1dec32281370876062c92286f7103e118c00f84572bce09040ac81ed093e58bc241848883db19143bd828b026e062c22b95e704820cd413a809f0352068c55c85f71351062e11c8022826f04dc21d8437002e1dec22b828b084a1c8c31f818b0702027c0d481a304a607b40e882038472028a0f6c61d157212e20e8c6451dfd062e39182af0c8a566400b877b05161c2c31580bd0f4e1a4c34b836d03161b3c4f3801b099a28840ce82bf041e3bfc3f58d71118e31520cec559228645041eb8f6c8317063c2a982392756144432e818a826f063c49641159a1a0c4c199801701122bfc767881315ea20e441e88350d721f1c3ec8829033a04541458136822b0ccc57f832b157a022458081152a0e115c3018ae6833b0cac55e831329462a8209bc77b155a0e043208acf08724f042e641158666138423380cd88c20ccc0508143019a115c21d823902861ae41958115035220640d18137051619043239509008904de35c851b0995045627086b9002e191414586410c8e10e48838340819b027c0fd866080f707dc0c2942880a304dc0518f78802f0a2c00b801f0c56074423184d3019a01ec0288b5a80f7074422e801f061a089441f88390f8e220447680170a62134c10d807b0aca18e2066c01704c2074203dc01f061a18ac4958adf150a2b840f582450405005e00f830d00f6089441e88a9002e02a41b6892108ae118c3e684010cd60a9454d819d15b101ee00b801f061a1914315817f00f632c411c801b045a28441498285006207b405dc5790ae6425a03dc01f061a089441b8805106a2024322817f002e090c28080bb04ca097c2b980cd154e2f4c56a84571a5a01ea066c243003e0c341128835101220f43da864502fe18ac0f78115016a03341098270822b140400f830d022a159422e845717c62f6c7528d2d11f1045600f8be50ee20c344ef40bb8486007c1868225106a2024322817f002e18ac011907904823dd42bc8033042202ec5538be517961dc44ef951f2c361404057856513a2117422b845107be0454182943c817709c413980b501761644a3542259a060df40f78ade842700cc0f6ceb3196a051c7884017802e007c18681ed08ba1dac14594a10cd507b600b801f061a07b42318a450516007c18680170ed615944ef41ed803e0c343b5837f106a202441e8871051607b42b2936e83db2b4c56a8aa7185648ccac183ff15b21f345654017803e0c34112845d051609841368463054a2b4c56f8ad5154e2a6c3b880bf03da142c41a8ad9002e084c1b38aca854b07bc2b2847d01a109b6145801f15c2328c7908be684c30a2c22e801f061a086c5708ca30aca01fa112c28b03a3007c200830d0cd6007c18694a0836b4214a0a916c80f72b4c3018ae080a300fc028828b00f606d448c81d0836b30ec18d8b8480f7134401f81eb263e20f43da807b036a2b7c48c8c191936117464341b583d64c7c41b880500a201ec30181ff007e0c3441a8809107a1ed441c88ed11021f1c41f876b028e06d422e81f7051612f459b8d3106f2089407a880117be09161df838f27b506d603d81eb263e20f4454847518821a940da420395ae12f456d41ff83fe080c13041b580f607ac98f883d115211d441b8603007e0c343ea8805107223b441088810f8e20fc41a876b0e16119c50b8a1b192231041df92791916099410892d304861ba473483b91a8e09b447c407b807e0c340da405183d64c7c41a8809028e00fc03d830d00a20a9415b832b0516028c16a860315a62f6c76380b5048a13aa16ac6f10c8a4c7c41a876b12063dfc8c28575210e514c3f488bd0b8216f435f8408854b1bc498f8835101220f43da82a50c060b5448142a588f211741458c712b062f6a028c03f028e07ac03d830d00a2180c0daca05140e31ec1528c73097a11e2028c03f028e07ac03d830d263e20d4404883d0f6a01444818d4705b206d419582d585160b5216cc30d0422087c116916105aa0d9462f85370a1e117463342d5844a19d4760422595664fac5e54051828e07ac03d82250dde1ba439d803f028e07ac03d830d05de191498f8837119a06d416a870f00a2123443d92c7192901468f7804121e601447df42d5807e19142ad90f123d608e47dc8419196906d632281b50481089601f830d044a0b54387822d23050b561169186844b0894374803f061a08b401f8645036a3dfc84382d509c21ae408a42d5a30a1e0c22e84970f4e45bc4df917680f700fc322877f05160ccc357807b1a9a19b47638211044e0b5416c89030dd219043ac42d9807e) (ReplayFast.packedGroup 6 0x11455e8b01035a13643b5837f15fe20e433a82cc835b13640d68abd16022bfc33a82bc835b06b458082fb15fe0ce414b42fb835a2af458086750eca458c1bf8839059b23b419882fa835b0b340d6800d0146136432883239962150c12041ad859a2c043b5837f106e233419c866d160206b455085cf15ee0cc470f88e88633067c84541ad83ea04640d68183066223a2166c66d16020b343b5837f09b220e4476833115fe0bee3298ac6859b13643368b0115fe0af63b2837506fe014441c82fb158d098626c8f3483032af41908181028e2c0455e93c9106a202441c881d06de0dd4044866d0dbe2bfc19d817d06462bd4147834b25a60b3457b86ef065e240a0c0cb01157a4f2441a880903022bf4130860315ce0034051828b04822ab410892e50dda2bba130c18115fa2af4580866d001a4f244c480a3106a1ba4377880915ee0dc42488ec729aa084456d845b15de4b941458aac830318ac15e8181151e2bfc58085ff1a622af20c0cb0115fa17fc15e818115fe09848c285b909ae2b6a130c2bd1e7d06063288aff16022af433685b10b0e0604618832506322a3c1308ac6857b0af457e4237ac3608da197c5ff0c06097457e8ae70516115c5568bd315dd0c8e5478aff045a05f4a648af4857b1a3458085ff157a19b426c8a8f064238f20c4cdf1031109c6145943c839f206405e41978c1a55ba0bcc1ef154105c639a82bc82c70d14266835a810302a40408061043603b401b828d045a11ac05cc3e51ced02060768037051a020417086df06de1944267848d27ce497c1f282e308d5020607684cf000608ec2c680ed006e0a3411680a90346006c04683e50172073c88780c91cee114404087df0be20d9413887ae82c34ee428a411185de342a076c037051a02a423784690c4e443c06487df103203b40b0853b087103b60548037051a11a40648819221e189c237822d034639dc1b287df0a761ebc1808526806f08ec6ad8935047202a40d1801b0352064c14586470c82067cacc803708ba11948998017101a1b3c510811105c203b40bc819c822328840a989e703261e3c1658ebd0222067432482d314aa230c0b14037833e007c323828b047608e4054801b0352064c01b8197002e119c0b883178346113c40c8755224905c6acc86cf14421e3c1658ebd1d0a06741a38170832f067c0cb8037833e007c14580450c5608b411d823900360c4c1708651091a0dbc6b893e7062e0f441f2845b0646566477384850a2e16f401b88c10f7e0e8c35b43238a0a261218bc2e1003e011432880a9051635c46a7819f047608e400b82331dfd0c36049841f0ca2499a0d3ca83260e2d2a0c7c18f034d0a1e0c782868613063c1fa4305831e0fca16cc18f0bd90b560c785da857b063c2d742af831e30fa152c18f062d0a460c78442850b063c7d74273831e267a08fc18f023d09c60c783c084df063c72c426d831e3ab2135c18f149d09860c78b3084b7063c2e34255831e2472122c18f122102b60c780ac842f063c4724213831e22da016c18f005907b60c7856e82b30b2c1f141319b9617ac609411d865e4222073c12d0f150396504826b04dd009e7c78f4301ce047415b80270152356c072829305960afc7c88f6b027651543288183035a14f465b8a11012258ea072c027126a0394508410b8bfe00fa013cf4308763e0c01d8f8f086e3e1c2f08f8b023a0adc09880e7042605fc08582091f22056400d8293014a2764b2282bf08063dd47b588430cbe04ec4fa8a11243219440fa853d1b96376427080cd0552009a0accf8f086e3e1c2f08f4308763e0c01d8f8b021608247c88213084a047415b817f0036273414980a5091a0afc2018f751f123dac421822d09ca559c90c92211eaa103c177800b213d042e109843b1f0610dc7c38f8b023a0adc7a1817f0c56042c00d89cd0526029416582bf08063dd47c88f6b10864864013410b842605fc21d8f83086e3e1c7c58425023a3e3c7a1819300360a4c0528403109217fc085411d83da05640988f8f015211bc10d811d123d07b67a184250876129c7c141598c5604c401f811d9422084c0f68f8f1e86274c5368f831f0e10a42534027842605fc08e95671eaa0bbc2cb8027042d04c600d83d107ca3e140cf8f831f1e3d0c109817f1f1610b40ac8131048a3dd2073c0e7044f006c14940e79e86284471b89d31f06089c7c786df0dae1b8c3cf8f9118260b2c07383551ed509161168f54844f007c50884f504270fe410983f11f05084e7c7800d1f22084c7a186e51eea3e2c163916484271914109823b1ee9084e7a183f11f06161401d800d1f220b1c6b387ef0f7e084c2d08ce91f1e089c69d94e51f0d084e7a183f11f0600347c882c71ace1f9c90c82131f0a2fb41188f5484270c4c006961705de11fc1094227884a48ea109cf4307e23e0c6b387ef0f7e3e3c1d68f8a807f005c01f41ed9f0a067c12d415985260b148b2819f1f0505063018d40826f411c8318f3d09e64172022c0451a5a1bec09b84e724be1bf4397877b0e6a063c322828b04aa050411c822d02b2162c14885ae82b31914315820514220a1427184f302fd050609b80450152139c69686fd0516095405182bd1961011609b800302b2191400f81370152028c120836b0436356c723877b031e07b492292b91b92163437d8141008a)) (q (ReplayFast.packedGroup 6 0x5fc3228113000a028c7dd80330006043c14580671d8e028404f8193230a10940d581a3035247ac820879b01a60b140a7802d2252035c045940b01fe15143dc922110e6103440b843d23ce03ac2544113800a000c322857f02fe045c12e81130326028c04f80a10356068c0d48ec705161e6c01680d701a604dc88140d38142027c2a1855f040e115c06941379ece3fbc0a7940a8227000c002816b0006109408b825d0c8a001408991030882129c8b641138c8a000c212800502fe045c022813702260dcc1ba828b1d8e02f412e817b21ee0a841f486471b5905ee1b98441068e129c8a14137943211042538f9a822719140018425022e09742bf811300363fbc22084a72049045e3228005022e0b1c15c82c5056e05fc12e813721ee3fbc89581bd25b904de5ca81df1ff5045e15b817f04ba440c0ef8b951bf9043e322817f0c8a043c8f184370005043e00184370afe0014322917d04ba447c1458045282e2e545138d71067a0d1c819855f1b66453444887e710220a6417782f121de0ef40d485fa800b000c21d800480cf17742f394ee800b08e4315800308c200fc00f864500ce430c0028045084a279c25382b7003628b4165817f23de0dd46a7823280cf00143228045000610943158067045a08e41458f4d006a057c08b836f217a0e944219221021e35c409b85e30412431424690b9126210dc858410f8c56177430b8705021e0824862415f8c8a05fa08bc2b7006a0b8416990c520e619340fe90bc80cf001400184250c8a09740bf801b022e3fbc1458feb00cd045e0028003084a3fac322817f00360974002803b008a000c212828b00ce0dbc1ba8ee7032645944be82cb1b722134895834b0f82123489180db0202051c68582fd0339019e3ef8091003600140228003084a19146b8954304a60d1c0878e7f094d001602286452392428412e817f223608e41458e3700361f7ca0b8f9b1ae2409419e83472286036403391cb05c2043a001c645000a000a087c6db0ca1019e35a82c11a2100ae5548bd315c50016040817e80071914315800501463b1c015803f00ce000c8e489e716520eca033c02b01463b1c0028645021e58740e3402b88b600141f681c6800b028c145817b07a23b1c0018645000a1e0c22e95e71dfe05fc49a850102be0ca4293400582f60f44233861b0c8a1174145817b0006045c1bb80051dfe00ac04e83210152094c0bf8365177d00161bb83d11d8e09c403385ad079a1ae40a1819d015218f40028501052632c40a78a18822f0a2c0bd811702cb186c322800313ce1b3c05481190236114412e961b02c9045e0bd83d1022d05ee763828b008a02a400b845b0422000c3228465003e05ec3b8832f036a528415b852b03010cbe197832700a20dda0bdc17b19510cbe26b8b62838f18ac0e3803f01460a2c322800313ce043cb0d8efe838f191405182410516000c0e3845b1ab63d94933819d0ace137c0af817e838f071c08783b285f30c9c0f5956d05f21e3456a42f9864e07acab6883d0fb220e44409173065e32241a2821b174a4fdc0dc819901ea03f417c81670d2e31c411484bd093e54a463f4345a936320a197c3230bfe45cc5078a0b064e07acab6883b11aa20dc4668775037613c4abf95d70a3e16dc3378cd70baa1f9ca299304864b25946404323864e07ac1d742fb86362b1438f8c3c85570b2c070426f83da0aac137415d82ba26f20d6c6a3187206ec0d64287850e0f4417d431789aa0a1c17dc7790d1a096e0778274837f1a343bc872704b606fa17ccc03156656545cb41b188e21d8a020c041036105be0b78466859b26d418c40ab903602aa15ec3270a0d0a960208fbe82f705ec574420b8b8a0bb209ac6d3026907d6322848683cb082c21c416f83aa22520afc4990151015e02b815f07a203bc076823b02de0cd426981f5023211bc236843b086e0e44198822d051a0f0c1718ac1062e36fc149802707b233ea0afc3d100ae03bc07683350626134c13387a11f79015e1e880ed09a611bc116833109a60f4407684d90f0a0284076828d02be134c23683c30192189c3aa88bf054a0d5c02b8e77078a159c417419d8c8e1b2a076c645066a079408c81f5066218ac01f80ed048a20643308193028e115c21d95990c8e1904101828b2a122ae44c88a210d9e067415f84fe83cb04644ec9645137a04640bf80bb2c8a27640f2802683e7242c17c828883cb0464149862b03ea064c0a3803f06620f64289819f19f6422c27f9136835b59249a3417983ca07cc0bc41159476077204cc099129903365568af727822b3a01bcabd035a2a3c0228b01019a060408a8ae70c0600dc3b593c91072208419984c1158e314457a938f051e0de407a8fa2806f2c045738603157a2bfc33a8037236d04560668181074e045400f8afe822b06b454786bd0302045419d4181957a011458080cd052e06b4a4b80e10576077c778811d0e2e0e72066c0cd008a2c0455e81ad151e4f2441a88090dbe01140d68a8f03022c048b0832f20f1033602281ad151e06043368b0115fe194415e82cd02fa2bd406680a3001a0c8a066cabd151e4f2441b88cd06760a2c0668d7115ce3b2429c8af6859b06b402282bd0112194457f8a8f030219b45808acf11d2372c3788cb102fa050457a80cd15cd0af65478181157a2a8466d849c835b) (q (ReplayFast.packedGroup 6 0x117c269877d043628ec25e861d13520f2437e898c855b1df42e98dc9093e1964794420784360dbc00d961083b72d1462e40c789ae080410d8437019a51d40c0844b2786081c0638d5b126a4a6c167836b10320ab425b83b703b50b3e02d8201196106fe2ec81bf0d1a1de41f294b9055d0806030929883b74ec494c820114f246e410d819307a202840669475089606041038e6927860aec108831704ce4c345fb831506ba03840ed8edc84a324fc0c04217842e2062028c68700a1091e2d08233017a501a10fc63f0d75042e169944881f3015c29140df952a17fc0b740db8216001a057c1b31b7a2c1c9348ac880e303f43ba8d94802302cc0008472800f4c3464e800709a62d72003c007028e4c3464e84d11af5001e0038ae1007e1dd42a34007800e2b840368a2b145200fc3ba87c3107222044768071056e004465180af191e05f415e80df27b653ec3259595059d02be98684bd193901c601f80070c1e2b843e1883510124a7441c8821251a1dd40f48a2b145209dcacf85730b2e178c05786bd00e209449c240af807e2b840038c0f261a32745158a291946091c25e8c8e800f4c3464e800709a2328a008d30d09a23272003cae1007e1f0c41c877517ce01b403781e9261a32745158a291f5216cc0038baf03ee01ac06d8c0f0f92311410f89df015e06ec42c837901f20042057c03f0eea2b844ef9307015e32241dd8e69057a242464740db95c200fc3e18839104222043ba8be700da01bc5158a29056e0c841bc8d1b01b2036c3d293db188a0dec647406b8162277a003c03f0b6e16c457087c3107223b44108be700da01ac18e82b706425654644862701920ca462286a50ca60bd493c9597000e3ada194c32b0eb64f0a190c127025a04bc6228c8f0d720cfa18ecae1007e1f0c41e87d910721f1ca518c0e82e71f640b98198861314c405f402f864e04bc0be93db25b60352001c003005d0bc600183b48363000c0d842eb800658da168c0030f950b06001839a811b000c04641e38006078a0c8c00303210a8600183ee8533000c168428d800632f20cdc0030335018e00180628517000c4bf4271800627da130c00312d5094e001947c846f000c854422180061cc2104c0030441081e001910e8407000cb0b41fd80063e920d9c0030365075e001899683ab000cac241c78006314a0dac003293106760018ea68317000c314418180060a320bdc00308d905be0018a9082d7000c66641658006331a0afc00316e1055e0018b8c826f000c669413380062f02094c003170d045e0018afc822b000c55f411380062cba087c003185d03fe0018b4081db000c58140eb80062e02073c00319b9034e0018468819b000c23540bf800611ba05ac003171d028e0018ce280cf1a5c1754051815a17cc0f6404783ee4e42022c925126500de1c681d7218d00ae3aa8114803f0bf43564017a6da0d9c13a40038056119400b81d508c6000c0f780670516134c01b87ad0f66202441d812906fa0e0c189801f0e6e4e24763403783de033c06893eb00e602dc58e401f803e01145f8917301a500ae00180670516011400f930d1046553c5ff40038056000c23180a8800700ac986806705162bbc5568aa1017e011c5e98243008a2c04904883d10e201441898239006e000c19a832b18922a3c56380e715ed0146986806715de0a2c556802b008e4b9410882031d8d011e5508179101220d4904838306fa2c043b8831306122bfa015d30d00ce0a2c015838104362b3c5778aad2b7a560c1ff880b26be20ac066402b8516014441e883510e2202402380a308c600ac5758aaf246630acac18afb07fe284c56840a3808e080c028883d10e2000c41a8809261a0a2c556958325ca2b3c10883651d8e0c4c01b402b8406014441e8871000620d44048067051619142328463002e028c0ab89e71dfe180c121802a8147019caf380811d8d011e1018051107a21c4001930d00ce0a2c3228af315de119423184d3002e2b8c544860303d64d9457682370102067c0b78efe80074c3403380030c8a18ac01380a3016a4d3c5798aef08ca118c00b804715c502d63158003004e028c986828b0c8a2ab4557846508c6005c55480478c0646640238bd480a3019c98680ed051602d40288b0109a62a5434f80ea80a3080c98686410c8e1dac98f837f03d60c4c763821125ca203c43880ff011204647bc805104c204cc5218abd04161a4457f40ff88ca134c00b967d097a2a2a076caf315de4c7c26981eb151102d65568aaf09a64c7c0f58a7c81471e64627831880cf019c22d801708ba0a2c051930d01da01145f78bc5016a007c670917300fe2e2c189831d00a23162076d30d00ce11740228b0081d7011400f8b0481a70c4c022801f01522fc4590831d00a22f5a051c457032602a2033c45b002e115c22e828b00ce1dac051808906ee4c7c41e88a90f6a52d4573838917d1028e22b845b014603b405440a38146115c22d801705163b1c0b2827100a202a2051c45b0315019e0cf845b002e180c0c584570c8a279c2278067011702a449a8081103212d452840678c8a116c00b818b17a9008e21b87cc800b0dd401340038006118400184570c5600fc0338005000619140118ec72bce10ec3674023800a008a033c06702be01141ba82b70226000c21286450876129c8e440678c8a) (ReplayFast.packedGroup 6 0x2cec0f7936f263e01ac44e86a506860a54008411587a201ec212876d0c02037c0c9916102e20dbc72382b701c244e40598bfe8227180406f8b8b03de0bcc2788b750b721164003407b819a037c03d8113021e04545c587752b86016c077836b06d21a3441a813903920e5c5a6882916fe4e6c59f4115819a044c268810e8227037c06686010ece04545c481ef26de4c7c4d393052b4206ec41c883d0af21cfc44087b5097a033c5bd800102250456268876701be033430080892b424dbc98f89a7260a1cfc0dd8839107a15e444087b5019e13040008b790227241c255407b8c02037c0668425030201ec0318113126a045426881ef26ca2e0cb088207130e047a08ac76701be25e44bd8089017e56844d3930507a21cf43058609041a4e14339890282270334089407b819a01ec089c10f15f213445c5410f9722005c5c4407b8c02033406f810f171207bc9b2807b1705043e21284d109aa02fa066c1810a6210940668425021e12fc184410f9c72037c0f8810f12322df402d811301de2d4c10e8b7a822725c430080df17f238e40f8877307a207245bb85031b8612ec90985352cae228445181b9016202cc000873d0c161824444886909de13b421985770349043e06f84250612043c43f88a12ba9043e06f86011c720f44089850f022a0ffc063812509aa2e44aea88a3114e21a4087842e824b037c0f881ad09aa2e4208ac0c90c4e14c42128220822718045fc81f10ee64b8425d92130a6a595c45181bb016202cc000873f0c161824402886903fe10cc2188577034a0ffc09284ac821f07c43b987b311aa03440678635000216dc4ee40df82de044c08a845515121834087801701be29ecad041158152043e0898115002e2a54087806302de134454993af12c648dc2fe883b06ee235422f8a85032e11545444115802e2a540b7811506ee17f408784d1275e415a08ac017152a1ba43778a8d26262a240b792d309a2117c5458a93088a2a12087c10f02274c34547410f822a1344189811315120604087816f15262b244d68a8b088a117c542411582de044c544860d0ac6037c998411388aa043e089810f002e2a540b783770c020484b0891af0a122a32089c10f002e2a541b28a830de206040b7876703ee0ddc30084d11526356c0898509151a12f40c28a8b126a1a8c20586070c1a2a2422c80c9150a07742dc81450c6a13c49e188cf035e4c62089c4d11526005c54a86f102de1c7437589010c1a23545448e2508b216e4542410f86ee2a3c087836b12322a52087c10f15762a52087c37712322a3a031c10f099e018c0a6826680c7043c269811500c6044c60180b70d7a360403f41138226062c08a85b9134d062e03181150226043c00b8007184645cc2228b330992309a031c115021e005c031800722e6134c59940638226018c2dc810f022a044c0f784f1002e08a41384063821e134c0898775022a570c41d88d500c623f45e540638316043c00b862700c62ff4378810f164a1af46c081130eea0454ae188351052005c1b7832322c208b428a418b821e2c9435e8d81136e26e40898775022a570c41b88cd100a07bc00b833d0436018c4d3806b2b42575c2db85b30c1219bc3f1818b0a8d086e3ba93388227045401f814d0436044c03982a1097a043a114c455021d086e269810e829b13440874115821e1344087814d04ce045410d91a11565086e267810e839b0fec11784e10472538a0e4c0c726bd069623b93730821062e40187f10496514c131410fa61a06940878c3302720c4c0c58b2d062e0c5411b801c834b043c61981390626062c596818115f20c549b89490821f04e4189818b165a2af40f7810f0eea269c2ff931f2b4220dc39e88cd0e321b0c26c8266827307240878abd045a04e40c081ef0f86567c41b860d100a307c0ccce690486099209ccabd021e06643178601182a04e44ef80b7043506660878601182a04e40878abd08a6491c60f41398272043c44e8abc827330240e4810f157a01cc596833106722fdc13380570d4a1db42dc81ef0f862e6c7c08277034a20e441e88350e7a181c307857b10421f644148bd117fe269c11681b9037614540cc813925f1072655e810f03162cb40e4826722f2135c60441c983161364596418b957a043c0a382291aca1f0c41c88210eea01ac5fb812d030209a40e6818b00da01bc4e283790392095693c87a51f52165c3ce4229839a08dc88a421b88a6307a0e6cabd03d230248b9807304ce0a1c6199541263d062e0878abd03d24dfc0678abc82e30fec20a414d89a629fa091c281031502b66f9804d1471007695e9327037a4ae200bc4cf002e1a4c3be821b001a060412a853d097a048c034801d075205c411180ac803b1a143468723037a0edc1b181cd0039048e00b86970302095434984d30efa086c13d81230e460db44fc824f03ba09ac05e89cd0289048e1d4936d0df2372a00ec52d231d005e00b84cf01a612f429e877d0e4e1be46e492b9103e1cbc10d84d3030209d40918e23274a0fac171801d06c20cac52841238cca09844778420802f086c4e68229055a048c397814d04360b3c114877d0e4e005c2c682af0df2372c139822f0361048e1188122829b086c16f814c8247086c22f877d09a20bfc6e4814d002e048c6e58973283d0b3e22f8455059e007449442cf88aa)))) (q (q (ReplayFast.packedGroup 6 0x3ed2059c583030209a4014886d0fce48640598fdf029e05d467240b3809a041418d8214814f00dc0148f4f20a6421c7ea804d029e44e2052c0ef0232029409080db210e17242e880291abe425cb3581d706de51240e981f504dd029600680ef000e036c090806303560a5c16391b681173a1c02880290482022c0ec8e8709b200a4181408b830203bc06d802900c60434072808b2892010a045d09722c20b1414940518092014201bc037210e0aac8c3405f830209a42cb924a80a33a1c014805104820cdc0c0826905ba00260148af902fe009c06d909721c60e1c0048df280a300fc2d8800d047606dc06d817909e1010e734817a8053060413f822f046e082414580a5008600a46ad80a91032014411084dd098a0512028c08b05c6034a014c0a5014e060413f805f044609e41178237041208b4145819f001a010c01480b300a2297c0618eff14a2579c25994c308aa0edc17589390986038a061c181007e030c065817b0cca0b8c25983b7000e0e540f38108819700fc00b845501b6001c06587db15b1032e01f81ef08360c92061c03f15364c1c986823e81670034acc81810036064c40c8233091a09141718eff02f600fc00b80db0582039417d80b2805310940cf80a500360604111827904fe08dc104822d0516029c02183d1005201440c98819005a091422f845301ae04f406187250d1a087c1db40c381120dbc15b8181019a030c56487490366106c0ed40c381c20e7c76e402987a2109405280a7030209fc02f819f003608bc0b18279046e08b400680430196064c40c836507ca091422f806301ca0334183884b00523aac76e898b1de2030c0279363138e210c42485ff0c5e487444c851d0296235a065c18104f20294053827f00be297c1e88425033e006c1178163046e0824116828b001a010c22f8453019603ac15b836701fe135c0c080d11dce1adc05785950c5903fe0148eab1dba3bc42ca89c7282a3c24226907f210e1ff43b8930700d60f1a075c3750e4a1c8c31f869305a9032e1f28a5f1316032c0a882f113e1032e1f2898b07a2060415b836709ae032c068c4a3019a2ef2065c6b7282a429a02fc2db00bd01461b9836d0d2a0142052c22d014902d617283df00c502960cf80a7001a010c0c0828b045e1a0413c80b5068202942698220814b029c0cf822f030209e405a8425028e2844658800d2b32081411b80430d8a239c0278843109a48843f880a5211a032c7be40a59ace0ae4052920112ad032e21e855c816b060413c80a7001a08bc34082370516067c0218a11016a081401a8cb10442032cb218425001a5664102818109360a4c91d884d019a212c5a18dbd0d2e040c0ed8195111503360da84c109aa1992065c14f044d02d6117818104f228446588237033e010c05a8001029e0a4c0e284e3098e2d8a05ac017030209e41178237033e029c006842508aa117caf38eff1abe036c15b88aa814f08b405380b180360062016c0a1013e00b2053c01b030209e41118237051608c41168043033e025c530858d012e0d2c2f98668812f0ba415d80628127135c008405f837a08dc1ba81a919b1010e21b80a9008617a42d384490245010e021809704fe017c22580ca8087010c117822d016200344b38093103208dc0d880a70e9e1d14391882505b21c1c34c836e8167038484395112301029e00681b1014e1c9427481fc814f18fc21c86d10761010e117822d12ce28446588093014e02a40218293029e148c00040b1812657f46ad80a7124251d40588043010206a40d18181046e08c434080b30e8a02d4031880105d203c44a884fd03c102d615b82bb056245fc0f040b38416018c21f82ba8163024c0538043045a006203dc17b082602fa000c00106ed01de31380c90a1901261fd80488043188c0bd40198d620bb40314011803200041bb845502be037c00b80b5016e13440ab876517fd0006000801100334c340944011884a02a40fb800109a2055c00b80b50c06037c0c081ef263e4d9441c883d106e03ac41087b5100a061460c826502be090c31380c91cd24f0c25e81dd0422071c0ea82f701fd000621280a90c0201ec008833d030209a43b680df2b8620ec46a86370c6a18242dc81ef107a20dc3da8805019e034400080b1016601dc3d187d104960992008c07b0eda180406f80cd0022005c02d897912f602245a6806b113a1f0cacf8f8113be000441a85b90b6e02cc03b847310521e8c0bb8cd6802301ec06f80cd022600445a681a7134e16e422c8b468023033403d81130eda180406f86f1002225e44bd808908364dbc98f89a7260a258c9b295a1120602c441e85b30b7216dca2c86090cde21ac21788b110c21042008c0cd00f610940898601002208dc00c825303021af473484590486008413285b9100a23447124019802208dc066807b0302044c37886bd0c02037c00c862708b2047c112816126dd0066212860103ee033403d811301a60454195806306de19d48db893500360c3400c84e28023033403d818102261bc43008011024a047c3b6860101be25744b081ef146e269c98295a1113a05042d985b728a6182433793d8823f047c06f41258d7a037c4258015023f16e411540118c0201ec08f86bd002211643a4401187a2180403d80cd0226047c22c8010823f1c7c06f40118de21db406f896912da) (ReplayFast.packedGroup 6 0x11541e4401d81b638e445540158122001435e82590abe159c00a801d097a1aec29d8130803b001435e8009004a005419d819f003634e400286bd0012009400a833b012209642f7856704fa00a434b829d03ca00da00ac09104b2159c2ab819f04f60024012801b000a1af4014832b002a005c270851b1212050c0fd813b0af9005603180050d7a1a6cb1a817f004e318c1ec80da8013043413d8015030e002411c80b506aa00f4af880ab002a002411c80b506a6006400e804100ee518c24684f880830b8c249817a802b002400e823904f6001435e82590ace043405a80150fba37b415a81cd2c1e144200ac1cb2532002400e823904f6001435e8029016a006423d81c1092e58c418791892b32123427c95a901a6064c21282b709b6010400a400984f614440ae8552800b002426880048013002426c800480130014004804b060a010a025c1810c4e05ea004c009000a00a402583370605012e0c08009000a00a4028804b04820d8404e827d274a014c274809680a70024002944901de50e2025c04b03010146a4b8008809701940028009030209f4025834f0f3d012e0028009030209f409a877904b5010e128817a806f39dc0bd40258052090200ec0950131002602880290012095c05840098302067c002800904761b7c37186d7066e0ccc1a080530096018a002c0290302016401b800500e60074012827b04ae3edc02a8019264e07040ad4025802e019200ec005002e0604014804300e6016401b8005002e01ec0148257012e090410182ff030209f41a38259004a0acc00e8d2a813b01940c0407b830200a412082ff00ca09ec58c815a80e706040048059000a005c11d8065006e0cd402b8331008a00e2032c0290085011619a818104f627e43aa403980c601140134005806e016400480390476015c198833500c600141ba804582fe0f640b48293059a0b2c0cf89cd1cfa334467d4039807200dc0c08029008a003426980b106e601941a3804280cb15ac1ba405585ce47dc0314045805201641204039806e01647bc84d3048a02fa01bc0090072066c02280c3006e0604134802921c6013402a817f001a08ec84b91b722c221b43f39219042a086417785992b8e2b2202ac037001200e40cd8045018601642d8819f17a9011602a8009002e00e40cd8037030200a403280c90e5e1a5c3429371008a0c4c02d884b03f620b41854045802e1c2c02280732942043a02ac01709c2002401c819b006e060401480651cd2093c397800d0c4609b201cc03700b2009a01bc055014a015404e8181006e01641348009005201ec7d38f5b1ce248643f380d3053200e453d8375056e10ec9828d671f3900e60148f5b030209a47d38e710ff21efc21281ab08763cdc7ce89e70072149400682a480f701ec05380ed0ada028a053c5ff2b822c1203dc16b0bfe333a02ac09d006e01640c08269001200a421e8627019239a473b8451068e01ec25094c900aa029c22a8435082602cc1b28367177a02bc7bd823b02a502ce28d884b0829029e05f8017051901560148fa71eb601542cd894480f706040148e69006e090c31380c908a202cc209807b0002005c0f580a6816700a47348627019211448de84e0813b00240cd8065013a01cc0008455261a2e2204ec1810052002401b819b00ca39a473b834d0c4e02749d280c908a2016406f81eb261a2bfc00b91bd018613c4a2089e480cb019406f8af103d64c44306883d2b4222a40618d09002e2bfa032c0732b822dca022d4a115fd00de0cf8181019a09ec059823b00b2002406884e1002e00dc0e581c300ca530c02282e106561f82022c06306ea0dbc6a79449140209340c7403789c20604066827b006e4e940228747039e2292068c181019a09ec13e80b3095e12d425984bd01a20edc27b849f20b60684a1c40d1830209f4014829d09ee0f8201bc017049a00dc4924045802e07f429e8044819b060403480cb805239a425e817a818717fc0f18073160902ce02c8181005209040598029172a152c7348bb281670164014824104ae0b24123849e814f11541468265100e0642052c01702f5000e0018ac9016e1d2202cc0590091022e269817a80fb254404b405980b201e603e818100bb134c0bd80bf0c4e03242868245135d01662a9805180a2012407c800880a3060411c810d003202d42a880bd032624d402e8077084a031402c865f047a00240cf9599033a12344fa82b7008305fc1499027063254448c64009801213440c08009002e036c01f802915be07bc0c8871f106e321c4028198806f07dc1b9400980523a1c02880ef01b600dc11d823900123d3c82990c300be1b7c4fd40099d0e01440778037066e08e411d806301b60834004801b008100267438037066e018c1068051047203bc11d818104d2002419980db057e0b2c03c808b00be1b7c152408b80521b7c879407986de06048aa91ef2892347c66886db03520a0ca74404180523cdc820805f1fbd00de743805101de060413480db032600a4045800d047a029401b80970032018c1b280a70082105486c80e1230e01340ac83f723021f9c0fc80f0808301440c98e8701de036c045800d047a029401b80a7030209a401480b3054a43cc020804d020a150403c40b380a2064c74380ef01b6022c006823d014a00dc05380b31e6e272c0ac8f9d0916)) (q (ReplayFast.packedGroup 6 0x6c0408163084a0e8442183e52432001a00ac595006a0f44212948d002a177a009c01301bd000e0018180801b4c340c08003018e42d400b8029033e06fc00c800d0302024c0014019828e004c986805b0012039c0b28015816e01fa004c01d00c2004c986801507b620dc4028181000600a400c8e690012090c13286010022114c0b6401d83020074009930d002a1dd4001854700d601bc036801903924c1c1ed8835105220e441088810eea06041348029148228f46648c6b19863ea492c932b0b6616dc1478249005e3304a648c4d025a09541bc401980264c3400a9307177601c400c8062803b000c01480b880330adc009930d002a1dd45ff81bb06f203d498383db107222040c0800302ce00440048cc9194e12fc34b8cc12a524f7a00ac775028e022401483131bc20c9c6de805b1b8e2f0c6379315290e20f40a78172802706040018013022e1354a4d80ec80274c340c08003028e02241e889410eea135425f8aff15ea0c9c0978d05057a05f41ed80d5009e20e441e803100ea220447688710f464f6ca7d864b0aea101a008c00102f2060400183d104d20c4c009801106fa1dd403884d5097e20e40318aff15ea1f1c476832b025e369c4ba94fb158e03eca42835c8027051c1e884d5097e039c09b8da702fa1edc35180630e2a0cac2ba94cd05a1004618980010302000c1e882690022135425f807100c60cac9838cc91982313415e885706b900460c080291cd2000c85a9299067a090c189800102f20df43ba8071107220dc0318167104223b440283370656097c13284bf18a2035407d80f72b1e1f9c408801119720c7c62340118302114c00140018302000c98684d70302000c049800d08a60002006c4d701be4c1c5b740098302000c1fd80291cd20fe43ad40079ce23d1a002c0890022037c211841b0bfe2db49e78b6e8007006400180150476003400d82ec8007006400286bd0052006c0108049003a002411d82ff0cfe00a400c80210092007400d80090476001435e8203139a02f40cf8007127e4a7c009808b000a1af40148003002e27b46954003800a1af453880028027105476e83d5131500260108049033e004c13d80cb0011004e0108049017a067c0038029002639a477f8ff90511004e01087f501220064024802904820cd400e80a9139a006c0cf80050d7a004c01284e1002e289c0154025897a07ec0ee834d082e2c62009c4b10025008600c819f000a1af41b58365004a154c016823b0656020404f80a1004220641098009006f07f44ed4021805a0204050809f00320b4c11d80250aa6006c0cf800704f603140108efe805b00a400c80250aa600741b2801b033e001435e8241012e080c17f8dcb127e00dc062808f054600b201bc1a910322544074813f005b00b41294025835200641b2801b000a1af419a8025047a080c006832d023601f2012c019066a00a403c8240804300a4734806913d212bc07940198042067c00c8239000e0054031801b004a28040ef8eff2c5e0022012c019002a008404080050d7a009419d803704f602440ef851b09c2005c1ba80a1042d00de00286bd0042009419d8239003200540cf8007005239a477f80090286506c0de83751a9e551440c40258042006400a800700ae134c02280648043006400a8029048200f42a9805d009100660cf801b001a001435e82ff040608f411d8063000e025c00c94c1004224fc0bd801706ea07dc4d0829f023a038416594ae804309f401483470566096200ec2e104ad00560038015033e07440bf80290482001c014810d084e32c41028293084a0f4c060829b07164232004c00700d23bfa003c007000a1af4010803f02f6005c06d80092661001e00286bd0042001c2d88005007e1b34a508fa90f86037c2698ada800f00a473480050d7a008401f876d29420dfc003801d0d99002601f860d0052134c01280091cd1009601f800505f20b0200ec0290b6200747344007800e0adc00286bd004200fc3b6826904860cd4195800915b602245ab8c4106fe0d74a738351025a22b441c88350aea0de40378df3104220a43fc87f70f4a190c465881501b2565c89e9367020d002600286bd0042090c00b80db000a00fc3b6837f106e20141324007802a002413e827b00520094003801706de51241ba834f049a0d340fb87af03ba0c0414280a10101001e031800515b607bc01b80db2a0e001a01bc0050d7a008401f876d06fe20d44148063048600dc270851b068e393c0c48532806f0114198836904024d7c6208c6727363242010d30d01b9005600a8147001209ec134801d0eaa0cd4198816908f6018c6df802100ae00e2010c029033e058c0138293015a434415f904a803b002401240158012009418980050036005400e832b00c6008434e874f05fa0d7c24081830cda29ec43d402184f600240128015003a0cac010801700c6067c00d827d000a1af4014803703e612041888d4f0396530c1af89cf01b61ba401f8963000d00de00b832b038614fc82d9253003d008613e827b000a1af401484e10a36242435c835503f610e4030808c803b0054127819f0012009413e80050d7a00a419d801d09c253ac1488037272a00840f64041858637ca01bc01b06a60d64033808c803b001435e8009004a0cec00a801b056e005c0cf84bd008e02a405e801d139e) (q (ReplayFast.packedGroup 5 0xf441fd8029030209a4002819f000e090426b801b0102109400790e91fbe50544e582b7057e43cc1ba836f21aa002c685400f87f6067c01482410036058c1e8818104d20014003959909ae003c8e48fbb208201344e5801523de044410a400f810210940c082690b2e003c7ce94150742177c15b88430d7a4c6a007c081084a006c0c082691be6017c3fc92190d7a1efc3f388e7041e0adc51f837506de0cec005c2a9035202841a44007ab32090484b90c320a6428c7a780811be61094153400580520fec0c0826907a20014003800b033e006c7a290a1209a058ca66948507ca426c983961e8017566424b89fa800f09742bf8007000a00a41fd8241030209a41e8819f003602040b184250016003c7f4911b1ec653340568df30bfe1fe490c889b0fce083c35b930d01fa1472007c18100260adc0074013830209f43ef810b0f3e067c00d8163010209a4031820f05c20cac3f392191022004c19e818d1be63cbc7b6913d1f3d004e048818104f60dcc04d80a1042600da005c01b033e15fc0148495021636148698063041e0b843f690eb1196193447d90e6800f00140148007033e436a003c3fb004e001418c803302fe02ec014824109ae060413483d11be6017c90c86bd0fce083c15b833b033e08140c0827d056e067c00d8c63052607f43288cfb003e3e5c6e54005830209a40148005000e002c0bf80412095003e009837480170604134800507a2135c01483fb0482001c0058041009a566c00d80811fa610944738843243208541778d0b218a021483982d314a5002eacd818104d200a4828801b01023f0421288e7108621343e887c10032411c00582e105a6415404290488017178c01a837506de064c19e824b0016003c043808326c604040f481490809006600d8fc10302042c824808520aa28341708012800f001401483fb0482060413483d1000e05fc0208cb300360a4c4e590e50032018ca0a82d7084a10a439990de80331b7c71b84d700520adc15f8dd90ca243442678dcb06aa0bf40468438802b1fe43df84fa800f097400280352b3600a41fd8241030209a41e88081084a505447382b710860dd490c8013000e39c411a83e52239001e1e8959b000a10944738843243a097401483fb04820c4c86783e5219a013c00a8d90800b566c01483fb04820c4c1e88027000e00ec12e8081084a50541d0884324320012009c0810142027c0d18e370fbe09ec10b87ae800b0fec01382b706de0dd41fd802709ae0604134802908be114c01180890026001406787b10f8e0554093812d0256206410a827b1ea5001eacd802907f609041fd80291e760e640c0826907a2) (ReplayFast.packedGroup 1 0x18029222a135400280170002003400b930d00220024099400587f2001401483fb030209a41e8819f2b32001c0bf80272326438c00a8df2800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34358 : (runProg 6 (evenMask 217) (s34358,get4 s34358 0) p34358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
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
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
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
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h32 h44 h70 h82 h84 h86 h88 h96 h104 h106 h108 h110 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u104 (R u88 (R u70 Z395 70) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s34358 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,(R Z7107 u30 30),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4504,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1873,Z5542,Z1873,Z1873⟩,⟨(R u22 Z2769 22),(R Z6336 u110 110),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z194,Z3719,(R Z7232 u82 82),Z194⟩,⟨(R u88 Z1162 88),(R Z4738 u72 72),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2110 106),Z5763,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2992,(R (R Z6526 u30 30) u118 118),Z2992,Z2992⟩⟩,⟨⟨(R Z481 u42 42),Z3877,(R Z7430 u110 110),(R Z481 u42 42)⟩,⟨Z1377,(R Z4900 u72 72),Z1377,Z1377⟩,⟨Z2347,Z5983,Z2347,Z2347⟩,⟨(R u127 Z3163 127),Z6671,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4112,(R Z7676 u118 118),(R u79 Z646 79)⟩,⟨(R u32 (R (R Z1629 u30 30) u31 31) 32),Z5048,(R u32 (R (R Z1629 u30 30) u31 31) 32),(R u32 (R (R Z1629 u30 30) u31 31) 32)⟩,⟨(R u49 Z2549 49),(R Z6184 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3296 127),Z6828,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3575,Z7129,(R u65 Z26 65)⟩,⟨(R u84 Z949 84),Z4578,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1922,Z5564,Z1922,Z1922⟩,⟨(R u127 Z2847 127),Z6420,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u70 Z291 70),Z3758,(R Z7254 u82 82),(R u70 Z291 70)⟩,⟨Z1262,(R Z4764 u72 72),Z1262,Z1262⟩,⟨Z2189,Z5787,Z2189,Z2189⟩,⟨(R u63 Z3023 63),Z6558,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u106 Z504 106),(R Z3996 u72 72),(R Z7475 u110 110),(R u106 Z504 106)⟩,⟨(R u32 Z1406 32),Z4965,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6022 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3203 u30 30),Z6708,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z703,Z4188,(R (R Z7710 u30 30) u118 118),Z703⟩,⟨Z1735,Z5125,Z1735,Z1735⟩,⟨(R u113 Z2623 113),(R Z6212 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3341,Z6848,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R Z7170 u118 118),(R u65 Z65 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4635,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1990,Z5613,Z1990,Z1990⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6459,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3799,(R (R Z7289 u82 82) u110 110),(R u79 Z340 79)⟩,⟨Z1297,(R Z4824 u72 72),Z1297,Z1297⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5824,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3082,(R Z6588 u110 110),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z556 79),(R Z4033 u72 72),Z7588,(R u79 Z556 79)⟩,⟨(R (R Z1469 u30 30) u31 31),Z4988,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u49 Z2509 49),Z6122,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3244 63),(R Z6752 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4404,(R Z7744 u110 110),(R u79 Z742 79)⟩,⟨Z1797,Z5187,Z1797,Z1797⟩,⟨(R Z2672 u20 20),Z6248,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3420,(R Z7037 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,(R (R Z7198 u82 82) u110 110),(R u65 Z127 65)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),Z4706,(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨(R u104 Z2068 104),Z5664,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u113 Z2952 113),Z6491,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3847,(R Z7350 u30 30),(R u1 Z426 1)⟩,⟨Z1327,(R Z4867 u72 72),Z1327,Z1327⟩,⟨(R u108 Z2293 108),Z5871,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u108 Z3114 108),Z6620,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z602,Z4083,(R (R Z7641 u30 30) u118 118),Z602⟩,⟨Z1497,Z5023,Z1497,Z1497⟩,⟨(R u113 Z2531 113),(R Z6154 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),(R Z6782 u30 30),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4452,(R Z7812 u110 110),(R u15 Z759 15)⟩,⟨Z1847,Z5468,Z1847,Z1847⟩,⟨(R u49 Z2706 49),Z6298,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3464,Z7067,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3536,Z7115,(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4556,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1892,Z5547,Z1892,Z1892⟩,⟨(R u63 Z2808 63),(R Z6343 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z212 1),Z3733,(R Z7237 u82 82),(R u1 Z212 1)⟩,⟨Z1181,(R Z4743 u72 72),Z1181,Z1181⟩,⟨Z2135,Z5767,Z2135,Z2135⟩,⟨(R u106 Z3001 106),(R Z6531 u30 30),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z485 u42 42),Z3882,(R Z7435 u30 30),(R Z485 u42 42)⟩,⟨Z1388,Z4911,Z1388,Z1388⟩,⟨Z2356,Z5992,Z2356,Z2356⟩,⟨Z3175,(R Z6692 u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z657 79),Z4136,(R Z7688 u30 30),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5052,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),(R (R Z6192 u30 30) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3318,(R Z6833 u30 30),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,Z7136,(R u65 Z30 65)⟩,⟨Z962,Z4585,Z962,Z962⟩,⟨Z1930,Z5577,Z1930,Z1930⟩,⟨Z2855,(R Z6436 u110 110),Z2855,Z2855⟩⟩,⟨⟨(R (R (R u70 Z297 70) u72 72) u86 86),Z3762,(R Z7262 u82 82),(R (R (R u70 Z297 70) u72 72) u86 86)⟩,⟨Z1273,(R Z4804 u72 72),Z1273,Z1273⟩,⟨(R Z2212 u44 44),Z5794,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3037 63),(R Z6563 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4004 u72 72),(R Z7486 u118 118),(R u15 Z513 15)⟩,⟨(R Z1418 u20 20),Z4971,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6027,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3225 u118 118),Z6735,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u70 Z711 70),Z4336,(R (R Z7721 u30 30) u118 118),(R u70 Z711 70)⟩,⟨(R u106 Z1755 106),Z5153,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2634 113),(R Z6222 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3357,Z6855,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,(R Z7175 u82 82),(R u1 Z89 1)⟩,⟨(R u22 Z1032 22),Z4644,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u104 Z2006 104),Z5623,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2912,Z6470,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),Z3816,(R Z7296 u30 30),(R u79 Z346 79)⟩,⟨Z1304,(R Z4836 u72 72),Z1304,Z1304⟩,⟨(R u108 Z2275 108),Z5833,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3094 u44 44),(R Z6594 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z567,(R Z4040 u72 72),Z7602,Z567⟩,⟨Z1479,Z4993,Z1479,Z1479⟩,⟨(R u49 Z2515 49),Z6130,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),(R Z6758 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4410,(R Z7766 u118 118),(R u79 Z746 79)⟩,⟨Z1813,Z5192,Z1813,Z1813⟩,⟨(R u84 Z2682 84),Z6260,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3436,(R (R Z7042 u30 30) u82 82),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z139,Z3672,(R Z7215 u82 82),Z139⟩,⟨Z1129,Z4714,Z1129,Z1129⟩,⟨(R u104 (R Z2079 u72 72) 104),Z5676,(R u104 (R Z2079 u72 72) 104),(R u104 (R Z2079 u72 72) 104)⟩,⟨(R u113 Z2958 113),(R Z6496 u30 30),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3858,(R Z7360 u118 118),(R u65 Z446 65)⟩,⟨(R Z1338 u82 82),(R Z4874 u72 72),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2313,Z5958,Z2313,Z2313⟩,⟨Z3124,Z6627,Z3124,Z3124⟩⟩,⟨⟨(R u108 Z607 108),Z4089,Z7646,(R u108 Z607 108)⟩,⟨Z1536,Z5027,Z1536,Z1536⟩,⟨(R u113 Z2535 113),Z6159,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3267 63),Z6806,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4460,(R Z7842 u118 118),(R u15 Z763 15)⟩,⟨(R u104 Z1851 104),Z5477,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2738 113),(R Z6307 u30 30),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3489,Z7072,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3553,(R Z7119 u30 30),(R u1 Z18 1)⟩,⟨Z917,Z4560,Z917,Z917⟩,⟨Z1897,Z5553,Z1897,Z1897⟩,⟨(R u63 Z2820 63),Z6404,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3741,(R (R Z7242 u30 30) u82 82),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1236,(R Z4748 u72 72),Z1236,Z1236⟩,⟨(R u106 Z2170 106),Z5779,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3007 106),Z6536,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u106 Z492 106),Z3942,(R (R Z7442 u30 30) u118 118),(R u106 Z492 106)⟩,⟨Z1393,Z4919,Z1393,Z1393⟩,⟨Z2363,Z6006,Z2363,Z2363⟩,⟨Z3188,(R Z6698 u110 110),Z3188,Z3188⟩⟩,⟨⟨Z669,Z4160,(R Z7694 u30 30),Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5056,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2595 49),(R Z6198 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3323,(R Z6838 u30 30),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,(R Z7148 u110 110),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4600,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R (R Z1948 u6 6) u40 40),Z5582,(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,⟨(R Z2880 u40 40),Z6446,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z302 15),Z3767,(R Z7269 u82 82),(R u15 Z302 15)⟩,⟨Z1285,(R Z4813 u72 72),Z1285,Z1285⟩,⟨(R u108 Z2219 108),Z5807,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3056 127),Z6568,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4014 u72 72),Z7575,(R u15 Z531 15)⟩,⟨(R u84 Z1428 84),Z4977,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2454,(R Z6104 u82 82),Z2454,Z2454⟩,⟨(R (R Z3229 u110 110) u118 118),Z6739,(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z727 15),Z4356,(R (R Z7729 u30 30) u110 110),(R u15 Z727 15)⟩,⟨Z1773,Z5159,Z1773,Z1773⟩,⟨Z2647,(R (R Z6227 u82 82) u118 118),Z2647,Z2647⟩,⟨Z3394,(R Z6870 u110 110),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3644,(R Z7185 u82 82),(R u1 Z100 1)⟩,⟨Z1065,Z4682,Z1065,Z1065⟩,⟨Z2029,Z5639,Z2029,Z2029⟩,⟨(R u49 Z2927 49),(R Z6480 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),Z3827,(R Z7321 u30 30),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨(R Z1314 u30 30),(R Z4848 u72 72),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5853,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3100 108),Z6599,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z582,(R Z4048 u72 72),(R Z7621 u118 118),Z582⟩,⟨Z1483,Z5013,Z1483,Z1483⟩,⟨(R u49 Z2522 49),Z6135,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3254 127),(R Z6763 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4418,Z7773,(R u79 Z750 79)⟩,⟨Z1818,Z5427,Z1818,Z1818⟩,⟨(R u84 Z2688 84),(R Z6279 u110 110),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3451,(R (R Z7049 u82 82) u110 110),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z154,Z3686,(R Z7219 u82 82),Z154⟩,⟨(R (R Z1150 u24 24) u31 31),Z4722,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2083,Z5753,Z2083,Z2083⟩,⟨Z2969,(R Z6510 u30 30),Z2969,Z2969⟩⟩,⟨⟨(R u65 Z452 65),Z3862,(R (R Z7393 u110 110) u118 118),(R u65 Z452 65)⟩,⟨Z1343,(R Z4881 u72 72),Z1343,Z1343⟩,⟨Z2321,(R Z5963 u82 82),Z2321,Z2321⟩,⟨(R u63 Z3128 63),(R Z6660 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z612,Z4097,Z7651,Z612⟩,⟨(R Z1549 u96 96),Z5033,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z2541,(R Z6164 u118 118),Z2541,Z2541⟩,⟨(R u63 (R u32 Z3271 32) 63),Z6815,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4476,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1856 104),Z5508,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2745 113),Z6312,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3496,Z7081,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3561,(R Z7125 u30 30),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),Z4574,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1911,Z5557,Z1911,Z1911⟩,⟨(R u127 Z2837 127),Z6411,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3746,(R (R Z7247 u30 30) u82 82),(R u65 Z237 65)⟩,⟨Z1256,(R Z4756 u72 72),Z1256,Z1256⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5783,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u106 Z3011 106),Z6547,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u106 Z498 106),(R Z3978 u72 72),(R Z7449 u110 110),(R u106 Z498 106)⟩,⟨Z1398,Z4956,Z1398,Z1398⟩,⟨(R Z2371 u42 42),(R Z6016 u110 110),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R Z3199 u30 30),(R Z6703 u118 118),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R (R Z692 u6 6) u30 30),Z4176,(R (R Z7703 u30 30) u118 118),(R (R Z692 u6 6) u30 30)⟩,⟨Z1712,Z5106,Z1712,Z1712⟩,⟨(R u49 Z2607 49),(R Z6203 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3327,(R Z6844 u110 110),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R Z7161 u118 118),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4628,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u70 Z1957 70),Z5586,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6454,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z315 15),Z3774,(R Z7280 u82 82),(R u15 Z315 15)⟩,⟨Z1290,(R Z4820 u72 72),Z1290,Z1290⟩,⟨Z2235,Z5812,Z2235,Z2235⟩,⟨(R u127 Z3063 127),Z6578,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4026 u72 72),(R (R Z7584 u30 30) u110 110),(R u79 Z545 79)⟩,⟨(R u84 Z1440 84),Z4982,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6112,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3235 63),Z6747,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4383,Z7733,(R u15 Z732 15)⟩,⟨Z1787,Z5164,Z1787,Z1787⟩,⟨Z2664,(R Z6232 u82 82),Z2664,Z2664⟩,⟨Z3412,(R (R Z6879 u110 110) u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R Z7190 u82 82),(R u65 Z116 65)⟩,⟨(R Z1074 u86 86),Z4694,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2061 104),Z5649,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2940 113),(R Z6486 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3831,(R Z7341 u118 118),(R u1 Z414 1)⟩,⟨Z1320,(R Z4863 u72 72),Z1320,Z1320⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5867,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u108 Z3109 108),(R Z6614 u110 110),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z594,Z4072,(R Z7632 u118 118),Z594⟩,⟨Z1493,Z5018,Z1493,Z1493⟩,⟨(R u113 Z2527 113),Z6140,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),Z6773,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4432,(R Z7794 u118 118),(R u79 Z754 79)⟩,⟨Z1834,Z5444,Z1834,Z1834⟩,⟨(R u84 Z2693 84),(R Z6286 u118 118),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3456,Z7056,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3703,(R (R Z7227 u30 30) u82 82),(R Z167 u20 20)⟩,⟨(R u88 Z1156 88),Z4732,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2104 u42 42),Z5758,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2988 u42 42),(R (R Z6519 u30 30) u110 110),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z462,Z3868,Z7422,Z462⟩,⟨Z1369,(R Z4895 u72 72),Z1369,Z1369⟩,⟨(R Z2342 u110 110),Z5970,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3152 127),(R Z6666 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4105,Z7659,(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5043,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),(R Z6171 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3291 127),Z6820,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z791 79),Z4496,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z5519,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨Z2761,Z6326,Z2761,Z2761⟩,⟨Z3505,Z7098,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,Z7108,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4510,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1879,Z5543,Z1879,Z1879⟩,⟨(R u22 Z2773 22),Z6338,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u1 Z206 1),Z3721,(R (R Z7234 u82 82) u110 110),(R u1 Z206 1)⟩,⟨(R u88 Z1165 88),(R Z4739 u72 72),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2113 106),Z5764,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z2994 106),(R (R Z6527 u30 30) u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z482 u42 42),Z3879,Z7431,(R Z482 u42 42)⟩,⟨Z1381,(R Z4901 u72 72),Z1381,Z1381⟩,⟨Z2350,Z5984,Z2350,Z2350⟩,⟨(R u127 Z3164 127),Z6672,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4116,(R (R Z7683 u110 110) u118 118),(R u79 Z647 79)⟩,⟨(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32),Z5049,(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32)⟩,⟨(R u49 Z2550 49),(R Z6186 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3298 127),(R Z6829 u30 30),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3577,(R Z7133 u110 110),(R u65 Z27 65)⟩,⟨(R u84 Z950 84),Z4579,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1923,Z5565,Z1923,Z1923⟩,⟨(R u127 Z2849 127),Z6426,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R (R u70 Z294 70) u72 72) u86 86),Z3759,(R (R Z7255 u82 82) u118 118),(R (R (R u70 Z294 70) u72 72) u86 86)⟩,⟨Z1264,(R Z4765 u72 72),Z1264,Z1264⟩,⟨Z2203,Z5788,Z2203,Z2203⟩,⟨(R u63 Z3024 63),Z6559,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z505 106),(R Z3998 u72 72),Z7476,(R u106 Z505 106)⟩,⟨(R u32 Z1407 32),Z4966,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6023 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3210,(R Z6710 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u70 Z705 70),Z4316,(R Z7711 u30 30),(R u70 Z705 70)⟩,⟨(R Z1736 u42 42),Z5148,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2624 113),(R (R Z6218 u82 82) u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3351,Z6850,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3632,Z7171,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1023,Z4636,Z1023,Z1023⟩,⟨(R Z2001 u40 40),Z5615,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2903 88),Z6460,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z341 79),Z3800,(R (R Z7290 u82 82) u118 118),(R u79 Z341 79)⟩,⟨Z1298,(R Z4825 u72 72),Z1298,Z1298⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5828,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3086,Z6590,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z557 79),(R Z4034 u72 72),Z7594,(R u79 Z557 79)⟩,⟨(R (R Z1470 u30 30) u31 31),Z4989,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u49 Z2510 49),Z6123,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z6753 u30 30) u82 82),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4406,Z7745,(R u79 Z743 79)⟩,⟨Z1808,Z5188,Z1808,Z1808⟩,⟨(R Z2673 u20 20),(R Z6252 u30 30),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3432,(R Z7038 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3666,(R Z7199 u82 82),(R u65 Z128 65)⟩,⟨(R (R u22 (R Z1099 u6 6) 22) u24 24),Z4708,(R (R u22 (R Z1099 u6 6) 22) u24 24),(R (R u22 (R Z1099 u6 6) 22) u24 24)⟩,⟨(R u104 Z2070 104),Z5666,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u113 Z2953 113),Z6492,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3848,(R (R Z7351 u30 30) u118 118),(R u65 Z434 65)⟩,⟨Z1333,(R Z4868 u72 72),Z1333,Z1333⟩,⟨Z2295,Z5872,Z2295,Z2295⟩,⟨(R u108 Z3116 108),(R Z6622 u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z603,Z4084,(R Z7642 u30 30),Z603⟩,⟨Z1499,Z5024,Z1499,Z1499⟩,⟨(R u113 Z2532 113),(R Z6155 u110 110),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3264,Z6783,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z760 15),Z4454,(R Z7815 u118 118),(R u15 Z760 15)⟩,⟨Z1848,Z5469,Z1848,Z1848⟩,⟨(R u49 Z2707 49),Z6302,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3465,Z7069,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3538,(R Z7116 u118 118),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4557,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1893,Z5548,Z1893,Z1893⟩,⟨(R u63 Z2811 63),Z6346,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3735,(R (R Z7238 u30 30) u82 82),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4745 u72 72),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5775,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3002,(R Z6532 u30 30),Z3002,Z3002⟩⟩,⟨⟨Z486,Z3883,(R Z7436 u30 30),Z486⟩,⟨Z1389,Z4912,Z1389,Z1389⟩,⟨Z2357,Z5994,Z2357,Z2357⟩,⟨Z3177,(R (R Z6694 u110 110) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z658 79),Z4140,(R Z7689 u30 30),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5053,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6194 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3319,(R (R Z6835 u30 30) u110 110),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,Z7142,(R u65 Z32 65)⟩,⟨Z969,Z4587,Z969,Z969⟩,⟨Z1932,Z5579,Z1932,Z1932⟩,⟨Z2859,Z6438,Z2859,Z2859⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z3763,(R (R Z7263 u82 82) u118 118),(R (R u70 Z298 70) u86 86)⟩,⟨Z1274,(R Z4808 u72 72),Z1274,Z1274⟩,⟨(R Z2214 u44 44),Z5795,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3045 127),(R Z6564 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4009 u72 72),Z7487,(R u15 Z517 15)⟩,⟨(R u84 Z1422 84),Z4974,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6028,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3226 u110 110),Z6736,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u70 Z714 70),Z4340,(R Z7722 u30 30),(R u70 Z714 70)⟩,⟨Z1761,Z5154,Z1761,Z1761⟩,⟨(R u113 Z2635 113),(R Z6223 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3359,(R Z6859 u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,(R (R Z7177 u30 30) u82 82),(R u1 Z90 1)⟩,⟨Z1049,Z4648,Z1049,Z1049⟩,⟨(R u104 Z2007 104),Z5627,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2920 49),Z6471,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3820,Z7297,(R Z349 u72 72)⟩,⟨Z1308,(R Z4839 u72 72),Z1308,Z1308⟩,⟨(R u108 Z2277 108),Z5834,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R Z3095 u44 44),(R Z6595 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z573,(R Z4042 u72 72),Z7604,Z573⟩,⟨Z1480,Z4994,Z1480,Z1480⟩,⟨(R u49 Z2516 49),Z6131,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3251 127),(R (R Z6760 u82 82) u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4412,Z7767,(R u79 Z747 79)⟩,⟨Z1814,Z5421,Z1814,Z1814⟩,⟨(R u84 Z2683 84),Z6264,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3437,(R Z7043 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z141,Z3677,(R (R Z7216 u30 30) u82 82),Z141⟩,⟨Z1141,Z4716,Z1141,Z1141⟩,⟨(R u104 (R Z2080 u72 72) 104),Z5683,(R u104 (R Z2080 u72 72) 104),(R u104 (R Z2080 u72 72) 104)⟩,⟨Z2961,(R Z6498 u30 30),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z447 65),Z3859,Z7361,(R u65 Z447 65)⟩,⟨(R Z1339 u82 82),(R Z4875 u72 72),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2314,Z5959,Z2314,Z2314⟩,⟨(R u63 Z3125 63),Z6628,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4090,(R Z7648 u110 110),(R u108 Z609 108)⟩,⟨Z1545,Z5028,Z1545,Z1545⟩,⟨(R u113 Z2537 113),Z6160,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z6807 u30 30),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4464,(R (R Z7849 u110 110) u118 118),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u108 Z1852 108),Z5479,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2739 113),(R Z6308 u30 30),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3491,Z7073,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3555,(R Z7120 u30 30),(R u65 Z19 65)⟩,⟨Z934,Z4568,Z934,Z934⟩,⟨Z1899,Z5554,Z1899,Z1899⟩,⟨(R u63 Z2826 63),(R Z6406 u30 30),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3742,(R (R (R Z7244 u30 30) u82 82) u110 110),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1239,(R Z4749 u72 72),Z1239,Z1239⟩,⟨(R u106 Z2171 106),Z5780,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z3008 106),Z6539,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u106 Z495 106),Z3971,(R Z7443 u30 30),(R u106 Z495 106)⟩,⟨Z1394,Z4920,Z1394,Z1394⟩,⟨Z2364,Z6007,Z2364,Z2364⟩,⟨Z3189,(R Z6699 u110 110),Z3189,Z3189⟩⟩,⟨⟨Z671,Z4168,(R (R Z7695 u30 30) u118 118),Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5092,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2596 49),(R Z6199 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3324,Z6839,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,Z7149,(R u1 Z38 1)⟩,⟨(R u84 Z1004 84),Z4608,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1950 u6 6) u40 40),Z5583,(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,⟨(R Z2881 u24 24),Z6448,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z305 15),Z3769,(R (R Z7270 u82 82) u118 118),(R u15 Z305 15)⟩,⟨Z1286,(R Z4816 u72 72),Z1286,Z1286⟩,⟨(R u108 Z2223 108),Z5809,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3057 127),Z6570,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4016 u72 72),(R Z7576 u118 118),(R u79 Z539 79)⟩,⟨(R u84 Z1429 84),Z4978,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6107,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3232 63),(R Z6744 u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4364,(R (R Z7730 u30 30) u118 118),(R u15 Z728 15)⟩,⟨Z1774,Z5160,Z1774,Z1774⟩,⟨Z2652,(R (R Z6228 u82 82) u118 118),Z2652,Z2652⟩,⟨Z3395,Z6871,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3645,(R (R Z7186 u82 82) u118 118),(R u1 Z101 1)⟩,⟨(R Z1070 u86 86),Z4684,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2057 104),Z5640,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u49 Z2929 49),Z6482,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3828,Z7322,(R (R Z378 u24 24) u40 40)⟩,⟨Z1315,(R Z4859 u72 72),Z1315,Z1315⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5857,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3101,Z6600,Z3101,Z3101⟩⟩,⟨⟨(R Z588 u44 44),Z4052,(R Z7629 u110 110),(R Z588 u44 44)⟩,⟨Z1490,Z5015,Z1490,Z1490⟩,⟨(R u49 Z2524 49),Z6136,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3255 127),Z6764,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4420,Z7784,(R u79 Z751 79)⟩,⟨Z1821,Z5429,Z1821,Z1821⟩,⟨(R u84 Z2689 84),(R Z6280 u110 110),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3452,(R Z7050 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z159,Z3697,(R Z7224 u82 82),Z159⟩,⟨(R (R Z1151 u24 24) u31 31),Z4724,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2095,Z5755,Z2095,Z2095⟩,⟨Z2972,(R Z6511 u30 30),Z2972,Z2972⟩⟩,⟨⟨Z455,Z3863,(R Z7397 u118 118),Z455⟩,⟨Z1355,(R Z4882 u72 72),Z1355,Z1355⟩,⟨Z2338,(R Z5964 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3137 63),Z6662,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4098,(R Z7656 u110 110),(R u15 Z621 15)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5034,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2542 49),Z6166,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3272 63),Z6817,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4478,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u104 Z1857 104),Z5509,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2750 u118 118),Z6314,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3498,Z7095,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R (R Z7126 u30 30) u118 118),(R u65 Z23 65)⟩,⟨(R Z941 u20 20),Z4575,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1918,Z5558,Z1918,Z1918⟩,⟨(R u127 Z2840 127),Z6412,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3747,(R Z7248 u82 82),(R u65 Z238 65)⟩,⟨Z1259,(R Z4758 u72 72),Z1259,Z1259⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5784,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3013,Z6548,Z3013,Z3013⟩⟩,⟨⟨Z499,(R Z3980 u72 72),Z7450,Z499⟩,⟨(R u32 Z1400 32),Z4957,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2373 u42 42),Z6018,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R Z3200 u30 30),(R Z6704 u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R (R Z695 u6 6) u30 30),Z4180,(R Z7706 u30 30),(R (R Z695 u6 6) u30 30)⟩,⟨Z1724,Z5111,Z1724,Z1724⟩,⟨(R u49 Z2610 49),(R Z6204 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3328,Z6845,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,Z7162,(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4632,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 (R u70 Z1963 70) 104),Z5608,(R u104 (R u70 Z1963 70) 104),(R u104 (R u70 Z1963 70) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6455,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z317 15),Z3793,(R (R Z7281 u82 82) u118 118),(R u15 Z317 15)⟩,⟨Z1291,(R Z4821 u72 72),Z1291,Z1291⟩,⟨Z2241,Z5813,Z2241,Z2241⟩,⟨Z3068,Z6579,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z550 79),(R Z4028 u72 72),(R Z7585 u30 30),(R u79 Z550 79)⟩,⟨(R Z1443 u96 96),Z4983,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6118,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u63 Z3237 63),(R Z6748 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4384,(R Z7737 u110 110),(R u15 Z735 15)⟩,⟨Z1788,Z5168,Z1788,Z1788⟩,⟨(R Z2669 u20 20),Z6234,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3413,(R Z6881 u118 118),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3652,(R (R Z7191 u30 30) u82 82),(R u65 Z117 65)⟩,⟨Z1075,Z4696,Z1075,Z1075⟩,⟨(R u104 Z2062 104),Z5650,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2943 113),(R Z6487 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3832,(R Z7343 u30 30),(R u1 Z415 1)⟩,⟨Z1321,(R Z4864 u72 72),Z1321,Z1321⟩,⟨(R u108 Z2285 108),Z5868,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3110,(R Z6615 u110 110),Z3110,Z3110⟩⟩,⟨⟨(R u108 Z595 108),Z4076,(R Z7633 u30 30),(R u108 Z595 108)⟩,⟨Z1494,Z5019,Z1494,Z1494⟩,⟨(R u113 Z2528 113),Z6146,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),(R Z6777 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4438,Z7795,(R u79 Z755 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5464,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2694,(R Z6287 u118 118),Z2694,Z2694⟩,⟨Z3458,(R Z7057 u30 30),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3704,(R Z7228 u82 82),(R u84 Z175 84)⟩,⟨(R u88 Z1158 88),(R Z4733 u72 72),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2105 u42 42),Z5759,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2989 u42 42),(R (R Z6520 u30 30) u110 110),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z470,Z3874,(R Z7423 u30 30),Z470⟩,⟨Z1370,(R Z4897 u72 72),Z1370,Z1370⟩,⟨(R Z2343 u110 110),Z5978,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3153 127),(R Z6667 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4107,(R Z7663 u110 110),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5045,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6172 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3292 127),(R Z6825 u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z4498,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5520,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u22 Z2762 22),Z6327,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3506,Z7104,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,Z7109,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4553,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1880,Z5545,Z1880,Z1880⟩,⟨Z2774,Z6340,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z207 1),Z3722,(R Z7235 u82 82),(R u1 Z207 1)⟩,⟨Z1168,(R Z4741 u72 72),Z1168,Z1168⟩,⟨(R u106 Z2115 106),Z5765,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z2997 106),(R (R Z6528 u30 30) u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z483 u42 42),Z3880,Z7433,(R Z483 u42 42)⟩,⟨Z1382,(R Z4903 u72 72),Z1382,Z1382⟩,⟨Z2351,Z5990,Z2351,Z2351⟩,⟨(R u127 Z3165 127),(R Z6690 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4118,(R Z7685 u118 118),(R u79 Z648 79)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z5050,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u49 Z2551 49),(R Z6188 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R Z3316 u96 96),(R Z6830 u30 30),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3578,Z7134,(R u65 Z28 65)⟩,⟨(R u84 Z951 84),Z4580,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1924,Z5574,Z1924,Z1924⟩,⟨(R u127 Z2850 127),Z6428,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R u70 Z295 70) u72 72),Z3760,(R Z7256 u82 82),(R (R u70 Z295 70) u72 72)⟩,⟨Z1265,(R Z4767 u72 72),Z1265,Z1265⟩,⟨Z2204,Z5791,Z2204,Z2204⟩,⟨(R u63 Z3025 63),Z6560,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z506,(R Z4000 u72 72),(R Z7483 u110 110),Z506⟩,⟨Z1410,Z4969,Z1410,Z1410⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6024 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3216,(R Z6711 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u70 Z708 70),Z4320,(R (R Z7719 u30 30) u110 110),(R u70 Z708 70)⟩,⟨(R Z1737 u42 42),Z5149,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2632 113),(R (R Z6219 u82 82) u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3352,(R Z6852 u110 110),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3633,(R Z7172 u118 118),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u22 Z1025 22),Z4638,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2002 u40 40),Z5616,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6463,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z343 79),Z3810,(R Z7291 u82 82),(R u79 Z343 79)⟩,⟨Z1302,(R Z4828 u72 72),Z1302,Z1302⟩,⟨(R u108 Z2273 108),Z5831,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3092 u44 44),Z6591,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z562,(R Z4036 u72 72),(R Z7595 u118 118),Z562⟩,⟨(R (R Z1471 u30 30) u31 31),Z4990,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u49 Z2511 49),(R Z6126 u30 30),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3248 127),(R Z6754 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4407,(R Z7763 u110 110),(R u79 Z744 79)⟩,⟨Z1809,Z5189,Z1809,Z1809⟩,⟨(R u84 Z2680 84),Z6255,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3433,(R Z7040 u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3668,(R (R Z7200 u82 82) u118 118),(R u65 Z129 65)⟩,⟨(R (R (R u22 (R Z1100 u6 6) 22) u24 24) u30 30),Z4710,(R (R (R u22 (R Z1100 u6 6) 22) u24 24) u30 30),(R (R (R u22 (R Z1100 u6 6) 22) u24 24) u30 30)⟩,⟨(R u104 Z2073 104),Z5667,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2955 113),(R Z6494 u30 30),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3849,(R Z7352 u30 30),(R u65 Z437 65)⟩,⟨(R Z1335 u82 82),(R Z4871 u72 72),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2300,(R Z5887 u82 82),Z2300,Z2300⟩,⟨(R u108 Z3117 108),(R Z6623 u118 118),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 Z604 108),Z4086,Z7643,(R u108 Z604 108)⟩,⟨Z1532,Z5025,Z1532,Z1532⟩,⟨(R u113 Z2533 113),(R Z6156 u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3265 63),Z6784,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4456,Z7816,(R u32 (R u15 Z761 15) 32)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5471,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u49 Z2713 49),Z6304,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3467,Z7070,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3540,Z7117,(R u1 Z9 1)⟩,⟨(R u22 Z882 22),Z4558,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1894,Z5549,Z1894,Z1894⟩,⟨(R u63 Z2814 63),Z6347,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3737,(R (R Z7239 u30 30) u82 82),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u96 96),(R Z4746 u72 72),(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u96 96),(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5776,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u106 Z3003 106),Z6534,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z488,Z3885,(R (R Z7440 u30 30) u110 110),Z488⟩,⟨Z1390,Z4916,Z1390,Z1390⟩,⟨Z2358,Z5996,Z2358,Z2358⟩,⟨Z3182,(R (R Z6695 u110 110) u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z659 79),Z4152,(R Z7691 u30 30),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5054,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6195 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3320,(R Z6836 u30 30),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R Z7143 u118 118),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4588,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1941,Z5580,Z1941,Z1941⟩,⟨Z2860,Z6440,Z2860,Z2860⟩⟩,⟨⟨(R (R (R u70 Z299 70) u72 72) u86 86),Z3764,(R Z7264 u82 82),(R (R (R u70 Z299 70) u72 72) u86 86)⟩,⟨Z1282,(R Z4809 u72 72),Z1282,Z1282⟩,⟨Z2215,Z5802,Z2215,Z2215⟩,⟨(R u127 Z3049 127),Z6566,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4010 u72 72),(R Z7567 u30 30),(R u15 Z518 15)⟩,⟨Z1423,Z4975,Z1423,Z1423⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6102 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z6737 u30 30),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R Z720 u110 110),Z4348,(R (R Z7727 u30 30) u110 110),(R Z720 u110 110)⟩,⟨Z1765,Z5155,Z1765,Z1765⟩,⟨(R u113 Z2636 113),(R Z6224 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3392,Z6860,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R Z7178 u82 82),(R u1 Z91 1)⟩,⟨Z1063,Z4676,Z1063,Z1063⟩,⟨(R u104 Z2009 104),Z5628,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2921 49),Z6472,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3823,Z7298,(R (R Z374 u6 6) u24 24)⟩,⟨(R Z1310 u30 30),(R Z4844 u72 72),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u108 Z2278 108),Z5835,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3096 u44 44),(R Z6596 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z576,(R Z4044 u72 72),Z7609,Z576⟩,⟨Z1481,Z4998,Z1481,Z1481⟩,⟨(R u49 Z2517 49),Z6132,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3252 127),(R Z6761 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4413,(R Z7768 u118 118),(R u79 Z748 79)⟩,⟨Z1815,Z5423,Z1815,Z1815⟩,⟨(R u84 Z2686 84),Z6271,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3439,(R Z7044 u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z146,Z3680,(R Z7217 u82 82),Z146⟩,⟨Z1142,Z4718,Z1142,Z1142⟩,⟨(R u104 (R Z2081 u72 72) 104),Z5702,(R u104 (R Z2081 u72 72) 104),(R u104 (R Z2081 u72 72) 104)⟩,⟨Z2965,(R Z6500 u30 30),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),Z3860,(R Z7366 u110 110),(R u65 Z449 65)⟩,⟨(R Z1340 u82 82),(R Z4878 u72 72),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2318,Z5960,Z2318,Z2318⟩,⟨(R u63 Z3126 63),(R Z6658 u110 110),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u108 Z610 108),Z4091,Z7649,(R u108 Z610 108)⟩,⟨(R (R Z1547 u86 86) u96 96),Z5031,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2538 113),(R Z6162 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),Z6808,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4466,(R (R Z7851 u110 110) u118 118),(R u15 Z765 15)⟩,⟨(R u108 Z1853 108),Z5484,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2743 113),Z6310,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3493,(R Z7078 u110 110),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3559,(R Z7122 u30 30),(R u65 Z20 65)⟩,⟨(R Z938 u20 20),Z4572,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1901,Z5555,Z1901,Z1901⟩,⟨Z2829,(R Z6408 u30 30),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z232 65),Z3743,(R (R Z7245 u30 30) u82 82),(R u65 Z232 65)⟩,⟨Z1247,(R Z4750 u72 72),Z1247,Z1247⟩,⟨(R u106 Z2172 106),Z5781,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3009,Z6540,Z3009,Z3009⟩⟩,⟨⟨Z496,(R Z3974 u72 72),Z7444,Z496⟩,⟨(R u32 Z1395 32),Z4952,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2369 u42 42),(R Z6014 u110 110),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3191,(R Z6700 u110 110),Z3191,Z3191⟩⟩,⟨⟨Z678,Z4172,(R Z7696 u30 30),Z678⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5102,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6200 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3325,Z6840,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R Z7150 u118 118),(R u1 Z39 1)⟩,⟨(R u84 Z1005 84),Z4616,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u104 Z1951 104),Z5584,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6450 u30 30),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3771,(R Z7271 u82 82),(R u15 Z308 15)⟩,⟨Z1287,(R Z4817 u72 72),Z1287,Z1287⟩,⟨(R u108 Z2224 108),Z5810,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3061 127),Z6571,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4018 u72 72),Z7577,(R u79 Z543 79)⟩,⟨(R u84 Z1434 84),Z4979,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2477 u44 44),Z6108,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3233 63),Z6745,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4368,(R Z7731 u30 30),(R u15 Z730 15)⟩,⟨Z1783,Z5161,Z1783,Z1783⟩,⟨Z2655,(R Z6230 u82 82),Z2655,Z2655⟩,⟨Z3397,(R Z6872 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3647,(R Z7187 u82 82),(R u1 Z104 1)⟩,⟨(R Z1071 u86 86),Z4688,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2058 104),Z5647,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u49 Z2930 49),Z6483,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),Z3829,(R Z7330 u118 118),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨Z1317,(R Z4860 u72 72),Z1317,Z1317⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5859,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u108 Z3105 108),Z6606,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z590 u44 44),Z4062,(R Z7630 u118 118),(R Z590 u44 44)⟩,⟨Z1491,Z5016,Z1491,Z1491⟩,⟨(R u113 Z2525 113),Z6138,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),(R Z6768 u30 30),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4424,(R Z7785 u118 118),(R u79 Z752 79)⟩,⟨Z1822,Z5441,Z1822,Z1822⟩,⟨(R u84 Z2691 84),Z6283,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3454,(R (R Z7051 u82 82) u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3699,(R (R Z7225 u82 82) u118 118),(R Z164 u20 20)⟩,⟨(R (R Z1153 u24 24) u31 31),Z4728,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2096,Z5756,Z2096,Z2096⟩,⟨Z2978,(R Z6512 u30 30),Z2978,Z2978⟩⟩,⟨⟨Z459,Z3864,(R Z7412 u30 30),Z459⟩,⟨(R Z1364 u31 31),(R Z4890 u72 72),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2339,Z5967,Z2339,Z2339⟩,⟨(R u63 Z3140 63),Z6663,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4100,Z7657,(R u15 Z622 15)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5035,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2543 49),Z6168,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z6818 u30 30),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z785 79),Z4484,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u108 Z1858 108),Z5511,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2756,Z6316,Z2756,Z2756⟩,⟨Z3500,(R Z7096 u30 30),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R Z7127 u30 30),(R u65 Z24 65)⟩,⟨Z943,Z4576,Z943,Z943⟩,⟨Z1919,Z5561,Z1919,Z1919⟩,⟨(R u127 Z2841 127),Z6414,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3749,(R Z7249 u82 82),(R u65 Z239 65)⟩,⟨Z1260,(R Z4759 u72 72),Z1260,Z1260⟩,⟨(R u106 Z2182 106),Z5785,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3018,(R Z6555 u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u106 Z501 106),(R Z3992 u72 72),Z7458,(R u106 Z501 106)⟩,⟨(R u32 Z1401 32),Z4958,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2374 u42 42),Z6019,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R Z3201 u30 30),Z6706,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z697 u6 6) u30 30),Z4184,(R (R Z7708 u30 30) u110 110),(R (R Z697 u6 6) u30 30)⟩,⟨(R Z1733 u42 42),Z5113,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2621 113),(R Z6210 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3331,(R Z6846 u118 118),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3618,(R (R Z7168 u110 110) u118 118),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4633,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1977,Z5609,Z1977,Z1977⟩,⟨(R u104 Z2891 104),Z6456,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u15 Z318 15),Z3794,(R (R Z7287 u82 82) u110 110),(R u15 Z318 15)⟩,⟨Z1292,(R Z4822 u72 72),Z1292,Z1292⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5814,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3071,Z6580,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z551 79),(R Z4030 u72 72),(R (R Z7586 u30 30) u118 118),(R u79 Z551 79)⟩,⟨Z1447,Z4986,Z1447,Z1447⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6119,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u63 Z3238 63),(R Z6749 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4392,(R Z7739 u118 118),(R u15 Z739 15)⟩,⟨Z1789,Z5185,Z1789,Z1789⟩,⟨(R Z2670 u20 20),Z6236,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3417,Z6882,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,(R Z7192 u82 82),(R u65 Z118 65)⟩,⟨(R u22 Z1083 22),Z4700,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u104 Z2064 104),Z5652,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2946 113),(R Z6488 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3842,(R Z7344 u30 30),(R u1 Z421 1)⟩,⟨Z1324,(R Z4865 u72 72),Z1324,Z1324⟩,⟨(R u108 Z2286 108),Z5869,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u108 Z3111 108),(R Z6616 u110 110),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u108 Z600 108),Z4081,(R (R Z7639 u30 30) u110 110),(R u108 Z600 108)⟩,⟨Z1495,Z5020,Z1495,Z1495⟩,⟨(R u113 Z2529 113),Z6147,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3260 127),Z6778,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4440,(R Z7796 u118 118),(R u79 Z757 79)⟩,⟨(R u104 Z1845 104),Z5465,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2700,(R Z6288 u118 118),Z2700,Z2700⟩,⟨Z3460,Z7058,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3706,(R Z7229 u82 82),(R u84 Z181 84)⟩,⟨(R u88 Z1159 88),(R Z4736 u72 72),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2107 u42 42),Z5760,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2990 u42 42),(R Z6522 u30 30),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z471,Z3875,Z7424,Z471⟩,⟨Z1371,(R Z4898 u72 72),Z1371,Z1371⟩,⟨(R Z2344 u110 110),Z5980,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3154 127),(R Z6668 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z643,Z4108,Z7664,Z643⟩,⟨(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32),Z5046,(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32)⟩,⟨(R u49 Z2547 49),(R Z6174 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3293 127),Z6826,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z811,Z4500,Z811,Z811⟩,⟨(R u104 Z1863 104),Z5522,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2767,Z6328,Z2767,Z2767⟩,⟨Z3517,(R Z7105 u118 118),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3531,(R Z7114 u110 110),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4555,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1885,Z5546,Z1885,Z1885⟩,⟨Z2806,(R Z6342 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z211 1),Z3724,(R (R Z7236 u82 82) u118 118),(R u1 Z211 1)⟩,⟨Z1171,(R Z4742 u72 72),Z1171,Z1171⟩,⟨(R u106 Z2116 106),Z5766,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2998,(R Z6530 u30 30),Z2998,Z2998⟩⟩,⟨⟨(R Z484 u42 42),Z3881,(R Z7434 u30 30),(R Z484 u42 42)⟩,⟨Z1387,Z4908,Z1387,Z1387⟩,⟨Z2352,Z5991,Z2352,Z2352⟩,⟨(R u127 Z3166 127),(R Z6691 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4120,(R Z7687 u118 118),(R u79 Z656 79)⟩,⟨Z1659,Z5051,Z1659,Z1659⟩,⟨(R u113 Z2569 113),(R (R Z6190 u30 30) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3317,(R Z6831 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3585,(R Z7135 u118 118),(R u65 Z29 65)⟩,⟨(R u84 Z952 84),Z4584,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1929,Z5576,Z1929,Z1929⟩,⟨(R u127 Z2852 127),(R Z6434 u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),Z3761,(R (R Z7261 u82 82) u110 110),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨Z1268,(R Z4803 u72 72),Z1268,Z1268⟩,⟨(R Z2211 u44 44),Z5792,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3031 63),(R Z6562 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z512,(R Z4002 u72 72),(R Z7485 u110 110),Z512⟩,⟨(R u32 Z1413 32),Z4970,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6026,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z6731 u82 82),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨Z709,Z4332,(R Z7720 u30 30),Z709⟩,⟨(R u106 Z1749 106),Z5152,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2633 113),(R (R Z6220 u82 82) u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3355,(R Z6854 u118 118),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3635,(R Z7173 u82 82),Z88⟩,⟨(R u22 Z1026 22),Z4640,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u104 Z2004 104),Z5621,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6464,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z344 79),Z3813,(R (R Z7292 u82 82) u118 118),(R u79 Z344 79)⟩,⟨Z1303,(R Z4834 u72 72),Z1303,Z1303⟩,⟨(R u108 Z2274 108),Z5832,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3093,Z6592,Z3093,Z3093⟩⟩,⟨⟨Z565,(R Z4038 u72 72),Z7596,Z565⟩,⟨Z1478,Z4992,Z1478,Z1478⟩,⟨(R u49 Z2514 49),(R Z6128 u30 30),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3249 127),(R Z6755 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4408,(R (R Z7764 u110 110) u118 118),(R u79 Z745 79)⟩,⟨Z1812,Z5191,Z1812,Z1812⟩,⟨Z2681,Z6256,Z2681,Z2681⟩,⟨Z3434,(R Z7041 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,(R Z7201 u82 82),(R u65 Z130 65)⟩,⟨(R (R (R u22 (R Z1102 u6 6) 22) u24 24) u30 30),Z4712,(R (R (R u22 (R Z1102 u6 6) 22) u24 24) u30 30),(R (R (R u22 (R Z1102 u6 6) 22) u24 24) u30 30)⟩,⟨(R u104 (R Z2078 u72 72) 104),Z5668,(R u104 (R Z2078 u72 72) 104),(R u104 (R Z2078 u72 72) 104)⟩,⟨(R u113 Z2956 113),(R Z6495 u30 30),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3854,(R Z7358 u110 110),(R u65 Z440 65)⟩,⟨(R Z1336 u82 82),(R Z4872 u72 72),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2302,Z5943,Z2302,Z2302⟩,⟨Z3119,(R Z6624 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u108 Z606 108),Z4088,Z7644,(R u108 Z606 108)⟩,⟨Z1533,Z5026,Z1533,Z1533⟩,⟨(R u113 Z2534 113),Z6158,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),Z6790,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4458,(R Z7840 u118 118),(R u15 Z762 15)⟩,⟨(R u104 Z1850 104),Z5472,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2719 49),(R Z6306 u30 30),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3488,(R Z7071 u30 30),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3542,(R Z7118 u30 30),(R u1 Z12 1)⟩,⟨(R Z888 u20 20),Z4559,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1896,Z5550,Z1896,Z1896⟩,⟨(R u63 Z2815 63),Z6402,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3739,(R (R Z7240 u30 30) u82 82),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1235,(R Z4747 u72 72),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5778,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u106 Z3005 106),Z6535,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u106 Z489 106),Z3886,(R Z7441 u30 30),(R u106 Z489 106)⟩,⟨Z1392,Z4917,Z1392,Z1392⟩,⟨Z2362,Z5998,Z2362,Z2362⟩,⟨Z3183,(R (R Z6696 u110 110) u118 118),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z660 79),Z4156,(R (R Z7693 u30 30) u110 110),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5055,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,(R Z6196 u82 82),Z2594,Z2594⟩,⟨Z3321,(R (R Z6837 u30 30) u118 118),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3595,Z7144,Z35⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4592,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R (R Z1947 u6 6) u40 40),Z5581,(R (R Z1947 u6 6) u40 40),(R (R Z1947 u6 6) u40 40)⟩,⟨Z2870,(R Z6442 u118 118),Z2870,Z2870⟩⟩,⟨⟨Z300,Z3765,(R (R Z7268 u82 82) u110 110),Z300⟩,⟨Z1283,(R Z4812 u72 72),Z1283,Z1283⟩,⟨(R u108 Z2217 108),Z5803,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3051 127),Z6567,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4012 u72 72),Z7568,(R u15 Z519 15)⟩,⟨Z1424,Z4976,Z1424,Z1424⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6103 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R (R Z3228 u110 110) u118 118),Z6738,(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z726 15),Z4354,(R (R (R Z7728 u30 30) u110 110) u118 118),(R u15 Z726 15)⟩,⟨Z1770,Z5156,Z1770,Z1770⟩,⟨Z2645,(R (R Z6226 u82 82) u118 118),Z2645,Z2645⟩,⟨Z3393,(R Z6861 u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R Z7179 u82 82),(R u1 Z92 1)⟩,⟨Z1064,Z4680,Z1064,Z1064⟩,⟨(R u104 Z2010 104),Z5630,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2926 49),(R Z6478 u110 110),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z3826,Z7304,(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨(R Z1311 u30 30),(R Z4845 u72 72),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5837,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R Z3097 u44 44),Z6598,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z579,(R Z4046 u72 72),Z7611,Z579⟩,⟨Z1482,Z5012,Z1482,Z1482⟩,⟨(R u49 Z2518 49),Z6134,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4415,(R Z7772 u110 110),(R u79 Z749 79)⟩,⟨Z1817,Z5425,Z1817,Z1817⟩,⟨Z2687,Z6272,Z2687,Z2687⟩,⟨Z3445,(R Z7045 u82 82),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z152,Z3684,(R Z7218 u82 82),Z152⟩,⟨Z1148,Z4720,Z1148,Z1148⟩,⟨(R u104 (R Z2082 u72 72) 104),Z5703,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨Z2966,(R Z6504 u30 30),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z450 65),Z3861,Z7374,(R u65 Z450 65)⟩,⟨Z1341,(R Z4879 u72 72),Z1341,Z1341⟩,⟨Z2319,(R Z5962 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3127 63),(R Z6659 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4092,(R Z7650 u118 118),(R u108 Z611 108)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5032,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2540 113),(R Z6163 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3270 63),Z6809,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4468,(R Z7852 u118 118),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5505,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u113 Z2744 113),Z6311,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3495,Z7079,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3560,(R (R Z7124 u30 30) u110 110),(R u65 Z21 65)⟩,⟨(R Z939 u20 20),Z4573,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1905,Z5556,Z1905,Z1905⟩,⟨(R u127 Z2834 127),Z6410,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3745,(R (R (R Z7246 u30 30) u82 82) u118 118),(R u65 Z233 65)⟩,⟨Z1254,(R Z4753 u72 72),Z1254,Z1254⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5782,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u106 Z3010 106),Z6546,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z497,(R Z3976 u72 72),Z7445,Z497⟩,⟨Z1397,Z4953,Z1397,Z1397⟩,⟨(R Z2370 u42 42),(R Z6015 u110 110),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3194,(R Z6702 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z684,Z4174,(R Z7702 u30 30),Z684⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5105,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6202 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3326,Z6842,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,Z7151,(R u1 Z43 1)⟩,⟨(R u84 Z1006 84),Z4620,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 (R u70 Z1954 70) 104),Z5585,(R u104 (R u70 Z1954 70) 104),(R u104 (R u70 Z1954 70) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6452 u30 30),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3773,(R (R Z7279 u82 82) u110 110),(R u15 Z309 15)⟩,⟨Z1288,(R Z4818 u72 72),Z1288,Z1288⟩,⟨(R u108 Z2225 108),Z5811,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3062 127),Z6572,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4020 u72 72),(R Z7578 u30 30),(R u79 Z544 79)⟩,⟨(R u84 Z1435 84),Z4981,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2478 u40 40),Z6110,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3234 63),(R Z6746 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4381,(R (R Z7732 u30 30) u118 118),(R u15 Z731 15)⟩,⟨Z1786,Z5163,Z1786,Z1786⟩,⟨Z2658,(R Z6231 u82 82),Z2658,Z2658⟩,⟨Z3399,(R Z6878 u110 110),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R Z7189 u82 82),(R u65 Z115 65)⟩,⟨(R Z1072 u86 86),Z4692,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2059 104),Z5648,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u49 Z2932 49),Z6484,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z406,Z3830,Z7331,Z406⟩,⟨Z1318,(R Z4862 u72 72),Z1318,Z1318⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5864,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u108 Z3107 108),Z6607,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z593,Z4068,Z7631,Z593⟩,⟨Z1492,Z5017,Z1492,Z1492⟩,⟨(R u113 Z2526 113),Z6139,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),Z6769,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4430,(R Z7791 u110 110),(R u79 Z753 79)⟩,⟨Z1828,Z5442,Z1828,Z1828⟩,⟨(R u84 Z2692 84),Z6284,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3455,(R Z7052 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3701,(R Z7226 u82 82),(R Z165 u20 20)⟩,⟨(R (R Z1154 u24 24) u31 31),Z4730,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2102,Z5757,Z2102,Z2102⟩,⟨(R Z2986 u42 42),(R (R Z6518 u30 30) u110 110),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z460,Z3866,Z7420,Z460⟩,⟨(R Z1366 u31 31),(R Z4894 u72 72),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2340,Z5968,Z2340,Z2340⟩,⟨(R u127 Z3151 127),Z6664,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4104,(R Z7658 u118 118),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5042,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),(R Z6170 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6819,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4492,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 Z1859 108),Z5517,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u22 Z2757 22),Z6320,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3503,Z7097,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,Z7128,(R u65 Z25 65)⟩,⟨(R u84 Z948 84),Z4577,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1920,Z5562,Z1920,Z1920⟩,⟨(R u127 Z2846 127),Z6416,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u70 Z282 70),Z3756,(R (R Z7253 u82 82) u110 110),(R u70 Z282 70)⟩,⟨Z1261,(R Z4763 u72 72),Z1261,Z1261⟩,⟨(R (R u106 Z2187 106) u110 110),Z5786,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3019 63),(R Z6556 u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z3994 u72 72),Z7465,(R u106 Z503 106)⟩,⟨Z1404,Z4964,Z1404,Z1404⟩,⟨Z2401,Z6020,Z2401,Z2401⟩,⟨(R Z3202 u30 30),Z6707,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u70 Z702 70),Z4186,(R Z7709 u30 30),(R u70 Z702 70)⟩,⟨(R Z1734 u42 42),Z5117,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2622 113),(R Z6211 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3335,Z6847,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R Z7169 u110 110),(R u65 Z63 65)⟩,⟨(R u84 Z1016 84),Z4634,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1989,Z5611,Z1989,Z1989⟩,⟨(R u88 Z2892 88),Z6458,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z320 15),Z3797,(R (R (R Z7288 u82 82) u110 110) u118 118),(R u15 Z320 15)⟩,⟨Z1296,(R Z4823 u72 72),Z1296,Z1296⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5816,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3073,(R Z6587 u110 110),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z555 79),(R Z4032 u72 72),(R Z7587 u30 30),(R u79 Z555 79)⟩,⟨Z1467,Z4987,Z1467,Z1467⟩,⟨(R u108 Z2499 108),Z6120,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u63 Z3241 63),(R Z6751 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4400,Z7740,(R (R u15 Z741 15) u31 31)⟩,⟨Z1791,Z5186,Z1791,Z1791⟩,⟨(R Z2671 u20 20),Z6244,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3418,(R Z6883 u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3663,(R Z7194 u82 82),(R u65 Z126 65)⟩,⟨(R (R (R u22 (R Z1097 u6 6) 22) u24 24) u30 30),Z4704,(R (R (R u22 (R Z1097 u6 6) 22) u24 24) u30 30),(R (R (R u22 (R Z1097 u6 6) 22) u24 24) u30 30)⟩,⟨(R u104 Z2067 104),Z5663,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u113 Z2947 113),Z6490,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3843,(R Z7345 u30 30),(R u1 Z424 1)⟩,⟨Z1326,(R Z4866 u72 72),Z1326,Z1326⟩,⟨(R u108 Z2288 108),Z5870,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u108 Z3113 108),Z6618,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u108 Z601 108),Z4082,(R Z7640 u30 30),(R u108 Z601 108)⟩,⟨Z1496,Z5021,Z1496,Z1496⟩,⟨(R u113 Z2530 113),Z6148,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),Z6781,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z758,Z4448,Z7805,Z758⟩,⟨(R u108 Z1846 108),Z5467,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2701 49),Z6292,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3463,(R Z7066 u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3716,(R Z7230 u82 82),(R Z189 u72 72)⟩,⟨(R u88 Z1161 88),(R Z4737 u72 72),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2108 u42 42),Z5762,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2991 u42 42),(R Z6524 u30 30),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z480,Z3876,Z7425,Z480⟩,⟨Z1375,(R Z4899 u72 72),Z1375,Z1375⟩,⟨(R Z2345 u110 110),Z5982,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3162 127),Z6670,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4110,(R Z7665 u118 118),(R u79 Z645 79)⟩,⟨(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32),Z5047,(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32)⟩,⟨(R u49 Z2548 49),(R Z6182 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3295 127),(R Z6827 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4502,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1871,Z5530,Z1871,Z1871⟩,⟨(R u22 Z2768 22),(R Z6334 u110 110),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3519,Z7106,Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34358 ok34358)
