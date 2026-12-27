import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s21036 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 134155384815724) (lf 90119) (lf 90119)) (node (lf 102266125508746) (lf 111057922768932) (lf 102266125508746) (lf 102266125508746)) (lf 14631469212) (lf 3162407)) (node (node (lf 13624270987) (lf 8560136001704948105224) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669479) (lf 8560172053591711318066) (lf 135802102669479) (lf 135802102669479)) (lf 136904835899561) (lf 131952670539816)) (node (node (lf 117108525670547) (lf 828739304498331660) (lf 117108525670547) (lf 117108525670547)) (lf 125358554259588) (lf 13724936103172250681428) (lf 1004396184787566604)) (node (node (lf 1564827) (lf 7231970434992514236436) (lf 1564827) (lf 1564827)) (lf 12470512453668972421138) (lf 16846315707) (lf 122606955888682))) (node (node (node (lf 4630618117) (lf 6567707497755597504520) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 1044928579018031146) (lf 26941055082509) (lf 26941055082509)) (lf 1925351) (lf 3318163)) (node (node (lf 95118293049483) (lf 1098953083654602760) (lf 95118293049483) (lf 95118293049483)) (node (lf 136351858475176) (lf 7305757431078695960632) (lf 136351858475176) (lf 136351858475176)) (lf 15772246187) (lf 100067101294636)) (node (node (lf 14429905047) (lf 7748542315054057996300) (lf 14429905047) (lf 14429905047)) (lf 7046995977) (lf 8121147507) (lf 1098983321835044876)) (node (node (lf 6912663591) (lf 909808495837659156) (lf 6912663591) (lf 6912663591)) (lf 64327135158293) (lf 17249050813) (lf 945860937054306354))) (node (node (node (lf 9597689991) (lf 909801896485879816) (lf 9597689991) (lf 9597689991)) (node (lf 60475958411278) (lf 891813885987192880) (lf 60475958411278) (lf 60475958411278)) (lf 15638241477) (lf 85771570872336)) (node (node (lf 927820697673220230) (lf 846753699786424332) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 138001260109979) (lf 7748515319844572790844) (lf 138001260109979) (lf 138001260109979)) (lf 16040943823) (lf 2031736)) (node (node (lf 12550627475) (lf 81371108507668) (lf 12550627475) (lf 12550627475)) (lf 128656686538890) (lf 576527280676700264) (lf 122605479493652)) (node (node (lf 26940786663433) (lf 93465736462372) (lf 26940786663433) (lf 26940786663433)) (lf 134704470204565) (lf 2023647) (lf 105015977803836))) (node (node (node (lf 92918464454789) (lf 1044909887320358920) (lf 92918464454789) (lf 92918464454789)) (node (lf 1378164162030886930) (lf 1098986069003108400) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 16040911015) (lf 1277980)) (node (node (lf 5570207763) (lf 9002776796880513089548) (lf 5570207763) (lf 5570207763)) (node (lf 139100905906333) (lf 1098986069003436100) (lf 139100905906333) (lf 139100905906333)) (lf 7986896979) (lf 122604673695752)) (node (node (lf 10805813389) (lf 81371108605972) (lf 10805813389) (lf 10805813389)) (lf 13893165199) (lf 16712114361) (lf 860288695038050342)) (node (node (lf 128105521160359) (lf 909830483788398628) (lf 128105521160359) (lf 128105521160359)) (lf 2031828) (lf 3187075) (lf 108864469827654)))) (node (node (node (node (lf 1138821) (lf 630578717843881992) (lf 1138821) (lf 1138821)) (node (lf 128655344099466) (lf 134148204101668) (lf 128655344099466) (lf 128655344099466)) (lf 16913170588) (lf 3326257)) (node (node (lf 7453250302387237781643) (lf 7748515291257270468616) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135801968320663) (lf 7748524321546269409330) (lf 135801968320663) (lf 135801968320663)) (lf 1080992019110461608) (lf 116559507521576)) (node (node (lf 116558232961156) (lf 7748479264659274694668) (lf 116558232961156) (lf 116558232961156)) (lf 6912925767) (lf 139104933028083) (lf 860288693293219852)) (node (node (lf 1564815) (lf 846758101054357524) (lf 1564815) (lf 1564815)) (lf 133605361361107) (lf 9298289549712696230074) (lf 105015977410608))) (node (node (node (lf 9463472261) (lf 7305577260705321746440) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416781) (lf 828755797172748330) (lf 59926672416781) (lf 59926672416781)) (lf 1876069) (lf 3309923)) (node (node (lf 6346382602072256233604) (lf 6789068428839538032652) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16644513960) (lf 7305793459875714990136) (lf 16644513960) (lf 16644513960)) (lf 7584194661) (lf 131952938975276)) (node (node (lf 3758276628) (lf 9002956940865608237068) (lf 3758276628) (lf 3758276628)) (lf 6979878920) (lf 16712130803) (lf 105013292957716)) (node (node (lf 127004935774343) (lf 1098959680724369428) (lf 127004935774343) (lf 127004935774343)) (lf 1745107) (lf 1007735) (lf 860290895269298232))) (node (node (node (lf 11208351879) (lf 1098953083654012936) (lf 11208351879) (lf 11208351879)) (node (lf 3288670225) (lf 101162317971504) (lf 3288670225) (lf 3288670225)) (lf 7986815079) (lf 8855193839290336739344)) (node (node (lf 26389420032012) (lf 945832893064970252) (lf 26389420032012) (lf 26389420032012)) (node (lf 9224227824150620029082) (lf 891816087560699964) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 62129856946281) (lf 116560447045686)) (node (node (lf 14698373275) (lf 747678909252026388) (lf 14698373275) (lf 14698373275)) (lf 5033730061) (lf 576527280542384184) (lf 12818186276)) (node (node (lf 57727112241161) (lf 108856349163556) (lf 57727112241161) (lf 57727112241161)) (lf 14430134471) (lf 9445859000902036996286) (lf 909834889686761540))) (node (node (node (lf 92368171745412) (lf 7453286321284087955464) (lf 92368171745412) (lf 92368171745412)) (node (lf 102266796662930) (lf 1098987168514752560) (lf 102266796662930) (lf 102266796662930)) (lf 1908841) (lf 113260167282716)) (node (node (lf 12013707411) (lf 891789696731316236) (lf 12013707411) (lf 12013707411)) (node (lf 1135011022429847708) (lf 9002956972751445442630) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 16846332147) (lf 882810539452432392)) (node (node (lf 12684861589) (lf 7305712375291212873748) (lf 12684861589) (lf 12684861589)) (lf 1687696) (lf 16712016057) (lf 945860936248999974)) (node (node (lf 127555698237606) (lf 909834881834975268) (lf 127555698237606) (lf 127555698237606)) (lf 14698569931) (lf 3178765) (lf 1044946177043005514)))) (node (node (node (node (lf 1204363) (lf 7453115184498247565320) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 9002812839971183280166) (lf 26941055131661) (lf 26941055131661)) (lf 942181) (lf 3162439)) (node (node (lf 1140957189) (lf 9002902895471056437256) (lf 1140957189) (lf 1140957189)) (node (lf 9076653869361651826838) (lf 909824988512075826) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1925227) (lf 136350717116456)) (node (node (lf 188435) (lf 7748515293456293724172) (lf 188435) (lf 188435)) (lf 118211393151111) (lf 136905641205973) (lf 1004411577950584844)) (node (node (lf 1315075283132653572) (lf 8560172037099036901396) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 1089990970954121427) (lf 68727329366077) (lf 115461539381296))) (node (node (node (lf 13221601413) (lf 9002677715489687502856) (lf 13221601413) (lf 13221601413)) (node (lf 59927477723149) (lf 9002920928561263624234) (lf 59927477723149) (lf 59927477723149)) (lf 7047258149) (lf 3342701)) (node (node (lf 774704907278172292) (lf 7453151215494289850380) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 32439015923739) (lf 9002893914660080746552) (lf 32439015923739) (lf 32439015923739)) (lf 110016824881924623630630956) (lf 116560447045686)) (node (node (lf 1946378251) (lf 765693303332306964) (lf 1946378251) (lf 1946378251)) (lf 7181393995) (lf 16577880279) (lf 1004410478975811604)) (node (node (lf 1035927981128999046) (lf 909818389160312868) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 14295916741) (lf 2105591) (lf 1004411580903374904))) (node (node (node (lf 13356032135) (lf 765686706665242632) (lf 13356032135) (lf 13356032135)) (node (lf 62125695672361) (lf 909830483788398640) (lf 62125695672361) (lf 62125695672361)) (lf 7986798663) (lf 9150359758868735950864)) (node (node (lf 9731956873) (lf 7453232280287582666764) (lf 9731956873) (lf 9731956873)) (node (lf 33539064438813) (lf 9002902928456405270596) (lf 33539064438813) (lf 33539064438813)) (lf 576522882093252656) (lf 860264503768612872)) (node (node (lf 32987295203348) (lf 765693307761541140) (lf 32987295203348) (lf 32987295203348)) (lf 7248314380) (lf 16712130793) (lf 122608700391460)) (node (node (lf 31338833158153) (lf 882803388063301668) (lf 31338833158153) (lf 31338833158153)) (lf 16577650839) (lf 8658034801) (lf 1044942878508122180))) (node (node (node (lf 2885787659) (lf 7231952413996934955016) (lf 2885787659) (lf 2885787659)) (node (lf 1089973376620322962) (lf 115455969345584) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 7584161833) (lf 94569274638376)) (node (node (lf 12013756563) (lf 76973062094860) (lf 12013756563) (lf 12013756563)) (node (lf 1564855) (lf 945866979670638666) (lf 1564855) (lf 1564855)) (lf 16577880243) (lf 1004418174752014344)) (node (node (lf 221199) (lf 9002812830075578630164) (lf 221199) (lf 221199)) (lf 1728595) (lf 8389615707) (lf 1098983323579875366)) (node (node (lf 1400875) (lf 1098986069003108388) (lf 1400875) (lf 1400875)) (lf 16846119067) (lf 3293461) (lf 1099000918181838922)))) (node (node (node (node (lf 1409359877) (lf 9002641686692668473352) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964965) (lf 828755793683021866) (lf 59926403964965) (lf 59926403964965)) (lf 1594336947366314084) (lf 3227987)) (node (node (lf 3020136461) (lf 945830695786921992) (lf 3020136461) (lf 3020136461)) (node (lf 8120639543) (lf 1044932977333436466) (lf 8120639543) (lf 8120639543)) (lf 16040943819) (lf 1409068)) (node (node (lf 12282159251) (lf 7748524300655548481548) (lf 12282159251) (lf 12282159251)) (lf 126458200121478) (lf 1117027414004498644) (lf 1004418175020449804)) (node (node (lf 1315106069726666756) (lf 8560181044298291658772) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 1089990970954113170) (lf 139105067245757) (lf 860290894866645042))) (node (node (node (lf 1543577607) (lf 828737101985251336) (lf 1543577607) (lf 1543577607)) (node (lf 103365704237196) (lf 97863783039024) (lf 103365704237196) (lf 103365704237196)) (lf 7852564549) (lf 3309941)) (node (node (lf 9731956875) (lf 747674506507878412) (lf 9731956875) (lf 9731956875)) (node (lf 103916399583387) (lf 9002920936257845018680) (lf 103916399583387) (lf 103916399583387)) (lf 909391) (lf 1736788)) (node (node (lf 10537361555) (lf 882786895388770324) (lf 10537361555) (lf 10537361555)) (lf 120410416439435) (lf 16577650871) (lf 945860935041040404)) (node (node (lf 31338833174565) (lf 846770192460890148) (lf 31338833174565) (lf 31338833174565)) (lf 1745045) (lf 2056439) (lf 1098983324787834936))) (node (node (node (lf 73735) (lf 882780298319101960) (lf 73735) (lf 73735)) (node (lf 1466419) (lf 909834881834975280) (lf 1466419) (lf 1466419)) (lf 16577798375) (lf 136349106503696)) (node (node (lf 10805715081) (lf 7231889365801174908940) (lf 10805715081) (lf 10805715081)) (node (lf 1423205656064000028) (lf 945863681135755332) (lf 1423205656064000028) (lf 1423205656064000028)) (lf 140753663541480) (lf 122604673597448)) (node (node (lf 103914386186381) (lf 882786895388868628) (lf 103914386186381) (lf 103914386186381)) (lf 13893198023) (lf 17249018101) (lf 127556167467044)) (node (node (lf 57728186064937) (lf 1044936275599491108) (lf 57728186064937) (lf 57728186064937)) (lf 1753300) (lf 17249050865) (lf 909835989198389318))) (node (node (node (lf 10403029131) (lf 7231970428395444469768) (lf 10403029131) (lf 10403029131)) (node (lf 531455546046595094) (lf 7231952437086679138354) (lf 531455546046595094) (lf 531455546046595094)) (lf 132506789404841) (lf 1376296)) (node (node (lf 1220629) (lf 7231952416195958210572) (lf 1220629) (lf 1220629)) (node (lf 15302557893) (lf 1098989367538319434) (lf 15302557893) (lf 15302557893)) (lf 9224480056519836713138) (lf 860268902083624972)) (node (node (lf 1319055) (lf 7453313349478921994260) (lf 1319055) (lf 1319055)) (lf 12470512453668972429395) (lf 16980599019) (lf 882810541734133802)) (node (node (lf 102815948431499) (lf 108858899480612) (lf 102815948431499) (lf 102815948431499)) (lf 14698586269) (lf 3227941) (lf 127556167499880))))) (node (node (node (node (node (lf 155659) (lf 5460866824533992112136) (lf 155659) (lf 155659)) (node (lf 128655344107691) (lf 1098989367538040868) (lf 128655344107691) (lf 128655344107691)) (lf 138553096568988) (lf 3162411)) (node (node (lf 11476885643) (lf 846751503984590856) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669463) (lf 882803390747803698) (lf 135802102669463) (lf 135802102669463)) (lf 136905372803241) (lf 100066832859176)) (node (node (lf 117108525670533) (lf 9002839847275296391180) (lf 117108525670533) (lf 117108525670533)) (lf 1630279) (lf 13724918087124272316500) (lf 105012756086796)) (node (node (lf 1826971) (lf 7305757411287486660628) (lf 1826971) (lf 1826971)) (lf 120410953392339) (lf 16846250203) (lf 1098983323848310826))) (node (node (node (lf 2483200005) (lf 6789068426640514777096) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416805) (lf 93465736511530) (lf 59926672416805) (lf 59926672416805)) (lf 1990887) (lf 3162467)) (node (node (lf 86321394720901) (lf 666609713080860684) (lf 86321394720901) (lf 86321394720901)) (node (lf 16644513974) (lf 7453331383668640809016) (lf 16644513974) (lf 16644513974)) (lf 1126030764498567338) (lf 113261241024556)) (node (node (lf 963870385950048390) (lf 9002920912068589207564) (lf 963870385950048390) (lf 963870385950048390)) (lf 6979895364) (lf 8121147495) (lf 1099000914021089292)) (node (node (lf 10847144912192706764806) (lf 9002920916466635718676) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 64327135043605) (lf 16980549821) (lf 1044940128856637490))) (node (node (node (lf 10134560903) (lf 945830694041714696) (lf 10134560903) (lf 10134560903)) (node (lf 3288703017) (lf 909828284765110320) (lf 3288703017) (lf 3288703017)) (lf 16443547845) (lf 6346436645261274316816)) (node (node (lf 1187857) (lf 882782497342259212) (lf 1187857) (lf 1187857)) (node (lf 138001260044443) (lf 8560172059089269456956) (lf 138001260044443) (lf 138001260044443)) (lf 16040911055) (lf 2064508)) (node (node (lf 14698111123) (lf 1098959680723779604) (lf 14698111123) (lf 14698111123)) (lf 128657491845258) (lf 576527280676700216) (lf 1098983322371915796)) (node (node (lf 57727649128487) (lf 101158828245028) (lf 57727649128487) (lf 57727649128487)) (lf 1761367) (lf 2023615) (lf 1098983325056270396))) (node (node (node (lf 756683911430455428) (lf 74774038839304) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102816619585683) (lf 945864778902454320) (lf 102816619585683) (lf 102816619585683)) (lf 16577781959) (lf 113260167282716)) (node (node (lf 5570453523) (lf 828739301008605196) (lf 5570453523) (lf 5570453523)) (node (lf 103916332482716) (lf 7748542346939895201862) (lf 103916332482716) (lf 103916332482716)) (lf 8255332435) (lf 860285394489851912)) (node (node (lf 12684894365) (lf 1098959680723877908) (lf 12684894365) (lf 12684894365)) (lf 8781650092016033906830) (lf 17249018089) (lf 860290894061338662)) (node (node (lf 128104447402121) (lf 1044938474622779428) (lf 128104447402121) (lf 128104447402121)) (lf 1794139) (lf 3195139) (lf 122608834936902)))) (node (node (node (node (lf 1204357) (lf 6789032397843495747592) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 828753594659766310) (lf 1417261) (lf 1417261)) (lf 1827035) (lf 3162419)) (node (node (lf 1155085) (lf 882780301003620360) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 9002902918560800620594) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1117020816129425576) (lf 117659019165736)) (node (node (lf 954848892909928580) (lf 846753703007846412) (lf 954848892909928580) (lf 954848892909928580)) (lf 5839052807) (lf 136905641320661) (lf 860290892316508172)) (node (node (lf 8191210140627507527822) (lf 7305793440084505690132) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 133605361377491) (lf 2072701) (lf 107764957872176))) (node (node (node (lf 10000343173) (lf 7453151213295266594824) (lf 10000343173) (lf 10000343173)) (node (lf 33538124849165) (lf 846770195682263082) (lf 33538124849165) (lf 33538124849165)) (lf 7315726437) (lf 3342691)) (node (node (lf 702640716170477700) (lf 6936642381429482881036) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1531963) (lf 7453367412465659838520) (lf 1531963) (lf 1531963)) (lf 8389533805) (lf 136350985551916)) (node (node (lf 3758276616) (lf 1044912086612508684) (lf 3758276616) (lf 3758276616)) (lf 1663051) (lf 16712130791) (lf 860285395295158292)) (node (node (lf 100066833784966) (lf 91262686642212) (lf 100066833784966) (lf 100066833784966)) (lf 14295916741) (lf 974959) (lf 882810542673657912))) (node (node (node (lf 13355835527) (lf 747672308155727880) (lf 13355835527) (lf 13355835527)) (node (lf 7583703081) (lf 1098979471933243440) (lf 7583703081) (lf 7583703081)) (lf 7047274567) (lf 94567664025616)) (node (node (lf 26389420032008) (lf 1044912086343516172) (lf 26389420032008) (lf 26389420032008)) (node (lf 9224227824150619963546) (lf 909830486070214716) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 70926084186217) (lf 117659958689846)) (node (node (lf 8043618171440365453450) (lf 9002758786880050085908) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 7315480589) (lf 136905775554793) (lf 105015708942372)) (node (node (lf 31339370061861) (lf 111055640854564) (lf 31339370061861) (lf 31339370061861)) (lf 14430134423) (lf 8658067577) (lf 1004413780731969604))) (node (node (node (lf 92368641532038) (lf 7748434226463977652232) (lf 92368641532038) (lf 92368641532038)) (node (lf 133053390700723) (lf 945866977925742640) (lf 133053390700723) (lf 133053390700723)) (lf 66528037642343) (lf 138548935098396)) (node (node (lf 14161191059) (lf 909804095509233676) (lf 14161191059) (lf 14161191059)) (node (lf 1135011022429847708) (lf 1044943972449714246) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 16443662547) (lf 1004410478170505224)) (node (node (lf 12684861581) (lf 7453286327881157722132) (lf 12684861581) (lf 12684861581)) (lf 16107815056) (lf 9445854497302812360888) (lf 1044940128051331110)) (node (node (lf 127554691580040) (lf 945863679390810148) (lf 127554691580040) (lf 127554691580040)) (lf 14698569883) (lf 3293453) (lf 111063493083210)))) (node (node (node (node (lf 80273610948740) (lf 7748263089678137262088) (lf 80273610948740) (lf 80273610948740)) (node (lf 59926672416811) (lf 8560118003799113007142) (lf 59926672416811) (lf 59926672416811)) (lf 876647) (lf 3211591)) (node (node (lf 24740957921293) (lf 7748542312855034740744) (lf 24740957921293) (lf 24740957921293)) (node (lf 9076653868811560468630) (lf 9002920932959310135346) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7315742795) (lf 138549740404776)) (node (node (lf 188423) (lf 8560172032700990390284) (lf 188423) (lf 188423)) (lf 126458200178887) (lf 139104664461525) (lf 909832137485139980)) (node (node (lf 1315106069726691365) (lf 882786898073387028) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 981902380739747986) (lf 576529479968325692) (lf 127556167467056))) (node (node (node (lf 13221666949) (lf 747672307484622856) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059277) (lf 1044928579286925354) (lf 103915460059277) (lf 103915460059277)) (lf 7852630117) (lf 3285391)) (node (node (lf 774704907479523460) (lf 8559955859918876213260) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 549472143847800858) (lf 8560181064089500958776) (lf 549472143847800858) (lf 549472143847800858)) (lf 1957999) (lf 1523770)) (node (node (lf 3959660571) (lf 81367081975828) (lf 3959660571) (lf 3959660571)) (lf 58829979607051) (lf 16577880247) (lf 891817739512496148)) (node (node (lf 126456052375686) (lf 1044926379994693668) (lf 126456052375686) (lf 126456052375686)) (lf 16443416787) (lf 2105583) (lf 945860937456959544))) (node (node (node (lf 7305658333200028598407) (lf 765686710691774472) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62125695672337) (lf 1044938474622779440) (lf 62125695672337) (lf 62125695672337)) (lf 7986798631) (lf 1179664)) (node (node (lf 88520417976457) (lf 8560036924712169029644) (lf 88520417976457) (lf 88520417976457)) (node (lf 68723570860061) (lf 7748542345840383574084) (lf 68723570860061) (lf 68723570860061)) (lf 576522882093219888) (lf 860268901815189512)) (node (node (lf 32987295203340) (lf 9002776801278559600660) (lf 32987295203340) (lf 32987295203340)) (lf 1695823) (lf 136905775456441) (lf 108864469516324)) (node (node (lf 57728185999397) (lf 846777889042399268) (lf 57728185999397) (lf 57728185999397)) (lf 9076798001593970114710) (lf 1056889) (lf 107764958199876))) (node (node (node (lf 5033271307) (lf 7305739390291907379208) (lf 5033271307) (lf 5033271307)) (node (lf 1499191) (lf 1098993765584617520) (lf 1499191) (lf 1499191)) (lf 8121032745) (lf 9150359772062875484200)) (node (node (lf 14161240211) (lf 8560090967907697573900) (lf 14161240211) (lf 14161240211)) (node (lf 1613893) (lf 9002956974950468698186) (lf 1613893) (lf 1613893)) (lf 16846315731) (lf 1044940126038065160)) (node (node (lf 188431) (lf 6936804515414115024916) (lf 188431) (lf 188431)) (lf 63227757764691) (lf 8389615675) (lf 105014769352746)) (node (node (lf 3959775243) (lf 909835981346619428) (lf 3959775243) (lf 3959775243)) (lf 138003407790235) (lf 3326229) (lf 1044950575089516626)))) (node (node (node (node (lf 2483101701) (lf 666607514057605128) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723179) (lf 846770192460939306) (lf 59927477723179) (lf 59927477723179)) (lf 1892581) (lf 3277139)) (node (node (lf 80999653353768227677749252) (lf 9002956938666584981512) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8120639529) (lf 9003056040948131495986) (lf 8120639529) (lf 8120639529)) (lf 16040943787) (lf 113261241024556)) (node (node (lf 14429642899) (lf 8560181039900245147660) (lf 14429642899) (lf 14429642899)) (lf 7047012421) (lf 1135041812513980628) (lf 1044940126306500620)) (node (node (lf 1368103) (lf 891794097328144404) (lf 1368103) (lf 1368103)) (lf 1744981) (lf 16980598973) (lf 882810542271004722))) (node (node (node (lf 2617319431) (lf 846751500763168776) (lf 2617319431) (lf 2617319431)) (node (lf 103365704237196) (lf 1098976173398310960) (lf 103365704237196) (lf 103365704237196)) (lf 7852564517) (lf 3342709)) (node (node (lf 9731956871) (lf 765688905285795852) (lf 9731956871) (lf 9731956871)) (node (lf 138001394393259) (lf 9003056044246666379320) (lf 138001394393259) (lf 138001394393259)) (lf 16175194347) (lf 1753174)) (node (node (lf 10537361547) (lf 891794094777729044) (lf 10537361547) (lf 10537361547)) (lf 129206509461643) (lf 9150697582724241866934) (lf 1044940126843371540)) (node (node (lf 22542605918217) (lf 882798990016725028) (lf 22542605918217) (lf 22542605918217)) (lf 16443416773) (lf 2056431) (lf 882810542942093372))) (node (node (node (lf 139273) (lf 891787497708060680) (lf 139273) (lf 139273)) (node (lf 63225878470707) (lf 945863679390810160) (lf 63225878470707) (lf 63225878470707)) (lf 15638257863) (lf 92369446043676)) (node (node (lf 720655664502898824) (lf 7305676342096147333132) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 103916399599773) (lf 9002956971651933814852) (lf 103916399599773) (lf 103916399599773)) (lf 1990771) (lf 860278797419986952)) (node (node (lf 10537361549) (lf 891794094777827348) (lf 10537361549) (lf 10537361549)) (lf 16040714443) (lf 141303956283577) (lf 12818677796)) (node (node (lf 57727649128457) (lf 101162317971492) (lf 57727649128457) (lf 57727649128457)) (lf 16644751572) (lf 17249018097) (lf 945864786217418822))) (node (node (node (lf 11476770955) (lf 7305757404690416893960) (lf 11476770955) (lf 11476770955)) (node (lf 101717107957927) (lf 7305793456577180106802) (lf 101717107957927) (lf 101717107957927)) (lf 136904835915945) (lf 113260972589096)) (node (node (lf 5704425491) (lf 7305739392490930634764) (lf 5704425491) (lf 5704425491)) (node (lf 14228693124) (lf 1098993765584830546) (lf 14228693124) (lf 14228693124)) (lf 2007157) (lf 1004384090159480844)) (node (node (lf 1564833) (lf 7748461254658811691028) (lf 1564833) (lf 1564833)) (lf 12470404365078758055954) (lf 16980599003) (lf 891817740988891178)) (node (node (lf 129205167038635) (lf 1098987168514752548) (lf 129205167038635) (lf 129205167038635)) (lf 16980336797) (lf 3260709) (lf 1099005865245966440))))) (node (node (node (node (node (lf 1161938600137375748) (lf 630578717038575624) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 128654404575370) (lf 127550597431332) (lf 128654404575370) (lf 128654404575370)) (lf 16913219740) (lf 3178801)) (node (node (lf 13624369291) (lf 9002857859474782650376) (lf 13624369291) (lf 13624369291)) (node (lf 100617327796375) (lf 9002893911361545863218) (lf 100617327796375) (lf 100617327796375)) (lf 1117024664621465828) (lf 102265856147496)) (node (node (lf 85771907383428) (lf 7231970430594467725324) (lf 85771907383428) (lf 85771907383428)) (lf 5839118407) (lf 13724936101522781798484) (lf 860285394758287372)) (node (node (lf 1237135) (lf 7453331363877431509012) (lf 1237135) (lf 1237135)) (lf 133605092925651) (lf 16846250171) (lf 105015306240048))) (node (node (node (lf 4630683653) (lf 6936642379230459625480) (lf 4630683653) (lf 4630683653)) (node (lf 33538393350157) (lf 7231925411090868355114) (lf 33538393350157) (lf 33538393350157)) (lf 1990891) (lf 3195235)) (node (node (lf 95117487743109) (lf 666609713886167052) (lf 95117487743109) (lf 95117487743109)) (node (lf 136351858475176) (lf 8560136028093227171896) (lf 136351858475176) (lf 136351858475176)) (lf 7584194667) (lf 116559775957036)) (node (node (lf 3825377289) (lf 8560235083095773691916) (lf 3825377289) (lf 3825377289)) (lf 4698177544) (lf 8121147479) (lf 860278798225293332)) (node (node (lf 100616656707719) (lf 1044916484659019796) (lf 100616656707719) (lf 100616656707719)) (lf 46734747664404) (lf 1153060609606975676) (lf 105015306715186))) (node (node (node (lf 11208302727) (lf 1044909887320260616) (lf 11208302727) (lf 11208302727)) (node (lf 3288702993) (lf 945857082320945200) (lf 3288702993) (lf 3288702993)) (lf 134155989721284) (lf 92368640737296)) (node (node (lf 26939175837705) (lf 891789696731217932) (lf 26939175837705) (lf 26939175837705)) (node (lf 7010609527555859234970) (lf 882808888305942588) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1080995317913796814) (lf 119860592590926)) (node (node (lf 12550627467) (lf 6936723450620822208532) (lf 12550627467) (lf 12550627467)) (lf 1053962173398212746) (lf 545000433883349048) (lf 105014500835364)) (node (node (lf 31338833174537) (lf 103358119936036) (lf 31338833174537) (lf 31338833174537)) (lf 64877025181718) (lf 1958111) (lf 891820491177246788))) (node (node (node (lf 79174032212100) (lf 1098953083654111240) (lf 79174032212100) (lf 79174032212100)) (node (lf 133603213631667) (lf 1044943972181000240) (lf 133603213631667) (lf 133603213631667)) (lf 16577781927) (lf 100066027552796)) (node (node (lf 10134659219) (lf 846753699786522636) (lf 10134659219) (lf 10134659219)) (node (lf 138551150198956) (lf 9002920943954426413126) (lf 138551150198956) (lf 138551150198956)) (lf 7718199347) (lf 860288693024784392)) (node (node (lf 103914386137229) (lf 6936777493816350752788) (lf 103914386137229) (lf 103914386137229)) (lf 16174932113) (lf 141303956185273) (lf 882810541465698342)) (node (node (lf 128105521160329) (lf 103361341259812) (lf 128105521160329) (lf 128105521160329)) (lf 67076316872730) (lf 3219847) (lf 1098987173548294214)))) (node (node (node (node (lf 1138823) (lf 7231754255613330292744) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 1044926379994775590) (lf 26941055131685) (lf 26941055131685)) (lf 1827031) (lf 3277117)) (node (node (lf 1140957195) (lf 9002893888271801679880) (lf 1140957195) (lf 1140957195)) (node (lf 9076653869361651925158) (lf 7748542335944778924082) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1117024664621465768) (lf 119858042454056)) (node (node (lf 116558702747780) (lf 9002857861673805905932) (lf 116558702747780) (lf 116558702747780)) (lf 12027736550504854511622) (lf 139104933028069) (lf 882810539720867852)) (node (node (lf 10805813393) (lf 7453367392674450538516) (lf 10805813393) (lf 10805813393)) (lf 133605092909203) (lf 68727732084845) (lf 108864469516336))) (node (node (node (lf 13221568645) (lf 8559955857719852957704) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723173) (lf 882798992701292586) (lf 59927477723173) (lf 59927477723173)) (lf 7852597349) (lf 3211625)) (node (node (lf 774698310208405636) (lf 7231790286609372577804) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33539064487979) (lf 8560172056890246201400) (lf 33539064487979) (lf 33539064487979)) (lf 7584194605) (lf 138550008840236)) (node (node (lf 3758260232) (lf 9003056020057410568204) (lf 3758260232) (lf 3758260232)) (lf 6107553867) (lf 16712130775) (lf 860288693830090772)) (node (node (lf 126456052383911) (lf 828753594659684388) (lf 126456052383911) (lf 126456052383911)) (lf 16443416787) (lf 70376932425838) (lf 1004410481391730744))) (node (node (node (lf 11208417415) (lf 6789149491433807593480) (lf 11208417415) (lf 11208417415)) (node (lf 7583703057) (lf 882808885621522480) (lf 7583703057) (lf 7583703057)) (lf 7047274535) (lf 6715389541134645952528)) (node (node (lf 79724190736521) (lf 76973061996556) (lf 79724190736521) (lf 79724190736521)) (node (lf 9224227823600260169882) (lf 1044938474891575356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 62129722695729) (lf 136351656640566)) (node (node (lf 1286173) (lf 6936741465019331723284) (lf 1286173) (lf 1286173)) (lf 7315431437) (lf 16712130805) (lf 105015977410596)) (node (node (lf 26940786647049) (lf 127550328537124) (lf 26940786647049) (lf 26940786647049)) (lf 16577650887) (lf 8658067569) (lf 945863686705791044))) (node (node (node (lf 92368641532036) (lf 9002812823478508863496) (lf 92368641532036) (lf 92368641532036)) (node (lf 133053122240658) (lf 111057922768944) (lf 133053122240658) (lf 133053122240658)) (lf 7584161895) (lf 94569274638376)) (node (node (lf 12013723795) (lf 945832893065068556) (lf 12013723795) (lf 12013723795)) (node (lf 138551150084252) (lf 9003056051943247773766) (lf 138551150084252) (lf 138551150084252)) (lf 16443662515) (lf 891817738707189768)) (node (node (lf 6936696433977169445004) (lf 8560090972305744085012) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 16107815056) (lf 2056315) (lf 105014501408806)) (node (node (lf 1044936279962468488) (lf 1044942872669356068) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 16846119115) (lf 3178773) (lf 122609103372362)))) (node (node (node (node (lf 1089541) (lf 8559919828922833928200) (lf 1089541) (lf 1089541)) (node (lf 33538124898341) (lf 8560172046994641551398) (lf 33538124898341) (lf 33538124898341)) (lf 942183) (lf 3162443)) (node (node (lf 1946296333) (lf 909801898767892488) (lf 1946296333) (lf 1946296333)) (node (lf 1515577) (lf 8560235103986494619698) (lf 1515577) (lf 1515577)) (lf 7315742763) (lf 100067101294636)) (node (node (lf 450583) (lf 882782500026875916) (lf 450583) (lf 450583)) (lf 117661570228358) (lf 9298276040563618513108) (lf 1004413776973873164)) (node (node (lf 10773348923201055662084) (lf 9002893894868871446548) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 1089988771796639890) (lf 576529479565672508) (lf 12818677808))) (node (node (node (lf 882786900221427845) (lf 765686706262540296) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 12617883818) (lf 828760191729549360) (lf 12617883818) (lf 12617883818)) (lf 7315693637) (lf 3178869)) (node (node (lf 139279) (lf 666609717912698892) (lf 139279) (lf 139279)) (node (lf 103916399648939) (lf 891813888537444408) (lf 103916399648939) (lf 103916399648939)) (lf 7584211047) (lf 116560715481146)) (node (node (lf 6107144219) (lf 801722100888141844) (lf 6107144219) (lf 6107144219)) (lf 12175328519692063694858) (lf 16577781975) (lf 909832138022010900)) (node (node (lf 1384489) (lf 93461709930532) (lf 1384489) (lf 1384489)) (lf 1745093) (lf 2105567) (lf 1044940129259290680))) (node (node (node (lf 1122313) (lf 828737101985349640) (lf 1122313) (lf 1122313)) (node (lf 62125695639569) (lf 103361341259824) (lf 62125695639569) (lf 62125695639569)) (lf 6912794663) (lf 100065222246416)) (node (node (lf 9731940489) (lf 9002758782482003574796) (lf 9731940489) (lf 9731940489)) (node (lf 68723570745373) (lf 8560199085085080240196) (lf 68723570745373) (lf 68723570745373)) (lf 16175194345) (lf 1004384089891045384)) (node (node (lf 32987295154188) (lf 828743699055116308) (lf 32987295154188) (lf 32987295154188)) (lf 60478441734158) (lf 16712130745) (lf 122608834625572)) (node (node (lf 57727112224777) (lf 882806686598234148) (lf 57727112224777) (lf 57727112224777)) (lf 16711868629) (lf 1056881) (lf 1098986074036666436))) (node (node (node (lf 5033517067) (lf 8560117987306438590472) (lf 5033517067) (lf 5033517067)) (node (lf 31339772796967) (lf 127550597431344) (lf 31339772796967) (lf 31339772796967)) (lf 108807751488355205487820840) (lf 100066832859176)) (node (node (lf 14161436819) (lf 801717706734059532) (lf 14161436819) (lf 14161436819)) (node (lf 696389) (lf 1044946171472969802) (lf 696389) (lf 696389)) (lf 16846315699) (lf 1098983321566609416)) (node (node (lf 1319067) (lf 7231952420594004721684) (lf 1319067) (lf 1319067)) (lf 63228026200147) (lf 8255135803) (lf 860285396771553322)) (node (node (lf 7181131819) (lf 945864778902454308) (lf 7181131819) (lf 7181131819)) (lf 9224371956382669815962) (lf 3178789) (lf 122609640243282)))) (node (node (node (node (lf 1409392645) (lf 6272559592575707807752) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964941) (lf 882798990016774186) (lf 59926403964941) (lf 59926403964941)) (lf 1925349) (lf 3293523)) (node (node (lf 86321394720907) (lf 1044909887589253128) (lf 86321394720907) (lf 86321394720907)) (node (lf 136901614297257) (lf 1098976173398786098) (lf 136901614297257) (lf 136901614297257)) (lf 16846250187) (lf 116559775957036)) (node (node (lf 12282159239) (lf 891789699281633292) (lf 12282159239) (lf 12282159239)) (lf 4765294601) (lf 1135043461982748884) (lf 105012756578316)) (node (node (lf 3691323431) (lf 9002902902068126203924) (lf 3691323431) (lf 3691323431)) (lf 64327135158341) (lf 17249050869) (lf 1004410480989077554))) (node (node (node (lf 4764803079) (lf 882780298319003656) (lf 4764803079) (lf 4764803079)) (node (lf 12617883788) (lf 846777889042399280) (lf 12617883788) (lf 12617883788)) (lf 6778560549) (lf 3252619)) (node (node (lf 13892722831) (lf 76969035464716) (lf 13892722831) (lf 13892722831)) (node (lf 102816351084699) (lf 1098979471933669432) (lf 102816351084699) (lf 102816351084699)) (lf 16175194343) (lf 1785946)) (node (node (lf 12550643867) (lf 909808493555646484) (lf 12550643867) (lf 12550643867)) (lf 128657491869899) (lf 2039929) (lf 1044957719029415956)) (node (node (lf 57727112241189) (lf 891806189405683748) (lf 57727112241189) (lf 57727112241189)) (lf 14295802005) (lf 2056383) (lf 909832140706365500))) (node (node (node (lf 335881) (lf 909801896485978120) (lf 335881) (lf 335881)) (node (lf 1378133375436873746) (lf 1044942872669356080) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 15638257831) (lf 94568469331996)) (node (node (lf 1204243) (lf 7453250294686092181516) (lf 1204243) (lf 1204243)) (node (lf 139100906021037) (lf 1044942872938086468) (lf 139100906021037) (lf 139100906021037)) (lf 7852679251) (lf 860280996443275272)) (node (node (lf 12684861595) (lf 909808493555744788) (lf 12684861595) (lf 12684861595)) (lf 13893197967) (lf 16712114409) (lf 105014500917286)) (node (node (lf 57728185999369) (lf 882808885621522468) (lf 57728185999369) (lf 57728185999369)) (lf 16644751572) (lf 141304157634800) (lf 1004418178912763974))) (node (node (node (lf 13624254603) (lf 7453331357280361742344) (lf 13624254603) (lf 13624254603)) (node (lf 135802102669491) (lf 7453367409167124955186) (lf 135802102669491) (lf 135802102669491)) (lf 136905372803301) (lf 116559507521576)) (node (node (lf 5704491029) (lf 7453313345080875483148) (lf 5704491029) (lf 5704491029)) (node (lf 15302434948) (lf 1099005860212736104) (lf 15302434948) (lf 15302434948)) (lf 68727597867093) (lf 1004393985764278284)) (node (node (lf 1269911) (lf 828743702544842772) (lf 1269911) (lf 1269911)) (lf 12470512451469814947858) (lf 16980598971) (lf 945860936517435434)) (node (node (lf 129204227498123) (lf 945866977925742628) (lf 129204227498123) (lf 129204227498123)) (lf 16980287645) (lf 3309861) (lf 1099005867393450088))))) (node (node (node (node (node (lf 1106053) (lf 6272523563778688778248) (lf 1106053) (lf 1106053)) (node (lf 1053944578930204810) (lf 1099005860212703268) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 138553096568988) (lf 3244337)) (node (node (lf 13624500363) (lf 7453367386077380771848) (lf 13624500363) (lf 13624500363)) (node (lf 135801968418983) (lf 7453376416366379712562) (lf 135801968418983) (lf 135801968418983)) (lf 9150666052579048063144) (lf 113260972589096)) (node (node (lf 116558702747794) (lf 7453331359479384997900) (lf 116558702747794) (lf 116558702747794)) (lf 6912860231) (lf 13724936103172250566740) (lf 1004400582834143244)) (node (node (lf 1564823) (lf 8560136008302017871892) (lf 1564823) (lf 1564823)) (lf 118211795902611) (lf 16846119099) (lf 105015708942384))) (node (node (node (lf 4630814725) (lf 7231790284410349322248) (lf 4630814725) (lf 4630814725)) (node (lf 59927477755949) (lf 9002812842170206535722) (lf 59927477755949) (lf 59927477755949)) (lf 133056612319460) (lf 3260771)) (node (node (lf 95118293082253) (lf 6567707499954620760076) (lf 95118293082253) (lf 95118293082253)) (node (lf 136351858475176) (lf 846777892263657528) (lf 136351858475176) (lf 136351858475176)) (lf 8389501035) (lf 119858310889516)) (node (node (lf 1476558856) (lf 945832894810177548) (lf 1476558856) (lf 1476558856)) (lf 6979895304) (lf 8121147447) (lf 860280997248581652)) (node (node (lf 127005875314855) (lf 9003056024455457079316) (lf 127005875314855) (lf 127005875314855)) (lf 63777379221524) (lf 1056887) (lf 1098983324385181746))) (node (node (node (lf 13355786375) (lf 74774038741000) (lf 13355786375) (lf 13355786375)) (node (lf 7583703085) (lf 1044936275599491120) (lf 7583703085) (lf 7583703085)) (lf 1892455) (lf 92368640737296)) (node (node (lf 9346788458504) (lf 909804095509135372) (lf 9346788458504) (lf 9346788458504)) (node (lf 9224227824150620029098) (lf 7748524327043827548220) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1974385) (lf 102266795671606)) (node (node (lf 14698111115) (lf 7231871355800711905300) (lf 14698111115) (lf 14698111115)) (lf 7315480645) (lf 576527280676601912) (lf 105014769303588)) (node (node (lf 57728185999399) (lf 107756703318052) (lf 57728185999399) (lf 57728185999399)) (lf 64877025083414) (lf 1958079) (lf 1004411581708681284))) (node (node (node (lf 756683911430455428) (lf 7231925392399170682888) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 133603213598867) (lf 108858899480624) (lf 133603213598867) (lf 133603213598867)) (lf 15503777959) (lf 102265050841116)) (node (node (lf 10403094675) (lf 882782497342357516) (lf 10403094675) (lf 10403094675)) (node (lf 138551150198940) (lf 945864780647383110) (lf 138551150198940) (lf 138551150198940)) (lf 16577896691) (lf 1004403881100640264)) (node (node (lf 10537312397) (lf 7231925398996240449556) (lf 10537312397) (lf 10537312397)) (lf 1966286) (lf 17249018041) (lf 891817740720455718)) (node (node (lf 101166412513416) (lf 891820483057057828) (lf 101166412513416) (lf 101166412513416)) (lf 67076316807194) (lf 3293443) (lf 1099000917913403462)))) (node (node (node (node (lf 1204359) (lf 7305541231908302716936) (lf 1204359) (lf 1204359)) (node (lf 33538393350187) (lf 7231925408891845099558) (lf 33538393350187) (lf 33538393350187)) (lf 1827023) (lf 3350935)) (node (node (lf 1946263563) (lf 891787500258377736) (lf 1946263563) (lf 1946263563)) (node (lf 9076653869361651925142) (lf 8560199075189475590194) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1117024664621449384) (lf 131952670539816)) (node (node (lf 1237015) (lf 7305793435686459179020) (lf 1237015) (lf 1237015)) (lf 127008023109831) (lf 139104933028053) (lf 891817738975625228)) (node (node (lf 10805805200) (lf 7748515297854340235284) (lf 10805805200) (lf 10805805200)) (lf 133605361344659) (lf 70926889558125) (lf 111063492804656))) (node (node (node (lf 10000375941) (lf 666607518889443336) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 891806191956049962) (lf 59926403915789) (lf 59926403915789)) (lf 7047258181) (lf 3244397)) (node (node (lf 774704907479523466) (lf 7305577262904345001996) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 67624059232307) (lf 882806689282687032) (lf 67624059232307) (lf 67624059232307)) (lf 8389500973) (lf 1490998)) (node (node (lf 1269787) (lf 1098955282677858316) (lf 1269787) (lf 1269787)) (lf 7181295691) (lf 16712130743) (lf 882810540257738772)) (node (node (lf 126455112851590) (lf 882796790993436708) (lf 126455112851590) (lf 126455112851590)) (lf 14295916693) (lf 2105595) (lf 891817741928415288))) (node (node (node (lf 13355901063) (lf 8560036922513145774088) (lf 13355901063) (lf 13355901063)) (node (lf 26941055115281) (lf 891816085010481200) (lf 26941055115281) (lf 26941055115281)) (lf 7449927719) (lf 94567664025616)) (node (node (lf 9731956877) (lf 1098955282677268492) (lf 9731956877) (lf 9731956877)) (node (lf 1548349) (lf 891820485607211076) (lf 1548349) (lf 1548349)) (lf 576522882093252712) (lf 136355548954736)) (node (node (lf 33537050976269) (lf 7231889370199221420052) (lf 33537050976269) (lf 33537050976269)) (lf 7248363532) (lf 136905775554745) (lf 107764957872164)) (node (node (lf 57727649128485) (lf 7248150564) (lf 57727649128485) (lf 57727649128485)) (lf 14430036119) (lf 1056893) (lf 1004418178778546244))) (node (node (node (lf 1138699) (lf 6936804508817045258248) (lf 1138699) (lf 1138699)) (node (lf 133053390676114) (lf 1098989367538040880) (lf 133053390676114) (lf 133053390676114)) (lf 8121098345) (lf 6715389554328785485864)) (node (node (lf 14161207443) (lf 1044912086343614476) (lf 14161207443) (lf 14161207443)) (node (lf 1564859) (lf 1098987168515063878) (lf 1564859) (lf 1564859)) (lf 16577880275) (lf 945860934235734024)) (node (node (lf 221207) (lf 801722104780570644) (lf 221207) (lf 221207)) (lf 1966224) (lf 8389615731) (lf 122606687453222)) (node (node (lf 127555698237576) (lf 107759387836452) (lf 127555698237576) (lf 127555698237576)) (lf 14698504347) (lf 3277077) (lf 1098989372571549770)))) (node (node (node (node (lf 872488965) (lf 630578721870413832) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 8560199068592405823526) (lf 24741897609229) (lf 24741897609229)) (lf 942187) (lf 3162451)) (node (node (lf 3020038157) (lf 9002920909869565952008) (lf 3020038157) (lf 3020038157)) (node (lf 3825655849) (lf 945853785531105330) (lf 3825655849) (lf 3825655849)) (lf 7181262891) (lf 102266124582956)) (node (node (lf 712727) (lf 9002893890470824935436) (lf 712727) (lf 712727)) (lf 126457663250566) (lf 1135043461982863572) (lf 945860934504169484)) (node (node (lf 1315106069458231300) (lf 7453376399873705295892) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 1089990970819895442) (lf 16980599029) (lf 134153237332016))) (node (node (node (lf 1105927) (lf 74770012209160) (lf 1105927) (lf 1105927)) (node (lf 11611226252) (lf 882803388063301680) (lf 11611226252) (lf 11611226252)) (lf 7315693605) (lf 3277173)) (node (node (lf 647183) (lf 9002677717688710758412) (lf 647183) (lf 647183)) (node (lf 103916399648923) (lf 909828287046959160) (lf 103916399648923) (lf 103916399648923)) (lf 925807) (lf 1687630)) (node (node (lf 6107389979) (lf 846758097832935444) (lf 6107389979) (lf 6107389979)) (lf 129207314800843) (lf 16577781943) (lf 1004413777510744084)) (node (node (lf 26940786663461) (lf 828755793682972708) (lf 26940786663461) (lf 26940786663461)) (lf 2007253) (lf 2105535) (lf 105015709368376))) (node (node (node (lf 1140924423) (lf 846751500763267080) (lf 1140924423) (lf 1140924423)) (node (lf 11216124826914660876304) (lf 891820483057057840) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 16040927463) (lf 131951059927056)) (node (node (lf 10805715085) (lf 765688905688498188) (lf 10805715085) (lf 10805715085)) (node (lf 1423205656064114732) (lf 9002920942854914785348) (lf 1423205656064114732) (lf 1423205656064114732)) (lf 17248952553) (lf 105012487553032)) (node (node (lf 86322065875085) (lf 846758097833033748) (lf 86322065875085) (lf 86322065875085)) (lf 60478441701390) (lf 141303956283625) (lf 111063492804644)) (node (node (lf 31339370061833) (lf 891813885987192868) (lf 31339370061833) (lf 31339370061833)) (lf 16644751572) (lf 17249050873) (lf 1099000917779185732))) (node (node (node (lf 9597722763) (lf 828737105475076104) (lf 9597722763) (lf 9597722763)) (node (lf 65424767508531) (lf 134148204101680) (lf 65424767508531) (lf 65424767508531)) (lf 136905372803303) (lf 102265856147496)) (node (node (lf 7748434236364146507923) (lf 9002812825677532119052) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125908377182341) (lf 9003056054142271029322) (lf 125908377182341) (lf 125908377182341)) (lf 16309182643) (lf 1099000913752653832)) (node (node (lf 1319063) (lf 7305739396888977145876) (lf 1319063) (lf 1319063)) (lf 50033483997203) (lf 16980599027) (lf 860290894329774122)) (node (node (lf 10994736881380184383498) (lf 1044943972181000228) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 16980336853) (lf 3195173) (lf 1098993770618060882)))) (node (node (node (node (lf 2483134469) (lf 666607514862911496) (lf 2483134469) (lf 2483134469)) (node (lf 33538393350181) (lf 891806189405732906) (lf 33538393350181) (lf 33538393350181)) (lf 1990885) (lf 3342675)) (node (node (lf 95117487743115) (lf 9003056017858387312648) (lf 95117487743115) (lf 95117487743115)) (node (lf 12416630952) (lf 7231970454783723536440) (lf 12416630952) (lf 12416630952)) (lf 16846250155) (lf 119858310889516)) (node (node (lf 14429642887) (lf 9002902897670079692812) (lf 14429642887) (lf 14429642887)) (lf 7047012361) (lf 2023543) (lf 122604942622732)) (node (node (lf 3691307015) (lf 8560199058696801173524) (lf 3691307015) (lf 3691307015)) (lf 46734814781461) (lf 141304224719037) (lf 891817741525762098))) (node (node (node (lf 4765048839) (lf 891787497707962376) (lf 4765048839) (lf 4765048839)) (node (lf 3288686631) (lf 882806686598234160) (lf 3288686631) (lf 3288686631)) (lf 16443580645) (lf 3187075)) (node (node (lf 13892706439) (lf 828739301008506892) (lf 13892706439) (lf 13892706439)) (node (lf 138001260109995) (lf 7453367414664683094076) (lf 138001260109995) (lf 138001260109995)) (lf 16175194319) (lf 1966192)) (node (node (lf 14698127515) (lf 1044916484390027284) (lf 14698127515) (lf 14698127515)) (lf 119860593516682) (lf 66528306077753) (lf 105013293449236)) (node (node (lf 31339370061863) (lf 1044928579017981988) (lf 31339370061863) (lf 31339370061863)) (lf 16443416725) (lf 2023663) (lf 1044940129527726140))) (node (node (node (lf 92918464454791) (lf 945830694041813000) (lf 92918464454791) (lf 92918464454791)) (node (lf 1378164161762451474) (lf 107759387836464) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 16040911047) (lf 94568469331996)) (node (node (lf 3422724115) (lf 765688909715030028) (lf 3422724115) (lf 3422724115)) (node (lf 139100906021021) (lf 9003056050843736145988) (lf 139100906021021) (lf 139100906021021)) (lf 7852679219) (lf 105012487651336)) (node (node (lf 103914654638221) (lf 945837291111579668) (lf 103914654638221) (lf 103914654638221)) (lf 16040714439) (lf 136905641238713) (lf 860285396503117862)) (node (node (lf 101716168335497) (lf 891816085010481188) (lf 101716168335497) (lf 101716168335497)) (lf 2031830) (lf 3162371) (lf 1044943978019749958))) (node (node (node (lf 11476787339) (lf 7748479262460251439112) (lf 11476787339) (lf 11476787339)) (node (lf 101717107859607) (lf 7748515314347014651954) (lf 101717107859607) (lf 101717107859607)) (lf 132506789388457) (lf 119858042454056)) (node (node (lf 10182981046450943836164) (lf 8560117989505461846028) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 125358554259588) (lf 13724936103172250681444) (lf 860280996711710732)) (node (node (lf 1269903) (lf 9002839851673342902292) (lf 1269903) (lf 1269903)) (lf 12470512453668838203410) (lf 16846315739) (lf 105014769844266)) (node (node (lf 129205167022219) (lf 1044946171204288548) (lf 129205167022219) (lf 129205167022219)) (lf 16913219796) (lf 3326245) (lf 134153237332076))))))
set_option maxRecDepth 524288 in
private def p21036 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbe43b24c15982206d417782f104d62d1c5f084ed0ed21c943b883a1004610ec0cb85fb0c4e305429e82a316ce1d8260ec1991837140c60cc6270bf530461788c110d5d305e01682fc982b0bbc178826b09b613b42818770982705a41734c1185e20a7c6068760981f11045c44c0d852e19e22c9c2f1008a06aa1c6c423062e0e341e944f58bb6120c26c44f189ea13c22b9c5730b251506292854086ab02dc1aa4c0b8b6216fc26c4c098a4a045c1e34c0780b604b2602c0b90176004a098c08f0262054a1e2c1170a4a0f12532c5ff0c512976532831d14b9300e0e889cc9803300460189d9039a291a601c1db03aa270a600c85510ea073c41c45ab8a8e16ac2674bff875a0f4a09ac13502a52ff614c8bf097f72fec117822913992fee477822311952fe65fc88e3044622fa5fcc22f0452270a5fbc9010442276a5faca0514ea08844954bf382420f4a5f8c115025503ce07980ef03152fbe1c183de97db00b40344beb86c60d9a5f4c009001a01a25f3c007001a02c25e4c2ef027a062a582cb0517912f1e16f8bc6974f15d45d3448f827a2dca246c48d0836123a5f2c03b03452f8e24f820697c303a41344bdf801e04125eec143031518962f2862497b701540cd846903d92f6601682fa97af013c1e7846306312f5609f818a97a71074212851897a307e41318012979f04e409d851c979b028c5ab4bcb827204ec0094bc9850a09b25e3c13d16d50efe1df8108978b0d2452f4bc38a6217225e0c32d06ab12e41aa44f189e217225dfc5e50bed2ef602380649777177c2fa8198977304cc2b982b2976f016c0654bb580b604aa5d9c03105f52ec6099815287cf15d419683e6975f2c2c1484357816e0d5a5d6c58707e92eae052809f00252ea61fa838308112e9e09b83e6974b082411b4ba38b9e12bc2c94ba188ba06ba5cfc11702552e762338318973710fc2454b99860a0d5a033cb2300cd2e0e22d848a96a7110417c4b4b839227325a1ca49147e0d344714b238082010c0c54005800a179a20cc627083115c62b88b528d9b0e744ac463f90360e84424463d81ea13dc137463788762cb2086c299021918ce2bc8b4a846308b4118462b97061b32310c0231645183e0128b428c13183c30445ff8c1e17fa002c621000917ae31085ea8c3b188430e46278c6618da306c6330c19181e31e86068c4718fc31145df8c7e177a30bc63f0c2d106631384188c4b189420c46238c461062314c62b0831179e3148418800b179c00245e38bc600122efc5df00092dce1778b7296bb13dc5ae4b33886e2cca5cbc03105f92c3e2208b0e877b00cc1de4363881e0d8a146c2f105190a46178829085270bc414942cd85de0b32163c2ef058d0b1617782c487a710341e9428b85e20a2a147c2f1051d0fd620583f496570bc45954b9580622c4a1e0c03307812e4e024818a972304f40b64b8f8772041a5c6c5f10c711196232845d0ad52c0e0a28b0284a3093c1288656971702e40c54b89805a0bfa5c3c45d09152e1625e84bb084d2e0e14d82990d052e0622e848696ff0d1c1a6892296fb17642d24a7394c2258c1cf8a7296f7128421342c985de0b22366c691052e1b325bcc0eb072d018e007806287b710341ed4b77808a06c25bac40b081a0e4245ec46508c21722118c227046222f25b9c57d05912d2e2ec8b4a96e300ac0344b6f88b60c5a5b6c45d03590b2e17782ca96d70bbc2be82ca96d31284043820683ef01c40fb4b678d5e0a6436045f18c4217c230dc43b0c36185c319863f0bf618d40cb829b0a052d962b082a896c7168c5b0c3b70a2d17ce30785f2967710cc00d8b3a8acb02cc2eb85c88aa7154c2b285c88c1718fc3054b5f96be10ec21b8ae096bf27bc21989f096bb03d41cc4b5b80fa0cfa5acc13f02760cfa5abc40d161a004c09c818a816715e42bb8426815f02bc00480b296ab01f41a0417182e203225a9c13507cd2d4603e8342969f175c2e48577093a109a5a6c2ef0b0a2d2e25d85c89693102c17785870b912d1e27b80f504d92d1627384270a5614625a1c3a301be03fa5a0c431032d2cfe041842104122cf60a08012967708b40cc4b3981aa02aa59bc57d0b912cd620d83169667007c11781989663053407f4b2f8572062a317c63d0c5d2cb62c88504965714e4090828e965303540324b2789ea161c1374b258742038407f4b2388760662590c0ff0bdf17ec31985ee963f152c2ab85c8821b04542938278820f0434005810680db01b41118221102d01b64028229108d01ae036800700d52c762428b1b8aa2158c2e44b1988ba078458bc27f009a06c258ac615020918b625080870681185607380e50315184631f86148bc3178430846038c7e180a2f2c5e50c59184e2f28612877b0ef417d43c188860f02589c44105f90f061e082fe962317442a14b0f877a0bfa300c63f0c01042e07583af02152c3608d811f00252c2e08e81190025147602f80610025145e28e841f0a2d235e46f88d7045e288a46fc2230442083446f49b5917a273c10e89b4961303a455bc4ed04d92aae5848ab7069a2aaa584c34b06922aba55fc34d157d2c1e13d82a2960b108c13281b2960716dc2d781f905952c06024804d03150c06018830095ff2bfc58080170036228a580caff1036007c4014aff8032007401188048437086c113822d1369) (ReplayFast.packedGroup 6 0x3ac3b38be1847e1de2594c2ef05e22f820fac1a103ea188a3edc1970efb06dc0dc87868ddf0bbc62746d383ce122a368c2ef05e22f8461386d10df21bbc19086d28ddf0bbc1788269001e1b760148b288da3309c01380eb089a06f43b88b410bea17f42fd85f10c4e1b741d1832106361b443be86ef0fb62ef601480d517791df630b80e109ba2c94311837f0a0a0cc42b846d18c2e1c5c368870f01c21374023862306fa0dfc1e18331062a0d6438946dd85de0bc436e87450e411b7601380eb037a2d042fe85f118561b7417782f100f60824212826a8dbb1dc417782f10efa1e0c070839f09da03fc1908271029a1b740058011167130ae01380eb037a2d04075844d05de0bc4615826a9863035437a4c2b89b613b42fa8623092a1ffa613c0eb089a06f417782f104d22f8413580110e5e136c212802304122d043bc85f50c4612543e94c0d8ef208fc3c5478d845e06523a9c31b0f19129e11182190ee50efe37f8c410e25061e21f83bb05fd03ae0758c39094e061c3a98c0d05e211740d9800f000e2db40f18c27077e1bd2613cc2b184e0c743f24c2785e211740d9800f000e0efa606c753030e0bc422e81b3001e001c1df87d4977f10941044753830e1d4c3e247f98aba12123ecc0e10fb11d4e1788b6d03c61fe43a987428ff3049437a87e18aba1f7e1db83e08fb30bbc178877104e213b43fb47538aba2d9a0c3c7c505e22db40da81e318561f643ef81870ea60c7436b41878872009c0cb85fb0c4e061c092831d0e65061e21c81870b861b4c1d187e107a61bbc1ef84dd0fd314f428147e187521ae23efc6e9024a1cba3ecc2f108ba06cc0078007077204223e2c2f116da07840f18c2b0f561b9418e87ae8f7f0a6435047a385e22d9a3acc2ef05e2080c6138200894f30e42538759086210bc3a747598fa210f43ac44a79872129c075477b808a06ca1eec3c307b919d660686748e370bc415145938a7e1b0228cc007001e0422253c5191856129c3e287d10e9e1f4c2c9831f0dd1164e61587c50896164c0ef81b50f161eac11184cd0a7e064c5df8474894f146461584a709be310c38d8753064230ac3f0834718961f6424a8c410ef51c6e18d8c42894f146461584a70fbe1d643fc87a3004e1dc461887f3036a13741ce81970bf6189c1a68637063a0d1c38d87bf0de61fa401480d500fa05ac05544a798560c6c3a9879f0fc2009c3b88c310fb606d426e839d032e17d42fd86270642141462484a70c4530c617782f1035606b40078c30989b129431145198a3231446264c5784d609a4211800f0365315617782f118a9314617782f118a231563ea87450f35314e104823498a330ac17782f106361e7c3a287e4989b0bbc17887fb0e8a1e8a28cc5190fa2310e6218c4d0de5313e03d8208989b30ac18e87de988b05ac11a4c438ff2171c2db84d9069a1c6c376c0d506dd14661788c43188a312437687d50dd21f4c2c981df008a06d43c587ab0366088c266841b0846064c2fa85f70c16179423a853d0a320eb43e684e501c60a6412f46ed98561bb418d87e08ddb30ac1a387d918821bb424a831b0ef51bb61a387d91896136c27286ec8fb330ac18d87d88ddb0bc437681b5035606b42c9800d08421bbc623c3e906851bb661586ed004e312461582f1008a06cc20d8421188e06542fc85f70c5e179462684cd0f220d3460a8702989b11d4258831b0a7a162c3f287db075a1452625c027189218a42ff8c4b036a2d02625cc2b0b261bb618d86ec989330ac1788447089606cc02286ec988f0bbc10582230432080c3b94c4598561d3c18d8752988730ac18f83210f8931061778c3f8942021c1044c3d985a0df261dc01b168130e60758c2f05e2106c0d98007186f0ed417d4c358bbe17d40cb4c3388420d02618c42304e130be1da82f8811f17d42fe85df0be2023c07f4c2d8c3a17f2615c2f11853119c02881b2984f108400681b2984b0194611c00d0155308611a80b098370d643164c1587d22d42609c0470631304622182f8961f17ec31384fe8ee30bbc17880f509ee09c23b6c441182d0c0622083008ed700cc58747698c5e12c232cc2450cb11d9e17787628ecb2e34281474589da09aa075c0eb0e891d8600881088ebf306c0cb40eb8ec203ac3aec2f10e4b15a415146db887e1462075c761182a1d7c60881b505e21dac218875d0eca009c5a085fb0c4e0c8436d82a30a7a15843b884df0a060e8c1cd839d0e4a1da401580ea8ebb30443ae81ea8ec701ec100475d8ec60e6c01682fd18221d843ae876b086230543af81b505e2110c3b8876d09be088c0c985fb0c4e140c29e82a28ec71d8c5ec86da8ec71d8417882a30ed610c460a875f182206d400d8b410bf6189c29e87630ed21dac3b383d88ec70bbc27282f908861dc43b6850309fe16441d0858b0ec6304c392476787920c7c3b34c1f88b60c62607c4e501c60df23b0c76105e22d9c607855d183d03ae0758108983f07a46084b8988860eec5c44c0f85e21d845b385b70b861dc42b58c1f0e4a303c00a8027161e1d92607c7610ee20bc45b385b70b8615ac60f8725182230543af84df087614f40da81970bf6189c281839b1842303c015876502120e7407587689843079c6084c1f85e22d9c6088481182a1d7c26f843b0a7a06d401181970bf6189c281839b0746)) (q (ReplayFast.packedGroup 6 0xe443bb819887231e7c3b2877e85631e7c167843d004e0974253819884bb037c2fa85fd0bf6182c2f886270c1e1ddc3d741f5887a1dd43d287a70dc608643108c2b07521e820cfc2ef05e206640cb820b036a0b9428782a0833b0e6c17782f101fe053412e4191806e0e6c363825901d60bbc178879b0e1a1cbc01180df032209d43d5819d0f3e1de40cf87d3043206642fe85f101fe05340fa87d504bb0b9c28782a283eb008c12c879b01be1c343cf8779043206642fe85f101fe17d430582cf09be0ac4130419d8f3603ac397819104ea1eac01187bb033a1c940cfc4370fa506763cd839b05e217ec31383b70faa0a8c21d84df0fd106460758c4301be008c12d87d5033a1eec0cf85bd0321067e06f85f50c16097c27283b30f9906760ce80ea806f07d401b819e84b710ec26f819704be07ce30585f4833f03ac386819d8f3e303201bc1f50d8e09640758027087a0e4c38286f901be067c37f819d0e1209d40dc81970bea1804305825f082a136c27281a30e2e00dc01f870f05de0f2418c839508420044104419d833a0e8c39085a30de5067612c8705033e1bfc06f843d004e03ac17782f10d621ad412d819d032e17d42ff81a0833f037c0f980eb05de0bc4358819f0d6907ce06f843d004e0e7c1d187170e4213ac0f987090ac22d8a0f9c0eb04ea06e40cb85f50c02182c308825f04ba105c20a81a303e600dc01f870f07920c541c8835307c60fa419a871287271ae41c9872b07461b4c3d343938d721ecc1c983a30f6a1eca1c9c0eb0da61d0c1c981b70e510e4e1ce8739087a009c0758197092e17d4209844708aa184439983c906260c641a9800f07260f8c1f4873500ea0cd224bc43d004e137c1ce81970e7217d43118491092e305439a47b581d61b4c11f87968f671e7c39383a30da61e0a3d7c4df04c22ee4282479f84661d9a3c4c23f0f091b8e190831b0dc62ef43cf477d8dea30c43ec477789be037c2fa85fd0c1617c4130860f05630ac40a9419f83e610f4013819d033e30d23b2c20d0f290b5e07184e506fd07d6363825905ae1e643dd8027087a1d5c2fa87c105ea0d1c3de8c410eee03ac17782f10d621ad412d81f48eaf03ac0cb81b70f110b5e36382d70dde1c6a3a3c3470e39068607582ef03411c6e11e86988c5303ac177825b034306840cf86290bbe124403782088ddf08b438e42d78d8e1c6c39782d70b7b082c10a87670ef10b5e12c879b01d6303406f80230b7a16dc37787d309221074212878b086e1c942fa85f90bfe182c31787470b16169425882d7099a15743e8474781d6146c3ea84df0c52068412f42d7804610dc11687250bf617e4306862f05ae1de4377849108421e2c25884cd098e12143e842d7855a0b5a392c0eb032e06640db820b042a1d9c3b9471b85ea1ae2379c5610a2d1b966208735068e1cfa363c74f0d8e31043ab83470eb51b4e17785a30da51b4617886ae84b3096436845ed8bbe17b2368c2ef05e209a413580110da11b4e0b582e68da30bbc21282090d8f1d1c075823f0e91096612c86c7087a10ec62a46c78da22ca461386e50da61c946138b290da21b9436986f90ee21c5c1cf80e1004e0bbc17884dd0de6065c62e85fd0bf617c431380ff0a061b1c28246f381d606dc38146d38ee203ac3da86d30fe61c6c37981b70f251bce1cf80e1004e065c62e85fd0be203fc092814d0fb21bca38dcc590ff51b4e07586d30a7a1d9438d81b718a11c6e3b8871b0f5e009c17782f1032e17f42f880ff029a02ac3ec827109da1bd409285690f711d96013877105de0bc41d18765032e17f42fd85f10c4e140c26d827101ba2cc405547658746009c07581b703721d941058c4b0c411d960578791029a13743b28b248e370e7c2ae87f68da71dc4369839f074631643fb46d3804e1dc4178871b0efa1b4c0cb85fd0be230940a68b2516ce1eca624c00d0159309617782f1015609a2369c77d004e03ac0cd82ef05e21ebc0cb85fd0be203fc0a680ab04e2108c20f86d30fb300a461240ab80160044055477d8efa03aa3dac0eb05de0bc413584250dde1d76393823f0e511d160b580ae8dcb309c0138b290ee203ac37281b90e8a1ce462c8743073a13740cb85fb0c4e1ed23a2c0eb0dca06e46138027032e17ec3138745189204943ae47af81ba1f623aec7af09da30c2363c2990eba0b4c3634c4987461ebc26d87b58a0614f43d147af85de0bc4135475d85de0bc414c8bb10d8d1d1607580270372065c2fd86270bea185c3b8871701c20e7c62c872109ba0df428183c30a7a0f7a372cc2716521b4462486e48e4b316439046e5804e1dc4178875d0e8a1b943d78c5d0e4a1fca3d7cc5905e21c943fd46e5804e03ac0cd87b50f661b9462e87b9063a10fc3d7855d08b61b4a3a2c75d004e1dc417782f118be1ecc62e87450f71317e013877118b2316c3f987fb18bb30ac0cb475d8e761d743964c5b83ca0bc42b482a698b30bbc178874498a30bbc17887450f2d312e6158790989303ac0db81b505e20a7c3c34c2796521c34613872e988706dc3c54c2b89ba0e8407085f50bf6185c313837d0a06141429285cb0a8d2cb61d084dd1659309e075878b036e008c3b887cd184e082c0ca85fb0c4e17f42f885f50c2e038461583a109ba2c94282837f187305342c583e3080930ae12c8c54984f) (q (ReplayFast.packedGroup 6 0x137439d873d06b6000c0a7c3e105ae176c2e440038e761cf41b7835b01860f6416b83c3000500e601c882f103620c440184dd166617d42fb85e504f2053c1a581f71055053e1a5814f105509e60e7881e83ef10a40fa8829089631320a7c42903ea20a4225814e8073107c20e8429083607dc01c8279092e1074214841b06ee24f40fa837a86ef075411781950bf217dc31785e506ee0c7c4cb831706320d841e78391099a2572158c3e30af6000e1c085c900060ac21c8c37107220efc258858b07bb0ffc204813f827e0fd21c8c39109620efe209814f829e11d21c8c7350e6e162c2c883ff081226141f8816303150dde1a1834103aa08bc0ca85f507c6185c26e837706f30e441c0437783aa08bc0ca831f081617f42f5800306b21ccc1f6835b07ba0ac42e482d787c214b41ec42b18136053420482ad8bae0f8213cc9a106820c7c1ac899a807301cc1a589a91282137416b85f50c2e00e4209827912de038c2ef803d13360c641e18331070109e64d4894105ae17dc2f285fb0c4e17d430081d509ba09e41df827304d909e64d481d50e821cfc4a482ad04f20c7c23a899b098e0c5c18c83cf06c20ffc1b78409031a2f5213cc27912910ab64d4858b09fe09e629f84a680730b5c2fd860d0c4e17d4308860b09ba01cc3118449089611344cd831706a60cd41f183770bbe00e41ff84010b16053413c896f089e262411582d884f3097c27f853f04f107de214841b116a228c45b82d70bea17ec2fc86270c5e07dc18f88ae83ef163418b8319078607dc1ac88b083ef0d4c30b861109ba124c31181f707c60cd4001838083ef0ffc2c584b108d613fa02cc41f083a10a420d80150016002400382b100b207dc15688b5114622dc26e82d70bea17ec30b86270c6e22ac2c788b10926188c22588af06320f0c223837908a6229a2c7c34307c60de418f83c3063222ba2c6c22311490b5e0ea8c3a855b107c214841b05ae26a44a082ad063e266a156c3190786111c156896e888f075426e80e3187a30ea156c1d509ba0ab422344a784da09ec4be4447832a08ac10b898912a20ad413742d7883e1074214841b05ae111c18f893b03ea0d2c49e4447888e0d2c24bc9a306820d6418f899c888f111c1a5831f09ba075411781950bf6189c31b85f50c2e26144cb831907860de4229c3e3089f0ffc20082df04dd111e26e81d5045e06542fa861706860f8c1c8837887bb03144ad42d7883a10a416b85f507ba07543c643dd869624f41a0835906f70c7c49d42d7883a106c30b837b128624d426e80e305ae0df41f183c306860c6449e893b00e600f42ef437b8c2e10741bd897105ae0d2c1f1834313450dee21484dd045e07540ca85fb0c4e185c28285030b1614f41eb83ff07860f8c1bc41f7883e1074417881b1062200c26e8b330bea17ec30186170c4e18dc41281f710420b5c1f18343069620aa0fbc26f05560ad40fb881c80b30164214837a83ef125410e81f6877f11345f2437b89ba03841bd86170c6a140c0a7c53d07c10166070841f0852106c00a800b000e0164467881903aa053c47b84e5032e17d430b837d07860c6418f891e829f233c0ea8125120609b433e829d07c101660708429002a053c50488a103aa28244508059032d0dee1c8837c829f107c20e8015001600241bd8849166617d430b814f10da0b5c1f183430696225a0a7c0e110922ccc2fe85f101fe053c442822f029a1a7413782dd08110dee214837b07270d2c50181f5063e27ea1bdc0e1002a08bc0ea80590329023e13d826c80b3016404742b1883a10a4158839315fa281c4968b33185a038400483d907860dec1f18343073b0d2c57b4393802a10a426e80e107220df430f86170be618d45928505029a162c204439187860f62158c9a5134e24fc45984dd166617ec3138503056214f41ee42b189ba2ccc156c5f50bf6185c31383790a0a0f8c2c583fe84bb14e45f941f5883a106c1ac8317001a0d020f9c1f9028a0b120cfc011016106760db8194832307cc0cb413187d22de201bc6c704b200dc0c88131076e10f4013839b03ea067c3cc87a70e4a17f42fd85f10c4e1e64395839b04ba0ea43d08b2509ba067212ec2ef0d65067e21e802707360bbc0cf87430f86037c39285f50bfe1acc36882ad0c521e0a0cfc0eb033e1b943ae419f89be10f401380eb05e2037c0cf87570bea17ec305862704be140c13a853d05461ea20cfc0df09be10f4013819f0e4907d621e80270e0a1be438586ef0e42037c0cc84df033f17d42fe85fb0c1617c431382610c1e067616985048263064401b839b0d8e0964098819d033e1c1437c81f50e41067e0ce82cf087a0e6c3cf819f056203ac36882750e5a09743dc42b181d61e243ba419d887a009c369819c833f10f401387db01d5067607587050df21c2406f82750372065c2fa860b04be13941d6871682631b1c0c8843d004e00dc1cd825902621c1437c80df03ea1c840ce85ef033d07d6167843d004e1c7412e819904320d1c1df41318d8e064401b82590f3e10f4013839b01d61b4c098872b0e4e1cfc3a18219092a137c0cc85f50bf6188c3138453089e14142c6858f0b5904c6369879f052a0b3c21e8027073603ac0fa80df05621e0c3ff8219033217d42fe85f101fe05343be803b0262177a158c79f059e10f401382b10efe) (ReplayFast.packedGroup 6 0x65a40fc00f00c920764958915063624723ffc92b102e0c7c48e47fd913a2b7418e8aea8ed31da42fc464981e219223d2c5690f491fee01181948fef0bec22247f3843e09561118221121504a609482550d511fc63ed86988fdf0f0c1ef47e9848e1a623f2c3e107be0ea41e947e3842626da127c1410a3907660ec81bf1365091e123824e8fb7091c35f47d58faa21d40e1884c8fab076c0e08a128fa3075c0df88328f572814423832113dd08463d58210815301e405447c393de23341a48a008f7b010c1e947bb84a61b4c18d872b0452230a129c8c5045227e2128c16f0d3104a6094825104a6191a0b7c24702dd1ee60a482cc8f6b01440d747b39066070c42247838f661e0c10989bf063e26f2108c9c1042223323d9c8470f5f084c41a47ab8452084c45d47a99122227c18d888c8ccb013c1e783188c930adc13741158b1e0452127c2450cad05be121868e8253093c1288648822b04a40b7811502a219923d3c04500860a4a3bbc9d50eee20e2395ca050e5627e2054c15901511e36003878c8f4b158422247a186be13123cfc3b517651e661af8051062d1e3603c815901611e2600382fa8f0728143ae88468e3b002438e477d93ce0d1c4f9477990920c744fd4777863a275a3bac3ab04b91d9614b86708ebb0c7c4fc475781da062a39fc18501b51cf618f8321159d1cee2ba85ac8e730d6c31647378a4e151a39ac14907e91cce0238b6e849f093c34742558c9e0954338472f8ad21232396c46f0d811cae18d89ee8e4f241c1a389048e4b1c944f4834b11851c961a68347118d1c2e3858ac48e4301ec05645ed876a2f6207fc5ed01fd1c7600680648e2f05d40bf80da8e1f2b8457c8349125d1c2e485834915951c1e06a802901591c160c6816c8dff0d6c5aa46f9808e0c5a37ac6f5044e089446646f5918208a44f246f38d260b5432d46ef831a036a372c0df09910ac61d082b08dc7013458246d397f62fd22f7c0f10bdd1b4600f878c8d8f008c0cb419185de064235ac0b717810f9e09b83e68c1f047430746b185ca1a76176813d059919f660081cb03b22112084c02b021118fe22b84590b9118a62df85bb09f22e12312c04f06290e36007811b0719188622f83168c23012c0c5460f834a0a42306c1d703ba300a301c18d0176062a2f9c0eb037606dc36f45ef830606042f5c4f104dd16f620780bd0315163e33080fd0d711636250808707f60d0a271c4c1084d032612680b501910fbe04283ef0685138603d82068997102c5ee43b386520c9422583b28993137c12f44a780462c840cb4497869a1f8a1c8c40f072111ae014807b1671114e1d08502889f30640cb444780f6081220ac27b04d5104e0b481068767189423a42ab87660aaa1dfc01f086208840e78194873b0ee41bb439984160bb21c9c04500d103a6074826e856313741588b24872303541b443818b8a16d420784d906cd0dee2068379876a0f621bbc40d07b10dd62e9854686e705ac2d24279881a103c13c4371881a102c207833f067a00442128398866b102c207808709420d1217bc4ed04dd0b66206840b16b90ac65c6850481bb103420580dd01c2037c38c870709ee0e62155c4eb16e909e6023831483ef01445ce41918bb22cda0a7c489091612fc2a94075842e214a01cc00105f100b61028015884206ba001c4a106850006018802d006600540058009000e10a420e844305ee110402c8003074200e402b88a10c7e1bdc40c86f5045e2ccc2fa85fd0bf217842f5862f00ea105c20a84e106e6138c1a5889706860d041f6835906b60d4c448830d0002053c0a684090b160ac20a7c09b0186053c1b74075966617d430b80e10696225c1a183e306f1015e00380090016005400183a10072038420e84290836015c49788cf03aa06440ca85f50c2e0c7c48f8319078601d40fb838107c60ffc200826185c208f20fbc42903aa06542fb85e5082a138427183e10a7a09e423a407586e20e8421488cf03aa10740c881950bea0c7c48f841b062e184420f81f7082e0dd427288f706a610740fa8923066a01d44708207057e0af41fa869e83ef07540c881950bea0c7c48f8319078617ec306861701c20e041f181f711ee113c1ff8401121a162c0a682d883ef0384305826104be0aac139820711c21254311844d036623520c8c0e10416086411688e1121a081c15582b5032223da02bc0070012002c00a8003074200e402b83931411015e00380090016005400183a10072107421481f700ae2be41a0831f06b22bba0c8c4e50322098202bc3a100ae088453b405780e607540708015032a17d42fe85df0bd603f402b809a83ef001c004800b002a000c1d0803903aa10a411781950bea17f42fc86170bd618bc0fb42b1896209e626584c90b5907de1d0841d0852106c13c831f083a0d041a182b1081610a40fa835d06b61f9453484cd07da053c1b780db031a0f6416b83c303ed0ac606281f514d109e618f8279018a0d2c5374279869629bc572831706320d7c1e183cd099a0d2c3f787f103ee053404d80711462082410282db047907de20484010b160ac420b84b080732bf4496889f073a1fec3fe841d00120d0c1a083ed06b604941f082d71576159c2e44003883a00e44d289a7127e22cc1178b330bea17f42f5834b133e0d0c1a083ed07c622cc1a5899f0c2e)))) (q (q (ReplayFast.packedGroup 6 0x246e18e891a89a317542684acf87c20e1c1ef4abb8b76050409382cc87130e242044a3389320d6c19e45c58b8e171424d8209155601fc0c5473b96ce227a07ec73b01f928c631e825c834700fc0d149b787720f8207ec4a901f915ce255857284ff07bc13f81ea81fb03f432948cd83d626dc302475780f608d239dc4bf01fa0da2396c127002518162e385c514022e4c0d940ab8156173a2d4cc4f05ce08d22a0c0f5072d0196014806486230c4402944a9849a1afa1e2c05b176a05cc06343a5800e308a158c3b902d90906173823c816f02dc12040fd874a036406880fd0a8a0ac41e28aa30b8e17140c582b90e750f1611e809f01a603343ab42b181aa08da07ec3a501fa017c3dd84d51199049e2e385c501da228a07ec6bf0a8a28c407e818d074a12cc5198bcf0b522d9c090810f029a015436085d10e5a1aec26783c5024e0ca42a086050952009415845a98b8e16f42d44a3386ce151407e80bd031a28c41d280550b8e1714095810f0b7a2f2455d45a980c208dc11e85a90e77171c2e289fb15562e2a127c145049d16a62df8237093607e415a8a3303be0a8c159cb0b052503f635f86c10ba228c42a28661159e08f416782dd0d6604cc07e86b9046e19843598133096607c415985a907ee1cea567c4b30c0a1b0a565c28f03be0a4a55dc2371557020c4fd4aa382420f7a519c9a5098a11840f44a3181aa0e92503c0f10a391d5e28e85c70b76171411a875713f51cee359873b0d7928161a48992940702ec029438f871e13e2500c04d0f7527ee24d820893ef2c1c0f549d7831a029c06d492d88be0c4a39fc1770e7d183e05d811d00a5130e0068007034a2c2c02943a58c1e0e9426183e107be0ea412e82a3125a079a307c35f074b0d9c2a2860f09aa0e9249ecaa3154e0d1c54f43a5813e02941ef893d161a0e9249ec4bd097e24f24eac237047a0b6c104460f89aa183c06d817709aa12f425f893d074b0f841ef85bf0749183e1f083df097a12fc2df818511be0e961d2860f07a60eac2228b84937f08e41648208936f115c23081ea934b171c2dd85c50b6618fc2b7841d09891eee2e385bb0b8a16cc3dd499f89320d024a8c0bd06cd01e603c8077031524c62e385c50e6a0d445974923800e0024060490d81e20adc13448df80960c5a45dc4730d1d0f9603c83e490a7237c42347f1893608123c1c783041a088c5198a2f063e214a3dfc08303151eee45e81b28ecb088c51545458a8a1fc2307cbff07bd151634c82430cf213543b2811507be15140f581ef054609fc3dd4545897612f425f85bf00be1be42a281e90c1e06ca2a2c2a303be0974090854505251eee26a84bd097e04542df893d07be0e945c24799876e0ea431442d585aa1b0a3b2c1550d31144e1c585128e6f24c410989408e6b126c10146b58f76088440e40ad815a08421d2c3a507a51a9e10989b88d472fe45fb4621844608344a84151844e087c4ed40fd81fa0542257c3f702950a6614c84ae8c1f16fc3078b2b024218842a283d28d431d94350469388be1e6233ec38b09f119a6147828d023a06ba257c5d3095d197e1af86208c0b12ac45d45cf805e04122d3c49b088d15262e8846f0a9116562dd85b30b4915be22b848489c7130c27145438b9613f42a145478f7e1aaa2a2c4f7084d144e13484f8895f04345fe8bdb0e6d0f960ad80b0864b0bd419243b3805201a209bc575026e0f921d3c9f7063a27b21d2c38507c10cbe1c58400860f15242d38544844b14942a341d78cfa075c6004155848a194a08ac7f1097e16ec2d98225060e045428985a507fa0fdc16786bd0d6a0ecc3344115860e1fc4112815508fe10742dd85b30b7e0cbc2d282cf07c215ac14a829d022a0b7c0b5820304210cbe28683e0860f24341128155036a030c3f884bf098e10a435182570c0a0c1c35283f7095d0c1e25982f50d6a0d5c1aa86a7060e0cbc1fd86230cbe03f41d284dd074d0d4603f820482ab1fc425f869904861a1c112824302aa1a241fb86b50d19055612182f50d6a1a341fd865b01fa02641a8822702a912be35a86a68767026409a4225844a1b0a1c1c6ad04861a4a129c0b7173108964b78699070614f40da87f1097e131c21484b3095e1adc1aa8357065e0c1435d83d50d720bd4491822504422e8c2b7825307650e0e36087f10d32173c25f85bb095e1adc1e383550d6a1aec19586bd0706089416a89230cc20fe435c43838b2a15cc35c86b307061cd24b7c69912bb090c33c495b87aa1a224a4c3a907e924fe121869092570f7c49583e0909f073c0db884e927b1e6437c81ea926b0eac1e9492d8b7e1e640d9804d07a524ae1c1825c83b7076c0e081cd1365094e3f8847f083a106c02a81eb0f321e0c22386d3063e094a46fc20d10a516562e584fd0b29084646f821092470bd41a8490d920a1fc2483c2b50405241625f836892071b04480cbfd0d2923f647e89010486193a480c64711fb0924122867091c3048414948d587ea0ea4204475782821d5c16448cf831a16f2466c2a303d10f1e08b83050a4a0f1a463c4190a092306190831f13cd22ee23784ce91670af40c548a78a4e0a642a344cf8baa133a451c0f10315227e555890111f20d1c47e489d97de0f82443c80d11160d2c44348918fde0c32442c29d03652126090829088270ee42094821804e) (ReplayFast.packedGroup 6 0xee4200816907fe175c00b85b90a96169200bc34d00020d2c53e879d01c60ee451983ff0bae04c453f8003144a1254038821d080205342e4849d0b2e2ce41a18a8506b2003421984dd14f6228c599845506de188c0618b710bd2219c00b809a826313cc09840f9869a000454083b901c61e741a58a7d08ba03e453f83e9026228cc20f84f309de135c2428b4f07fd03e61a68001150203e4000834d069629f43ce80e303ea219c22e83b9082e0f842bf853d069a0004071879d069629f4214895f08fa27443d285630aa20d9c53c835b03a2172436883ed0bf60ffc313858b09fd105e1dc841709020f8220bc08b06960d340008a7d13a208bc28a845d0772105c43480b317320ffa434c0e30f3a2c7228ac6990e7208da20bc1b5069a00044e886d10bf2181c0fa8867146e031411784c704ad03e61a68001150211741dc80f9069629f4071879d0116105c20884db09ba2454542842716f6126424e819313a22c7c24584850a2a06d4263858b0ed21b422bfc48909ae13542bf849d11822db22bfc4d509ae11742948427114617242bf83fe83eb00ac02281e300d100061de800103ea28b44b641f5869607d41da886883eb0c7c000834b03ea01641de896883eb0ef44b5405983ea0d6417e8007001230cc18b405786b20c5a000c3b50002002c17d4001978225c402a80f90696022c02b8a2d14160be460882fb00b200045464057978225c41a58a0b12e203e41a5808b145a015c17c800183ea0bec0008a95063e2a2202bc055151a0be4608805705f5282e1ca83c9141621ac5478a2d888230ba505c31f10d62a1a4b8c34b10d121ae1f4839690d30be45ec82fb083a21a40048001188e21aa48ac91512be2a6c1e08a8092bf10fc2208a84922b25b421f897091b328c459548a38bae13545dc484b801200a45d247d3881a2f0a36bc3650c59173607586d703821d222b9c5cd0ae51f3620d84230a351efe100807f0f7d06ee0dc81bb10a91f264258a0a8f371084212826f0cd11e2e2a0825c8e9f11ec2408426885f10d4217843915f91c364af818a890f108420e84868dd3108420e848489cb0bc408c88a308d714bc147425f88822e0a12ccbcb02d906865c284d88327236451689ef042e2452071c78b01c62f82085c3590e65038e3e982ef187e1f2438687d30342082c3c580eb011609643a780370f3606dc21b81930bea17fc305816708d61ba400d810b0f9a139407141a18fa60bbc0d08b690ece1c343e441a197c21e2a082c01100120412071c0e30342097a386c34b0e192f865f080ea973715745cd4bef8c2a0422160c2c10bdd094e25c825297cb01c42ef4be3881a103c5ee444f8876113c56e451189ba0dfa285c5110a16109a5eec45b0625050e0a3814297b705242c382c897ab116c6094bc1883e0be20a1c14300252ee659885c8975b05fc1fa4b9d82922eb25ccc57f0b06109a5c9c4590a62109a31cc61d0c71132606f827509912e360b38b8e971701ec009425f89ca097a5bcc00f034a09a20cec43d03392dd62c8843309612c06284850d09c52306178852f0b91000e0438002908b0144422483f88fa11dc213465d960206ca320c65d0c960264320465d812a025c32e43a7907e23041d34b6380b61912422c467062d20fe422883d063620fa5aec2bb17c52736210841d091526d621d8c1c89e713cc27785c889d314c42e484f307a5139e27484e70b9114ae2be82cc8a5314ac2948426849b093434741d3936a071e4e681d3038e26aa5aac4630b912d2e18e8a60895312a4329424d849a191a509c1b70396284a4daca47136a270a3a9c78b0ea61e4a019c03305f52ce624e833c966f16ec2d784d89667120423d80b2966311f423b80b2965f11e423f80b2965b116c244472f83c21cba594c0e101be29fa590c4570ff128362198b2c8dc703b43714673842219ca262c49b0989042e0b3810a86af12e41ab438d8a620e32368c4370da1212629c88488f6b119c3da46ff89321bfa247c2df091d015e1cd8056829f103c0a747bd808e1ef24e6ca0d0372273257bc4610f6926d60de8a0a91af002c00780688ce726d433988d7042e23c2576c3eb029529ce06a823c91b32364117821d1375236646c8219118521861ea8c12902b011457546cd95ee1b3453946cb88c206b208bc1170d95076e0ed8860898b118426241c990aa291c0e48a0a8ce726d410c88d68cdf19bc5fe8672900f201c10e822f10691e8622f87a0901f203c18d8814909f0c8418e8aec8f6700fc00241db83b6213c3d9484b83a2212a4d9c43b14ed077659081dd038a07444d94b21964226b40e489d8964307540dd8a1295d711840d7450589be1412085c02f02152186590886115d620da590cb21169626aa590c1d503762832582c86103a620da57bca7307420e8c52d419f8016067a575c1d5037a212a56ec4dd0a0929764318851906e08644284a5787a60f6242dca5710c2216c18d885894af297418f832114ad201e4038219100901d640b8075108d150627b854094eb10d45af4a23947e290418e88549437297c533831d10c50cbe19783d8842b085450d4a21939a288410c8a74943f084434c4a1d943a08644e3421b9392086450f42158436288c10a89ce9437286c52a82191389134e2ea84d2926b0f8449a83de84b7037c12d495f851a048a366c6cd12bd)) (q (ReplayFast.packedGroup 6 0x140c31d85ff0a2a072c37041d1873e1b9c14a85b5081a170400d81d112b60ddc1cd83b507520f7c29e856b17c61f9c21d875f05b2137418e87dc873f1b641bd875107022f8c18e875485570e8c1cf86f705561bc2373c9150dce10341ec83b70b6a10342e083df076a15ac3d68be3063a1ec24b5c29d07bd25a61da8038922b24541c0496782d610124afc00717bd1f9e37b87d7063a1f9a084c3b90211256e1c083db876e0f6a498c45d09111f2e1a287ca9247007c4da4915881a15a41ef4505887614121edc55d07b523ae2b482a88f3b001c62442d989ba137c3e782d90f39238617d82f9000e2cd2033c02900cd2376070839f06f9234e01f82a28a3710fc28d4611809e1842468c0870942081245dc0e106fd014e22e845b00a6004a45cc47d0b0a22ce5cc814a91472e64161814a897315ec2d240b7897202da129c6b704a61aea448c87509b1220646c8845109121d62df85b30ad521ce24f842688bf117c5aa4869963e127c28548678046137c4da41838302060a0ddc1b703750676013819c8be710fc59042cd82820b32279c02709e517362f985cc907f0eec60846d180f61b42302c49b126111862308604838b186c4d589c3038a20da403c03f07bd14ae29582e28ecb08343b246a78d4e2792166c26305990b1616482c50fd7127c22347c98a9a15642e445858b02161441f47b388aa1eca169c2d30d85093604a80c683eb07d412647c387ea15ec2044757824214e43f2472591d629641a68a6c8e1f1c3c43c831f15851c3e18e831b11011c3618f8aa88563063415846d184662d7232bc873063621d2321c31d06422aca30dc1bb0f9117de22a80e10f6501d640380748bd314bc14845e58afa0b745be45e18e1e2dfc56b834b122d15fe2ec84d88ae328644e1821914910a6e14d86c08a830d9c1b7853f817a0d8a296c4b709a10cb619685708307060c2e44515887a2082146c52f051901ce00f8073177513fe21b849314ca0662279c43d0329068e22a81a288eb15ac0e9c5b90b4904c609881d286af2e7420243278836108c23b81a0860714bc14684650cd1094639287c2805700ac035414f89e60e5a099c2db172103de1b08922805700ac09980550606053c1b2869101ee0c9a0a7c30306ad04ce128814e813304cc168809902a50946015848d06ca1cca015c04701aa11d4015845b165a042c609841d04a229cc11b806917d2212c11582dd05b60ae45d4840489df00dc07181cf869a0d243f5402b89fe073c23a80d504a2159c11b804700d200ac5f684ef006e0d2407141cf839e13fe0a7847504a2235c02380690f6a015418184ff064a256a27fc23101aa034406c8279008e0c642108a73109608dc17782b9056a1c320ecc5d70ad6143c1ec41cf839e07640e780d50f6a2344389856709de08fc46e41d983b2011c5f684ff0ace13ba27fc0e3069a1faa277cbe904620354023865f04f2172424f822b047a0812118c4630a5a304a115c49f057608220ecc47501aa08dc12841c395aa0d3457a414f8f6a070c0e78230826304c40ec814e839f011c1ac831708422fa41a041c38f6a03540e7822b0692070a115c04717d9073e0e781b70455073e46981cf117111d6023865f06ca176c39984d886af0d5c343444b850a22ca215c5090a1a109a214c04700522e2a1dfc3e90809070e1df89af038627b21dfc1cf036e2852118c231039e06dc50b423193fe070c4d8422b8386232a0fac24b0492195a0a7c131135a070c4ec4131839e284a07cc757047900e601c82fa81ef11bc45d40c3859e030c10f86f4818708c44e7822b11e1020602d805d0c8500fe29c88e0802f0fa42a0400180020d3451b8081141e005c01f83bf13a100fe00b81c3099a1134215834d00020d2c53e85f50bee17842f2823f08ea289429e862d18360d4c53d803f1121020600b842b06960d340008a7d026229ec51b84cd063e219c04089d1146e0efc0e780c2802b00541a140c3826229ec22585f70bca11d429e804507be0f841d4825d0355020651b813114f6112c0da81df14f227441df85f70bca11d429e853f0fbe2a1200bc001069a03e45078a81002e11744b380f7010200340d74081869a0004540801712ce03e4507834b14fa03dc071879d029e020406181f51636105e24e83ed068507d64e6848d06ca0d020a7c34d00022a0400b896701f2283c5d080f783c6078407b886682630d64422408180020d3407c8a0f002e259c540804510ce02040f080f7824a29e2040c08100020d3407c8a0f16da2a02040c001069a03e45078051009a01141a58a7d1502005c040845d01c6130c07b833f0686107424e89cd029e11aa07bc34d00020d2c53e8a81002e03e4507845d12ce0074071879d07c60fa41f68b2914fe0da41ad836f09ae172414088c114f2122c4af89d10742137430d85108103022c0bf8185009202041ae841707d203dc009836901a200d207cc34d00022a0407c8a7b007e07d40988a25069629f400183ed06b60d4c22a80e30f3a28dc4e881b70da217d42f0830d07862c6c1ef4131869a000409840f980020d341a58a7d06b207d200bc34d00022a0407c8016882f02041ae833e802f00041a68a0f01c61e741a58a7d002e0fb40618b1b136d07d61a68001069629f43168a25026308fc51b40c389aa0d6c1b3409b8846107c2424017936e) (q (ReplayFast.packedGroup 6 0xf7a399c73311851cf64878913063e203239bc581084d14d63e98535084d1cce462831b11951cc615d86e6870b13e4079838502451c8e21588748e3f247c48b831d103119f65cc867c872b03cc1ca47198b42074238aca0513411c4645688b5068e22c2383c707132220b418e89988e0f1c1c190831b10511c1e413831f131514de29b8533084d12be1e8818b057212bc17546218c421cda380c49d03a11bf65b386a28df70e9c11186a68def1f4c5bd455b8a9e156c0e846f58022048a378c3d107bd1bae15186e78aaa159c0e846e185de139232acb2b07bd091612286548db3202c47c831d11f51b5642483de8d8f05f412784968d8b16dc2e384d88d772c3431246a78ffa1cf4445831b111d1a7643a84f48683176426c81150a8a2e142848874816301f41a080b108422d641624687880a10245cc89488c471f0c20042c5833603ac0c58b0b073d09562eb85a4844f16e42d7856a843f05840ad818a8427048c0c5420797d2081a107c267084d02ee1098255043e02ec10586f50c46083c11389c10eb6169c223807b0402127c19a82c506ca1a74210841d09160794423831d0d0e27e231dcb6f0c760092162c623044e087c12a80bb0dea082c10789c1088e108420e85a70eb6127c19a848b03ca211c03d820104260b1434ecb9513dd0b16210831d058a27e2343c31309ae0f3418242c589ae0b14182421384aa087c05d820b0dea084c107822713821d6c3434213843e1bd412a80bb04161d344f2821313721a1e2d384470842107424f833509091976018872084ab087c10586f504aa188c10782271382111c20e8b970f55188e10f86f50416279410989b9088e107446889e1172e188a12ac21f0dea197410782271382035410582548cbb087c37a80d5043e1bd410589e5042609544dc463f83660e7c31dc13d17cd0c561e783148c67090c34346038e3a1c1a123c41b0365087e05d820b043e08341118221048e180c51587c11216169c223807b0842107424f8201066a122c24281e506ca220c5ca84d7158a0c1418e8ac9079a0c4a301c2470442088c106821f0176082c51587c11216169c223807b0842107424f8201066a122c24281e5110610845ca84d7158a0c1418e8ac9058b0f3418c80070e41091e3f98223041a087c1058a2b159a111c03d841d172e2b1410583210e0e220a0ffc27b185102ee10580bb03fe234412389e10c0627941628b950c470d1c4ee42c583fe082c3018447083a091c05d82c5172e2772162c24701760b1441d832113c50b1616280d50c071bd4123c2c5041607fc05d82230c06091c3b385a7088e220c210841d093e188c31981e7172a2b141558365108a0c7456446338416111c24f85a70ece13944e6462383fe082c1238447083a02ec111860311062b341908b971589180e16280d5048d0b1610581ff01760b1430181ef03ce18cc37a807b0402111c41d87e9172a135c4ee8305063a188c4ef4633844608844858883041601ec10084470fd22e5426b8ac5060a0c745648623879a07da162c20b03fe095437a820b03fe091c12ac0290e41091e05d825483ff02ec35387650177087c1078227017627020a8c33f036502ee4ae820b018601ec1008447093e10842d38151043e089c123815503fe079c42380bb005e04944a040bb8186082c16280bb009a035c30ac37901610b1600981b30282098c16241ff80f60804223802900be093c16281ff16cd091e27a8247044e087c3ad80c309ca184606a81ee8c1b139426c4603841623f20a8c15113a6088c55341ff84c607fc009421b8436299a2f5c6a30bd517de21d86c68bd72fe4524421d801e003423b88b8842f08742f5891d042e28ba2f5c219045e236a2e4c2c3041117064b0886714711616177858503a1087646289f9043a26f20a2c1451679051e0088147164e0fd2163c69d058d16d60c683788b070cdc2c18bad06c5159615a863c89ef0134024818a811f03d427b808e8aa7137446e45158106062a278c4d703a10086010861080cf0084033445f8042117a274c02110d1139e01087c8829f00840a7444b8042112a272c0211635125e01087be886b00845f7440f80421392206c02109d1102e01085ea80f3008403c43db8042139a1cfc0210cb90e7601088c0872300843014381804218fa0c8c02103210dee01084f086f300845e440f3804203ca1bbc02116450dc60108632867f008445e43358042154a199c0210ac90c2e0108b1e860b00845a642ab80422c7213cc0211629075e010861483a300842e4418b8042062a0abc2950c1a075c58240dd8042055c58a40258042184418b402187020744207827908160aac1ce83db060a0c2c01287ed0e3e1d044008335004210e43c08371067a01c416c87f509221dbc26e85f6804b09e4155839d07b60c14185834d04f210d40e8840b081e1c8c37d80dd0e2a009419a870106e20cfc24a82d90e3201bc37e84dd0f650c2e13c8347055609e41a4871e860b09e420781d10e660aac24b871085b301140f18ba084f30dec20683d907721cc41d487cf01c20e6c1ef853d03a209e43e3895b0fae0b64205840f06ee1d441848305061610ec01186c50a0618d431185df092201bc19987ca86ef103435d42ab872207464ad840d06f20e740e886eb073e1bdc21d86e7081a1b541ec83df05560ea429e86f109ba) (ReplayFast.packedGroup 6 0xbb409183d507fe0f2c09f428989ea12f4241869d08ca1bea121c4bd0bb610ac16f8875186e1e940d086290f320cba066cb37016216cc2ec87c705ca0de437182c68163066c07581510f1a1eaa04cc243013207ac1b28845019a035c10583df01620e640cd80eb013a05640518b0d0edd02c62ec84d90eae1eec3c6846081330264066820b01620f7a05dc06d143902c606b80cf01620a8c17682e502420de2058c4d709aa078415182f1024214e401f876f032217ba04cc24303ce11e423f80cd0176082c1b280cf01ae135426b83df0162026404e815901460b12058c19b01d607445c985390946054400380b084870354066421180da15c2106cc050ddd033633980bb8176302c36280cd04160d941ef82a30242080415a803f108a1f92100c203033f0dc417240bb819a082c0f080bb0ec60ad40b7c8d307bd034e21b89b2817703340f2820b0b5e05ec26a80ba819b033430880cd0d8a082c0f785eb01a20364363818b07be04845b340cd841616bc06685eb16ce0bc426a84d70e81033610580cd08f211fc0f384d702dd0336030876700f61d8c06980cd041a0f7a0b7c7590b4e1d8c15c86a301ae1dbc14487be82ab15a423540f789060a8a05dc4f107be14e4151406d80da055204cc47f08f216e459782ea80db01b40cf816e80db026403680f709aa08440cf806d0176082c2d7824317d21b8410042438176082c2d780f7048601b204cc20b013203dc0cf806d139a0844102835117d21bba121c17b09c90266036820b033e03dc04c85db09aa090c5f48211040215442c242438132176c036820b08fa03dc05d817b0aa20eba04cc19f00da0d9426b820b0a8a01b4234893f0c66174c1e388a7087a0ba4121865b0d06026429c81910d090ba61e3843d00da11a42e988a701760b3c105838305d20bbc1218683174614e42b681d087130e2420240f781ee067c15480f70ad201b221ec2430d150ebe23b858506660ba20b2c3af09f103de10580bb01ee05943a640f781761bac0ac818d041601b40cf808b01762e5401b80f7088e18844e640f781ee0ddc21e46eb84162f9c0cf816f00da10f422387630b4e108420e84d70d461544245443d876603da21cc439087a29d450446d180fa0d8a358cb95006d0bae35182ea8c431d9c36885a709c912be3748446833f067c3ed40f78f0203dc09286208453266c18e882e833f02ec114816b00da120c1ef806d0906082c2a283e10452067c23f847901760b8c17784d706ca035c06784af0d4616e43788b9309461dbc0a48b5a8d470bbc0e883050e6d12be368807b095e074232cc4a31725088e2dc8222845301b411484d70416120c2a2817b017608442d781d107be14e415186fc848b2abc43b831d156908a6036848303c60794351811587be21245b3406d8416045447e86b1041601b408a8be90422081420e802b182e08a208ac20b022a01b430181150fb601b41058211070a13d408a865900da015405d820b0e3a0f7c102820117fa108415a846503be00fc122446583d22cac3bd43858e3a1fc208ac06d01aa082c108806d0fb61b1406c86c7017616bc08a83df01a2062c09085450dd601b43ed80d101b21b1410582110d8e062c09086fd022b01b406a878308ca15542b0829d0fb6176c036805f0176082c10885af0d8a13d406c80d106e2045430287350fe22e143ad890700220e1420086290716048a3c1c4650aaa158414e87db0bb601b402f80bb04160b94176818d0eb60354108475b860a0bbc2d78205056a0d440e8801106f204543e744658fb6082c1a0820b0fb601b402f85db03d211942a680bb05ca0bb41278305031a0354108819b01d616bc1a887ab067e0de409086fb8a160f62232c4650ad614bc0d946b181aa01b232ec09d179916be24f87b08447128c29b422196160a8a106c24f161a062a0ffc5870f7103de07b8a29041a276a07bc2230fc501b63ed822100da02b62ec80a9920a1362036c7db044201b42ed84d9097602a43c180ad0cbd02a610585a70fe21d6c006865e80db088410588fd01ee02a4036805b0ca503de110820b0fb6151447e81eb03de13642d780bb0f0607fc35840a9841602ec0f582210fb61b14057815f01520564223865d0e42108437d80f7036609fc0c540ad8416001c006820501591f3e09187cb879618a237ac00d0de91f260c58283850607423d8c2bb0405088611087b10dde1cfc3ed818d06ca02ec105821106a2181421084d911be16c42ed873f0fc91ec63ed8221013a028c05d81590d8a1dbc1b2820b0f921aec3d847c98d761bea110c7db0176082c3e3811509761f2450f82050012003417e865f04411f2610580bb0fb61f1c2d38be70cbe1e0a0c4c5db112105ee0bd818901b51f1e26c85d905d902a600380a909ed1f0e27b81aa8f832b3c03c47bf8da20ae43d540798ede01e40a547b385021c623d8c7830f5f111c018841d05f91eb62ee81d08f570cfc1cf478190a6088c3d74407876a101a38cc59b0e311cf63ac81790e791dbe06b80cf03151cf61a88421073d1cce29b81d08443088435ac73d101e0c8448d42298d6a08a411187328ecb102420283a917391d6e369875b00d91d7e551818a8ebb05740c547418e8207423adc221063e1ffc11188c48443088411486d30eba01b23aac5d707391d4612e83d88e9b067c2e747418a72))))) (q (q (q (ReplayFast.packedGroup 6 0x144e07b83f1878e08dc36b889e860b17bc1b283050a260f1c052809f014e0fc4610462982821dba182c5130bde0f1c052809f014e0c1416782ef07be2c3431443058bde144c06a80cf078e08cc06b85db09b22aec36584bd181603dc182856b02ae0d9416780a701160bbc319850b1756280c08f83d88bdf0f1c2898365047a08dc31682db0ec9144e07b85130bdd18ce010812f0c19144e06a851301ee17be0ab86788a2703dc28983c706ca18ac11b862d0cf204c45bb841b182e227a2d4c871069a21da1bbcbe911ae01a41ef83770f7a22740a541c98faa0722289c3c70bb6136425d8513014e16a2289c5db09b20f1c11e823705ce27ec0c68be90bdd13c626a836517ba0f3427843f18c5a1d921c6c269071a09aa1c5c687065a060a093c4b90801045e5cc84f881ef0a7c07b83c7022e0e2c05280a70bb20d946058b370d8a136406780d706e212f415182890ac20b740938c370f4a109c3cc851287170f1c08b829f054613d424185610bca0e2c1f8451387b210041c6851287e308dc0f589fb001a1eea1c5c3c7022e0a7c15184f50b7615845be82e10bca120c03080d101b230dc09387a50f320e2a164c08b0d621b12107c1fb041e0b2208bc29f022e0f1c04f80a70c660a8c27a86ff09ea0f1c11a876513f50cb61f8840485a70b4c35940b7816e0cb435b40b7816e198a196c6c3065a1af2314c08b0c521dba319c633054518ee1ef83c7014a027c053836518161b140f580d7108a2c341e9889d0f8118ce14f8117078e0354053808b059e120c27a81eb01ae1184314c12f0c43054c3304117853e03dc08b42b986ea1b02129c0610a3a2c3407983d2822f0a8c08b829f09ea094c1ea82b9031a1022129c36504a50ae638b88cc822f0a5414f80d901a20d94030805f00aa176c1e384f50d8a08dc2b0811707aa2f643d281a105720e340fc82690f96171230dc61b10220d1c40b461b869a0d2444a461581060822306c1530cb5181646a84048bdf0f1c39f85c5046d174e079814e8b6b08ac11b4571978a23c208bc12b17e2045a2b6cb2f03a1151624185d90d8a302c193869d06e210aa29dc84508b62124189453585b221245ea453181b203440c5452b8f7601140f745178a6a07420e6c5db064d072e3ef8b7c824f049c13441c18376270c41c81c1135906ee30d81bb039a072c42644e1966213920dbc787036e1d2a1f2c00707ca13da232c4f7035d10f6422821a87af0bb42da82e4878f009434c438b8ac2176c5ec83d90f4a10040d0838b0c510ece17e889e875f0f6c36d43998b7219621c1c52b05d90de61ef853912690d1629c83d6867f03ac19f432f90f22a7c092898085a30b44330431785e22c2c009818b01e20a4a18ac6f50315084e1bb821282af055c60042eb8cee19ec1f3867e85d314c435142b98e5a004c079862885430bbc0c5428988561692141cb890ad5086e3ab83de84330eec28b4207810a050c1a242038d4622ca100cb0d16160baa066c377076502ee24f820281330bc4213853706f619a2012c0cd0bb60d94036820b0132035406b80bb0d8a136425e85a7062e288410a8025063e086a05dc0990416035c06a80cd06ca01b45ca84770402085410c82070175090e51e89c3045a2922100c20b019a026426a8200804b009432f420796de00963c68024840315442ed87670b0a139424f84e0833f067c39340998ce6026410080cd0bb6082c058873f09b212ec30287f10e6a241c0c6800904860bb2100c0cd041602c42d781dd09aa1392010c021062a062a04cc1dd016203342ed8099041616bc5f487f10c19077603687030f2a08bc3a4419f86962afa0c8c4b9081104fe09f82f10b5e0ae43e4413f85e2080c24b849f05050336100813f062e0a2410380cf01ae0d9404c838300da085410582a1019a077433c413f8512081c100809900da082c09f83990552082c09f807b019e035c04c806d065e055c0cf82e9075e064437980a316160de20c8cc0b0fe206421d7c20b0ec5067e03d86c51816067c15c876f16161fc405187c6833f067c270439985420cbc0ab8678865f2154520831f148d0a26103836501320cbc1448383843201b410a83df05520484595888106a30adc3b7432f813227341058446862f01b452e413f80f6033c06b8365027e08140038421062d02ee036821b143602ec18e8850843301b43b9879504321d22175c4590a750a2631582a70421081e1008099041605ec38b873f016219cc1038421093627343e38391035e076c33c420781320f7c105867301620aa410185eb056a2cac5b3420181b2034406a8099016219cc10082ef0572062c15482890bd5080606a867301620264105820718161b141004289954618aa103c9cd040d04fe03d87630d761852061c31b11d1026614480c303d604fc04c806d04160d9410a88450f5e01b442d42e994a6215c18f8a4e8513082c04c806d042a23441b2813f0ec61d9c23c80c301ae2e5431d828900da286c11682c7906e272418e89c6851329545288347149904fe04c80b08187026406a80b180da030c4e288e5045e295204cc20b013204fc2ed848301aa2cdc0f781eb01ae0a74058413f8132120c105867309ea12f43f8800d027e07bc44281ea827f026424184f50ce6126c1058735120e1fc4004824306ca0034008862d166e03643028289053a) (ReplayFast.packedGroup 6 0x2c5c42281af058a003c03c83f707d61d42029c3c7004a03d407b81470a5e02dc17883710bb6055459b84d9097a0a2416e806906ca1cfc1498845035e001c61b86b50d4e0d2c02940698f4e212c03440b782aa00940a380f70bb603d41e38365166e136425d80b7023a04640ef81f197561cfa0efc17d01aa01a45f489bf1096267c16d8604816f14bc178829303362054575800d0092275c0ef876f040608d40f88615029202da101c12f059e022c31041df933e1c5c3024155828e009429780f7078e0554052809f0ad2072a0aac02502aa051c2ed84d5073a03d41e3873f17d208dc115823c82ab051c01280f702a9072e585828e828f03dc07a80250552195207bc14701ee176c01282f10a5e0f1c05380cf013e029458580d7031603c45d581df09b2035404580f5039603c409789fb05ee08d443a82cf04f6076c30641df8bb6135410e81d0828f03dc2ed81df09b212ec1e3820306ca0c9c07a8237047a091c12f8c3f0aca00340a381af03b60baa0efc02501ee14bc2ed82f103bd080e07b85db004a14bc07a82f1078e080c26c84bb17d2097e11b82470411080e2ed81df864e0f1c26a847d03a20dec213849f046d072e15b82bd046903de1b2802504be03dc06a81cb078e027c0528b0b05e214ec10182870ede135426b81de8397009407a80f718160f1c12f809f014a2c2c178876f0516072c11a428b81e20af43cd86148397097c07b83c7014a009404f8b0b05e21dbc15b81ca84bf00941e380f70396091e11b82b50479077e16081d081ef0aa407ac365004a03dc14e80f503be078440341df804a03dc14e80f503be0f1c052809f1616302c14981a5108a09161238baa81eb009407b83c703be0294053829d160e035404f824516160bc41ef825f08f211fc11a80f504ba2dbc007876f114613c207ac3c901ea183c5d5425f804a03dc14e81df160e03540f5424581ee077c1e380d50466009414e83df048a00fc0d281e117562cdc166863a848b00940ef80f7053a0f7c29c80d505e22c1c0f5847f048a17641b88b2f09aa145a122c1df078e03dc012829d07be048405382f106a20b9a0efc02501ee0a7417883c7048a302c12f81df00be018406c80d1046e0c5c041875e84bf091401280f7053a27dc12f427d869a265212fc02501ee0a741228c0b06ca1cfc21e8292848f0f7c567825c848b0f1c01280f7053a0bc423c847f03c2135411b84d7100e09f41bd887303a1072e44083de81ef072c06a80f684070f1c052809f16160bc4307828b175603c43b741cb804a03dc02f80610406120c2ed84f5064e1a7425d850b03960f62101c0f700c2017c01283df03970f1c595823706ca2f4444040f781ee120c0f740f7804a0d941ef88490a72069c44081ef09aa11fc26b86a280a70d5435b402581ee014c0e58203078e091c12f8b6703ce066c07585d906ca21141ef82cb014a029c2c581b5004a131c06b80cf04f207bc597847f09aa145c2488777048a10dc25886310bfe13cc3fd897485972e540f7425f848e03dc02983c7040617641b281cb02f61cfc5b3825f08fe2cbc0f38151046e001c31683b284bf176426c8c0b03da1a4c3f2424781aa097a101c1cb16ce072c029824707be0f1c165809f014a03dc1828b0d172a029c23f847908d2079c3e2836509ae13543b781b3001e080c45181830a3e0ae2101c47908fe13540f38845172a1f141ef8b0d09ae10342138c2104062d6c0a482e684070e6410184a2860b0354165c053048e097c1b2873f02f61c5c07b847f08f20f1c0f382370c5a06cc1c8868684bf091c0e580f7078e08dc1b2876d0c5a1cea123c05301ee184402980f703de072c5b380f700a6017c1f88c17048e07a20e5c0f700a6120c27a81cb0a5607b20e5c05301ee120c2ed832700be06cc0f4405380a618ac16580530396154423e847709aa0ccc0dc86748397176407b84d9026b12ec25e872280a70c140e58377139a0b2c12f8b6d078e029404f80a7011603dc1f080cf00a62e6c2f283f70382313c61082cf0cb604d4346437783960f1c165825f0aa2029c2ec8b31171e0b2426a81d0860b035412fc1cb060a0ddc4e6873f07be144c220825f172624d21c3c2dd04110dde18281cb09aa05ec27082ca860b18cc0e5c2cb0bb203dc26c86c518162cdc25d84bd060a1c8c06b83c7014a027c05381cb07c20f7c16e8b0d0fca197c00783f700f10c1616585d9078e136425e84bb166e302c07b8723060a1cfc0e582dd0fca197c00689fb046d0c1607b82cb0bb20f1c26c84bb097a1c8c60586c501b208f416e82e110960dda165c3050cb218aa107c20f0595014e22c845b07c20f7c58683d3070e014a182c4ef060a196423486910d06149c1ba44ef860a2db427780f701aa070233bc0f1031519662ed8365060a13bc1e3847d08ee029c32c82350c5a13542a8838a8cb30c1423e8477078e13bc05384d50aa2176c35182e689df0c141e384ef02f6135c32c867708820bf411e82370916002411583808cef196431585128cb30f1c11e830509de13540bd84d7078e15442c284e505ce275c2dac0b90b6913be1e3823d0cb213bc31541b981d606e40df87488cc71e542f7c34d0e0513be2ed8365060a11f423b876d078e08dc31684d50aa20e2c2f7816909dd196618286338eda144a0dbc1b701d517be0e88be90455)) (q (ReplayFast.packedGroup 6 0x117e22f831887e7186c44340858ace15541b186e7010a0fca0c1c0830306127c2e4455795c2228418e8aee8a771e2c595443988722d7a257c05100250fce1f9847085ab15ec1a141c39532070c4794217895e07aa0c9c2d50d3101d603a8193063a085a29bc2d3033f067c38541c38696070a299c02512a2036a138c18b01da09c2296cbab01b507f60fe81fb02020b9a124c2490ca514ae0ee84968a4f1934328852706ea19421f3c06d0d550b5616a866087131a6c34f83e70d2d07fe0ff82e6862b051c0d94069802201a4104407f8412185403f83148493092433c4117880a0e2408b4181880a050c34340b780da02da06ec18101b909c60418270894712842514133814e04ca28dc17f0e790e66177863e820716fc1cc40dd82ea0372080c1030202004a168c6b305a21a6228bc4230a6619a2270c5b109c114560ab8b81037509ae136806904d509a6076826886af0d5c1734513853a1eec0f5425b8032096a218c5c506c510be005881e885b10c421789f1085a27b20b6c43502d9142e1e783de8a0f29a45a588648a0b0bbc314450183d60aa227cc0bf07bd13c60678bea89df2234062891683571c5c0d5870481cf14b435f40e583d60a7461440ab8b9e02ac07280e70edd0ace14082a283e707cc159420d83d60a741cf41ab8202040c10640498f6a06ac365804906c50b4e169866086270fbc18944e980121d820ccc43b161e0662218c42f087610c456f44e18b7216fc2e1851685430a8413644a3810e0afc104449d8496102224cc7a9109e2b4418f8ade87eb2e641fa4473866e14da120c2411735118e18e88ae882323a418e8808881701fc28a411f88e6190c32b4115823e04541e2c5db01530094054431386ba062a188c59909cd0c3e18783d885330afc189411f822a047c178828d0bd214bc08c84d50383176c10a840a823f04542418297038219e205fc11f017d07261e4892c822b04540e4407780ee1b420e4c025053207b40e4864700b616a41e2429985320c4401281c103ce191c208805b09390c46012808b0382079c1e28646817f02fc1884299804a118c24c8298893b16a436c449988c601b45a1429989320da41ef88490532227c5a183590db203142d442998ca20a64326449988c60094040849888c7079c01289cd07be07044248463088e084224cc5a9101511ce556870d10e1118e040866e85d330fc1748b7a884b310437b4411913e306c11b41ff83fe1012206c00706310a5e14b867887f31da40ca4313893e162204bc09706250a46422829087b72f5c1b14393804a0da2189c31310150dde22c82e2860b13a4182431391fe075445f41c5817e2e820ddc1c5038206ec3e8429190920c4c31284630521052e006814b09ed0d463348b6c845f218c41b822f10110cfe28384110a010a5e14b86ae867b13dc5d043179742003c3cd43058aae152c19983db0a350a96076826e848701b41214289876e1022125c1630eb9005600a80d500d509062cc8380845714bc18b422382be05640c5421d8b7e088a109c01301db03b433b41c78b8616dc2b54015802a0874084c24b0cf1030e115839280a71c4438a834b069a263200acbe90029005e21e833c802b005446b8108802b17b400a82a5043a15742ac854d06aa0ddc1b3841706b61d4c0e8401591ae005400b805301861b341aa8131988e109443540c385122d0a029c29f002f0054152806b00a60d541bb801707b1014e17883d9024214c41aa840d07dd00561db82a5002a083c2b1855100a608741a8836706aa2d0c15b835b06860fdc1fc86a116920902029c015054a0f545ea856300d6034410e847306cd0056152821d06ce235c1ea806b01b2034400a8499053e21d41b1875304262d0c1f786750842071a00ac2a5043a0d9c46b839b00d60364068852f0932127443a833f06c6001c02980c3084a128419b83b30ce60054098866c81870bc41f7818b050a04c415b825f0cd9014e29e82b7060a014c1a680c311dd12761b3856708e70d541ad847289330ddc1aa447397d6105c1ce413985e22c2c265818b02721012152c2a507c10a8607880ed054209aa152c3b508e60a9414d8b4288e70d541bb821a88e310f41a144598ce60ad4058435586aa1c92125c24b0d7d112e2eb856a887b126438042b784160ada206c499093a1b9a099c18d0265071e5bb81c687e3141451a429b853619e21e3c50d06650ece123826e87471c241a687b6803f009c00f422b88e608ac367439384561a3a1bbc35918661be21b2c2f10e650d562b883470696239a138c2bd177e09c200bcb2b002e09721a8c421083a122219fcbe907262eba00fc01f004622b2193c13d0c290c164e785c114ed0bde1b383630597000c5ed8c3e858316fc2dd84f909c50ade4688672851717745a442898d120a5c3644257949625541d18a3e845711c4237869080c7002c031421d804a01aa10ac5db0b09083e0f288ea840701b410a41b980da095a0dbc1b9036d077e2608582833b01b40ce415587d20ec420e83430022107c1cb414783360cfa0a0c5d10b5503de178844a81eb01b434c40b7938e297c11788e680f301b44998961045e2292034c141041d014e5308a37138e219c4ac4025828e176c1e380b706ca009429782f106e203dc07a8155166e136425e82890cd20b741708053014a027c06780d70566) (q (ReplayFast.packedGroup 6 0x8ac19d874f0ac60dea080c01f01aa08dc05f401f81aa007c0718c410113073c3a38712803f0054012836701b2034406a809b090211ec29e805f00c211a4082808909c6136c080858b1602043c00f83fd0869043e26d801500c209e400fc25106aa178400f806d0331040625986c3004a1afc25584ce81130054030805f013611ec240802506ce041406c80d103ca04045ea82310a6a0ccc0c08b57179e004404485bc820b015c39c81018a7e0c1404384a116f630fc00180130a521604133838e8137041400a802506ce036406880d50202026c02f806103ca29cc11b812b021e0d6c04380031882004c26582010515043e29f80fd021d04ae00a80d5020a1db40f2810b113d043e52488e30696290a082c015004a0d9c06c80d101aa04043b6805f00c2079411b8105021e14d45b3410f8ae214fa082c087000631040098b671616132a080c76d002a017c02a80d502020d5415b80570436240a080c06d002a078c012836701b20354374876d03ca01540808105113e04ac0878312820b1b542a3410185e2038c2a383a281d3135406ec30b075d0306012890480af116c02b40b989fa0c1a055c39306cd02261e78190810b24041f3403f8082030201ac03f0ad202240c685330112063401a802f019e037404e81d7002613dc0f5403f807e11cc1518035010a00fc0f080b9020a1c5c012809b0dd208143398413100e03a45b580f5015502fe07a8354817300d408282a3010a00fc0f080250dd2097c4034085806a021401f8473020d02ae012814a810b021401f81ab01132e3c01a4085807e1cfc38b8035010a0e4405586ee810b07ac0428035020a022405c87f10f660a8a05cc03f010a07ac38b82a304f60e0a044c2ed010b00fc11e803f006a0094044810709d2146417089d705b617740f582370b6a27ec0424089807e1cfc38b803501120e444eb80ab81720402044c03f046e07ac01a810501120b7415189fb0f65022601a803f046e0ef4222803512be07ac1518b0703fa0b9c14081a705760594213408583a20a040a8403f806a00bc06780d7015603740c5809d044100d60428569007e00d4072403f810a009401f803503c2085c073403f810a0094374809f006a02941518b0b010a08d40f081390ede185416182bd0b4a16c40f94035807e05bc042820d03c215a4299818d05c60a8c01a82b5100d00d61518533031a0b8c2be873f059a091401a83df004a0d9c29981790e2e02fc009808906b21d5a122c0250882121422d8378807f05bc16e8085041a1cfc0f08025046e30fc1b38569046e009404d86e9054608240068011076600fc1498c1f0b7e14fa0b7c20d0e7e05bc1eb81790a6505be042820d0e7e009411b816f031a1bbc09980b90b6a08242e283350dd105be042820d03c20b9c123816f0ad20212106c08503c200942b483df01360a8c090803f0c921dba0fdc92715b20d2457841a98fd609520c8c04f0245052e35484b70d5a12ac26840e784061a62042c085011f009434c806d01ce12b435f4085811e029c04281eb02960a742aa8567035207dc1ea8190835307ac11a80a701ae07ec0d486ff08c21d9455541a9819e00940d481d083f7033c012859504aa06a617b84a309e1052e0428235011e029c05280d703d60a5401282a304fe0694140876f17561b040a185050c2a1714248841d093e07445cb85dd085a162c200839b0d7e11bc1ba85210a46231c2a44085811e035c06781eb010a052c028869303ee197417683cd0e31052e042808f03d6052c14e85550ace035c067802503520b941eb8399140210842788b4916a106a606b820d013a0f9416a414b854609fc1bc80f510b5021604781eb014e029404f808518521a4c257827f050214142c14085811e07ac12281fb0ace155414e802506ce027c05280a701ae033c16e8c5705aa003c27b81a9029602141d383f70fed0e9e1fb84e30cfa0f6216ac02503661eec0a8842105aa13c2122c2a3034a0912106c2e317ce0bb42be815083f7029c1738233080a07fc0a486e30edd023e04780e581621c6a047c1eb03f62c1c047820d01ca03d439f83a7076a216a1d3c55514ad08360f58b07041a091c1738b79082a175c289837a83f70e9c14e81fb03d6039439f80250d3219cc15b85af0a360f5c2eb8151001a1fc42c443a783f6009436086990b321b4a0fdc1fb0aca039410583b50a7a0e6c1d386b50d4e1c1c24c8867000115962b283b503f5166623786be851730fc00182dd051515960f5820d046e1c5c0128565093603f43d0885a8acb11141518281034e166460d85648b3300941b3853f1256000a2b2c7190d0d07ee10681fb0aca16643c485128b33159407282370e62009461f85898a7e0d9a2b2c20d03f608dc39f81eb004a0a8c140856509361e8449a456583d60a8c140820d046e00942c182dd05761eb2106c2370e7e1c5c0f58025031a1bbc1708133017216d42e2856508420e7c10682810f5907ee0f581fb053a30a42c2c58f0e0d07ee11b81eb004a07ec26280fd06cb0d6c1aa41fb83d60a8c14082370b06111416e81fb05760d922c1c71905cd13e630481b88273027c06b80cf054604e45d5802509f20d9a1cac3cb07290a661bd829903a10d9601286e7054617741b2457181fa0d52239c18d0a650876239821c83230644200456582662e922acc2b504d1) (ReplayFast.packedGroup 6 0x5ea01dc03b006e03ac0cd8bd903d501ce362803b96a600da018c0eb0e9200c40de80e30f2500c601d8797006e2e2403980310a7a02243c380eb03361402018c53d00761e5c01b83bb030e00c400481dd04322f4c021869880e702243c3803b0f2e01cc2af86c080e703ac044878700761e5c01b819b171215840f5869080771d2404d8729004600dc075803b0f26113403987910ee21e1426f879f0f2a077427f81310f1d01ce075874900761e4c0de809b0e52008c5a085fd0be217d430b803709ba0e8422788bb164a162c1f1814d080d00ee3a4809b0e5210ec044878708d2038c62d85f70dbe17d42fd861700761e143b8879109ba03841d0822280771d2404d872901c617dc2fd85f50c2e02243c38c5b0dbe11a421d80df00761e441d0813d181d00ee07580890f0e316c36f803b0e92026c39480e30bee17d401b843b00460bbc1d583010e060774039878f187e2f943b940e3806e1db42e6409b877a00da044c7a301121e4c04d8797006e0a543b587290a7a03ac3a481b7087617dc2fa85fb0c16189c0cf87910ee213243c2409b81121e4c2ae80890f2600dc14a80eb0336026c3b681e6811300dc04483c108d20a543cb81c70b2502262348295006e16dc2e180890506038c2c987968113022439440e3971200da044c1250dbd00de11c823101c603ac177803701160d340448c3f047e1dfa11cc231006e038c0458662846308c43ca80e304622e342f74231971a038c17780f5046e30fc0444199804a0662115c45d06a108965c285170d95088e09e837c81d30fa451980e882ab227c1f9812500a502ee468849701761cd408281d0826305541d882ff0012002c098422187960f62020c0d50081085e10b840908020f8416b85d70e3212e210bc3b7051216742cb82d703a104162df810484270c5c5b6420d836a1452100c59f048107f65e7871683e7030427a415b806a0a7a061c0c3148d042e27081f2808708f41c382368003010c4ca89a900020d341a388b713461bb44188065063a2672032c3590155015e1ac86f8808728b402185ed1061010e021879f116d010e4d389a9063e010c4ce4001800220c44d48057116e01944d3831f03fa2672032c9a900ae22dc516827c80af08040008831135200943a1834713460c8418e89a7133a116c02b8c1b0cca012c3ce83a5044608d2000c5ed132a00941798001133a011c0858065116d042e1a689a880032654000831b134d0006000801f0952258a000c01f0002078c035400189ae13544b189a90eda2654085899d1296056c0368743036a079423c847f128625fc27983470bea268c30081a3047e09d44a9800106f62dea085c9a902160d1c4d142018f3e26520fec27d008701641a589a2808301943ec80410086087a0f9c52907bd07a624183e083b313ac1ca41d785820d8a0e9c6c305c21982022c065008a04e20e7c6e51469072601a82a8838700d40f741ab9882021c10941a78dea102a064c64501921a020cfc4dd08a5053e21f87f8806300c40c3413d89ba189c56e85030b960494112400194762a7409e8001142208fc513814f15260b2c11988d0829f2a741a3879f1509000654e814f10da011400086dd11ed053e0a78a9b0642067c5428a93153a0d2c3cf88f6829f053c16c886d034e2a2c0288b9500ae2a7454283471525069e18e8b951509067e190831f150a016454541678a5e112a0b0c1f7165630a20adc01f00d5053e54e813d800223da080c63d04ba0e3207bc4dd09be2a5a074c4710022053a01fc0e905c203dc01f8100827707442738bd31689040644f858d047500fe05380e9007e0dba07bc06705c203dc5b385d7020211d2095c6b3174e1af2080c2e101ee2d9c284850d020210842bc826b091e0a5c2a286bf0baa03a4033812b047216340cf835502761acc35782af096e09dc2d6413b8386133454888f506922a0a080c597020104ae053836e820303dc5b385d70a1a1424213814700ce0a5c2a281ed0dda03dc5b385d705c214342848427028e019c14b81ed07fa040409d84e90e0a1c72080c0f716ce175c17082390a1a1424213814700ce0a5c0f68209091e04f45848ab70e0a10ba07bc3fd07c2019c2eb852f0ad6165c03385d70a5e15ac284850d07f60bc40e884e303b214ec0e4812a81d30b8411e83fd176503762ca857e814316c40e9406784c2029c1b7802506d20b8411e806707fa2d4c25f85d905c2022c01b80a101ba2df2050c0a105c215f42bc8c5280cf059c130403f85c203a42e384bd007e08f4012816102b611940338114807f0b842ca84bb097a10ac1fe84bf004a08d411e80f9041205840ad848f09da1b6c0f781e9007e03dc23040e98bb20b8408084d9047a2cbc0b382c907fa03a45be4101804a0b842bf83fd0356069c598847700d6095408a854b0201069e01281a6835711f41f041a7970e0666035811483032cc459b4081810221520b7c43707f1059617c82fb083610320a8c4411261052e1ca818a827307a400a412b85220972087c1b5002a055a082c18507b504060cd80eb078d026e178862a803f0054030809b09020bf400a81e3004a0d9c06a810106b6017c06c80d10136120423d806103ca015400f810506b611a401285510ac60ca433182ab087a105c1f6842706261bd42bb83d507fd007e06a801f046e03d2082c2f1051a)))) (q (q (ReplayFast.packedGroup 6 0x1c41848004817f131c27c40bb80ca02ac1ae83df00fa105c0a58757084a0f444dd821f047e0e9418a89ae815b01b426a84d7145a07a41db843907520ee41cd847f090611e401284c704a202b449c89eb13e227bc4f484dd01c2124c1ef83c306fa186431784b116ea162c4ee8745046605ac081838a815b28b412884d509ae021423f8479004a02b41a388410176028c18e877c8147028c05540bb81560c744f9836101370f340a5809b050502b60558a2d04a2021423c80970cca0d8410f80ab06c211e433284d509ae120c01283df079a063c0a5809b065a04f2051c66506c20a0460f40a189ba0384111409d904e222444680e109ba1fbc1be408589060f7c0f181e5090621245b3809d004a180c3b681e5010a2d0a04ec1e303ca120c3b6803b046e0f7c42484d509ae11fc23c82e90e7502160f281e30906015403683df1092021204bc9f913de0c74423408180da08ba016c5a3047900a60a381ae802f005c0168029013a2d9404082df012e0284051836d015a2c0412040ad8536030a051c01502ae15fc39a81350536084433840a18052005c1008080812f04a41008340810300b407a8029002e2d9400a802d013a025c14d82430101025e014809d0bae143c28685090aba068404b857d02762c041b54097802e00540148b650aba055c2eb850d07f6143c2cb813b16020baa03dc93312c208b40154017802e00a42cb859d07fa01ec2bf80a280d307bc0f581c70565005e00b809d00d213541b540698052005c21f8b01097e15ba00bc09d0052005c580802d00d20284583809703dd028604e8069005a07ac04bc385005213b404e8bc7085e09ba034c097005a123c39a8068812f05ac01685a701cd005e04b85b30b7e00b401483fb002e20fc05f4097805a00a41fd85a30b4e2f1c101838880f7061c11d402d80ce027405680a2805302741b785d9005a0b7c170802902c602ac05d80698ce61a62016c0e50053028c2ec8029005a2cbc1b9402d82d60372014c16d00d200b4036802905be05ac1fe867316d22d4c1aa40698052168400a80a100f601a4016802905be05b404e81630b3614ac39a81850eaa04fc04b40a180f619cc016407b82d600a2034c069005a01ec14f82970bd501ee014815f02b206fa034c0690cf100b60b68698805302840b6809d04b2022c3ce869904061c8403d8447035200a40c58487005a032212cc16d01621a62104c63d0d9905b6170806701ba028e1b7809d82da0ff4051809d019e09c410f416d831a05b41fe8bd90a6505b60c68533041205a41fe801501a205b2104c3fd07f60634299801500c2017c068825905c20b7c2d085a301ea0822145c2d703b5082605580bb06aa010410486cd0ce61a9204bc29b0ca61a6404b867885072e64332821f08090a0610f83a481f30fac07c427f804a134c35f427d8ef227c213dc40f09862eaa13cc89311320d2c4094277988a08da0b6c18d179e03540b6427581da004a138cb0d07b109b625288c681d321544e18a4b003610ec2278197148a17ec5a3862707e100c601880e882b700c40ad42178062085a05dc0310175076601881d884d700c446741a78062069a0e1c0310385072601881c884d300c4205413b806204ea066c031019900d6018803484cf00c422f426380621562130c0310531097e018826884a700c4232424b806209c203fc03100fd05b6018816c848b00c424e41c180620702120c031062108ee01883ae840300c4100421f8062087a11cc031067908c601882a4843300c423840ed806203b2107c0310495005e0188016841300c42e941f58062094a0eec0310a610086018802083b700c438c41d180621dba0e3c0310ab506fe01887c2837b00c427b41b78062139a0d1c031073d067601884ca833300c41bd40f3806203ca0c5c03106e1061e018830a82f700c413c414b8062074209ec031031503e6018814a81d715a40cc40e38062139206fc3d50a75026e01885d90ada1362044c00b04c6072a039cc3f086101a60da801503b5018e0bf835d07e900ae015898100c628b44c340639312018c4c28069069622aa034c02b0f3e2602031c063104a00ac4c08059063e260a031c02b0bda2602015c063130e00ac039882513120c6c4c1846700ae026a031c073104a0b64015c9451312255c01589870636260c1a38985047e306c4a6402b80e620941078957128a01cc412808912e606fc49b819d0bea18040158983034609cc13a896500d2037c20f80c100c609b2034c03112ae24dc0ce85f5130625cc0df8601047e25340d1827512ca02242108069047a313c15f838109ae0dba06fc957047e253406f823d00d1037e49b895712e606fc0ce85f50c02068c13a8965047e25340188073104a262437680ab097e135c1a3837b16f62612034c0df131100ae0398825128a255c4b9898917aa00ac22d8849047e2534060806901bf234404d40c189022d9a034c073104a262411a823d01f210a403484a1013501a621382090b0201a2039c073063a260a04dc3471309022604d80891049026e00a806113120354455834d186e2602044c07313060c7c4c3831d145a2602039c98900e6260402c898506961e7c455407393120d1c032898480830d6c055403b80620102016c1b5005a076a01bc0c106dd00c601883b5006d00c6018803700e600ec0fa80151766) (q (ReplayFast.packedGroup 6 0x9c0544005852a009c00a829b0bb6302c59b81cd031213640028297097619a42768b8508860454014800d001e275413784590d31009e000829b0002005414a8a2d022a11740d6805308fa0a540008015145a0454013803d0449009e00082950aa211f42ed8015145a045422e8215004d014e0008015052a28b408a801700e2014c297800100ea08aa029c053052a000400a8a2d022a117425d8253064e057411a405388fa000400a8295145a045400b817700a601c4235807515d62e14006826513f609da03ac52f08fa176c22e839d17320984002823680e3000414b40538002005414a8a2d022a11740d6829502ee28b4235803d8002005414a811500a607dc2a885db0d32135400281c1073a00f4058801116b9014e2ed800100a6066413284bf15ee0402029c47d0bb611740008b85073a2e643da80de809f17a414b404b804a014c084804f01ae014c07a80a50156027c067845700e20b141af84c1014e012c2df801f006a03f4240874f04f606cc0078075058201dc08b82dd15d901de22b85bf0b2a045a03ac17d121a092c61040718096007c0318053004a0422037c1bb0cf1018e01a81e680a712cc234827e809f28b4012804f091a03f41b289a4809f02ac00f873f0e2e09ac1ad8569145a007c5c78154809700942f9403d80ea1a62002c1f3078a15a400280aa803707141b140058036135403b8b9508fa07342ed8551000a0d8c0bf8179019a08e408a40278426026200dc01b0bb600941ea803703ee136427a8b9501d5006e5d98bbd003600042b487b50229006e2ed801b0cbe136200dc025009e012c140401982d208f2002c14b17320862000ca2d010a11fc2418479004a07a41dc84d709aa00640138959104e01e40008053115a03141ef82e9046e193a000c027145a07a41dc8019000a0edc00089930752263c26e839b010a209c00d81b50872009403c81950bf6189c31b898112b2131c05584d509ae11fc23c8745046605ac4a783a5092a08fc0b789470b1606cc2028b99043a052a013c1b5010a28b40f4839b07520edc0028019004a00f4105806d016e1d1452f8a6110b2009c59d8a4c807b001401184c7036a28b40f4839b07520edc00c80ab09aa10e423f847900e22b8456d80e1007a178456b809b09260d8c0b780630b1610140a684a6807b006451681e907520edc0388adb01c22b840da839b000a131c24180850772008c21c8195004e17d430b809d0bf2181c05584d509ae11fc23c806506ba2b4401e85df00de105c0a5807b015a0f8c19b80bb06fd01ee26384ef037101c60da8a2d03d20e6c1d483b7000a00642348483010a0ee40118439032a009c2fa8617013a17f42f884d509ae11fc23c8025012e01ec03280711222031409283df04360ba411b852680e3131c0da8483145a07a41cd83a9076e001400c80ab004610e40ca85fd0be217d430b809700f60d7456c84d509ae11fc038407b945a00640f483a915b20edc00281b5087206542fc862f098e02ac26a847f08f22b4c249834b02de2dd4488858b1582026c0b5836302fe1a1a013c5fd0be217d430b802314c2025c52d401983d20ee400c808500f601941148027069a118c4014027810a07a41dc8019000a009403c807b00ca08a4055835d004e135426b847f0906131c038c07d082e052c03880ac80f707a451683b900320214050809b00a501e6105806d00f21d1403d40a181420d1c11440a190560c744cb401983d20edc5168085014200642f0809b0aae0d1c572831d112d006604281e907360ea41db8005004e06d42348a2d003201b405584f30142028c2fa861709aa135c23f848308f2131c032835d0aae0d3438f807d082e052c05683e3066e22ec05dc4db084d02b603e81b5068612440b7858b080a1bc410f40a391362bec18e834715d20d6457940a1800a06d42348085145a07a41cd83a9076e006403684f30bfa17c42fa86170156009c26a84d708fe025c0508359013607ec1a3834d1241026e055836108f2135426b847f004a026c05140a1804e13cc2fa86170bfa17c404b80a1015a0c744498347113102b6573834715c5028601384f30bea185c2fe85f1012e17e431784c701420c74573834d123201f420b814b00e22d44248816f16ea162c4b38ac68143009c27985f50c2e17f42f880970bf218bc2638899069a204c03e84170296042c24881df02de2dd42c5896710fd00660138439104217d42fe85fb0c2e17c4055801906b2141c04b8a63063a217a04bc4dd1176113c61c8b248033006404b834710c60284538409790ba0284535401994ee0d1c5374005945a021400289c7139e00641a389ca80330194163400589aa135c51681e90772021423f848308f202b40328005003224ec18e881a803311e4241847f010a28b40f484d709aa02b40028065076e0ea413e801913ea0c74421401980da00643f78552803302ac0328439004a131c30c86170c3a18bc31a827d012e1374506834d0032277c4628745046605ac03e89bd082e12540a584b10b161014038c3370215006601284c7063a201441d807d0e8a08cc0b58417106a0e940a584950bce12c422a858b1066101410e8314800b01941db843907520ee41cd81b5004a20f449c89eb13e2279c00c80e1007a02ec46180c5000a02fc30f4005918613744f7851106fa0f8c00189bb092a) (ReplayFast.packedGroup 6 0x15542b38003107e00d4019879f015602f414f8c37185e0ed40058007001210741ec817502ee0634018807b024e2bac021829306ee19c2005cc37185e0ed4005841f07b2005412e401f8026000c3cf80ab017a1bbc39f801f047a08dc2aa8c37076a1024038800905ba27ea00fc0030d320174040401581f20e5a009ca2d021e28b400181ef0cf1000600081ee8007023c06a8237002a017c03080d101b200dc04380030026067408d83d907be0e6c29e8c37011e005402f80d901a201840d58087002603cc60d802d0046035400f802504161b0c01084ab0d7d0086010881d01ee248c3954037805a005402f806101aa00dc0fe8143080900de01280390a8216ec01b802d002a018406a8c370c0a0f74158803b07aa15c201dc0ab0982008c00a80d9003e0f7c43a808f12d60b6c03f403983ba02ac016801501b2007c33283cf0842119c18783b9007201fc0d387650266081201cc96b027100de00a80d101b200da016c01501a20364016803781e614740418036805b00e400b802d05ae0ab461f86231556060a016c039187e034406c801501aa023c011801f0bda1114055803b07aa175c0168105089608f44b5859b04c6011c0eb402d807230fc00a805f00c203640ee85c5167e00b201dc02301a2036400a80d50bda02ac00f8445007230fc1ef803b03ba09a40398a07079a2b2c151873a80770f7c285812104be075a01cc08f002a017c03080d101b2093c02b81f904e900de1d480788047008c5b083b7002a1534011805f00c2036401287cd07fe050c0ee80450cca00dc00a80d101b202ac1ec833903e900de1ee85bb0a8100b601288610a81008e06a802d011d00662be82dd04a9004608480250491003e00c817a80031174000803a801b117400080b300ce2e84006800f004a0e940218237093600e2007c45d0912000600081e1001e11f4154400f8e5e000600780370882000411b8c3f113d0006000802300a50006028801103c600040da800f0882107c20e858b04ae288c074804902c1008e0088481001e008c01b841f083a03f406b81d1019e08c41f781610099014e03a801080a3104c028401180360144246859b06de012c071400f883e10740298059001e010c00883b3165607dc11b8037187e1204000844106aa03f42a0405380a60166060829680a7014c067841f006e035c118809f014a072c29781610435014e03a800f801e006c2464051846a107401b8c4f047900de22e803705ba2c0c20e85950bca08f41b780d7019e029416283ef028a01442a04049834a0a141438049048e01645d5836e809309bc00880f1008607441b7400f883e175c2408ba116da0c0c007826f006f15f416e85a4804f00dc01c401b803628b4000801500a6045200dc025002e01240578049000225bc22e8027145a005c26a85d9004a190447380ab0036005c2d2807711c9006e4b781db00360d6400a84108093000404c823d046e135400b80ab03b6006c00183f7042d006e024801b0a7207da04cc001002e00941d28ba0808f011c133409787be00cc3ba407785a215f40c9406b8af215dc3a7822680630d8c01883d280af0b745b940218bda0264570802100d624bc02b8aef06de000404b405780ca0d2457c402181322b8403b801f15fa005406880d900c20c6c57785e100ae0d6421082070041026636e807780ee17b45704077808e2bbc18d8afd002a000403b409786362bf2044c0250d7d02160b98005176901f62cb840280f702ac135840880f308840ee404f809e0a6a03bc01f06dd01660088088808b0eb4022404d804a13c2022c18503b100be01a82a6803300bc00c8b8e8053041c0144037809600da014c58f0051008e0268ba1000206d416c805900462c6403b8029009a06140bb817d08ba068c1398119050a14b42548855146a270c12d8a4a80470b64011800112de009458c804510a9008e16c845d0cca2c64011896f02a2288a011c0231546117416c8023007611043328b1903361b0403c806d144501e60868694804706d422e8027163201dc014853d01ea01344e18a4b0046034c0cb85f50bf6182c313819f148a0f2c077812304e60a140e7407788ba013403b81b102420ee41ec407782ee06140f18075171a036a03ac00106dd016622e802680ab30242928b9f063e0dd2029c56900020aa2022c05d16c500e6071803a80671e7c41f803300a601141da85ed186e002401c82f9083a0154102804313aa102202ac927113229c4062806d046e01da022c04516a5014e1e483ab02c900ce2f6883f076a2ecc17c82fb007200cc5a98aff0836001c18c83c900aa01d402980b100f22424492881311da164402c81d5099a05bc249892080f32ecc01c834b00b208f40588a6b04f2031403bc96f0386192a03ac3b511c20be420d82fb000e0c641e6866506c20d7c038c1db04890156494805906962bca029c8c900b20d2c4fe40458882116c589803b000e0f5460f403d823207c201dc48b00021212014c97d005225d401d879f115100ee0148975069625e4098896912f500a64be803b10460d1c014897880770d3401d88a880530c740328976804f053c0008b9a800b0a54013800503de009c029803d00520a540128045047a0b6c5b3888111b204841b0820e80a700a41ef403d852a001401381ef004a194c05a80550d3201b406540298bb6))) (q (ReplayFast.packedGroup 5 0x2c12a81810005002e284850d00162e1427183668017165c0db400981fa0042003c01b0afd0006000865280070dbc000c00100061544000800308d2147c1ef853916ce0ae2001c0010b7e16e4001800700d2070a003c0010b7e16e400381b7000600040038009021e009434784fb0a3e0a6c5888690800f000400180070a5e056c0054007800e111400180250552083433c400b821e19e2004c5bf0b72153c03482a88003000c0048473001200040038003004a2e3c00684090082101403283bf07360f8c1f6814b0bba14f407187070d6a1a9c0db8567069a1264216811f024a2224070800a801b00240008007001a0004204400d875210141ab8b9d0a6d002604780090466000405382e7019e035c04f80a5000e000c20281ff0292161c07681d117562c340098191037a0a8455b8423083e056c0318027052e047a004c08f014e002400082888013023c06780a701ae003c04f8001000e000c0128009001a0054437893d082e1bfc032814b154217742b1831f15490056015808f013e00040038003004a04941978883068e21f420b86ff00ca052c43d85dd0ac61c3a006c009011e029c0008405011e029c00082d3000605245ed81d10dc6079c0374009811e029c04f80a50002000c0ad8b0b03a2002416981490809002604780a7014a027c001815b16160744097808b000202240a9866b095615cc1a7866706561d92000c001002a0f82000c0010ac2023c01f800d00120a6c0148015876e0002006c08f007e0004287802900020034004808f0006009414b85a31602004c11a84c5009d0036000854d011e00fc000850f0bae052c2bd807c801300043f0800303dd000600483df00120054001808f05360a5400c80011091002600a8295003200243aa806b02ce023c0018013001a013a00cc01f002a0a540478003004a2d9c14b801907ee01ac00480e303da30a42a0832b0255007e0108017003d008600a8021011e2d9c14a829b0006004c35c82dd002e041c003834503b60a3c07e82088043005414a80090515005600180ab002a005c010802902b607242978107000e000c0ed804b06be1612010c017002a007e2ca8216802b0e6c2c5808f002a0064044801f0d8100561cd858b000e009435986bf0baa007c1fb86bd025604dc2ba833108720054011846d096a16b4267834708a20c8a00ac3f702560cac0038003002a008401a83470cf201744464023867e137420c402180062af4450803500ba19e200fc54908de0dd40a085210a4610cc1364015957a2ac41a38ab88027047401e400b833e18e42884009809621d2003c013000620fc00383e1012e00ba003c01f0026) (q (ReplayFast.packedGroup 2 0x240a6800b018e02340488005176a044c08880ff0259002e000805b010a00260008661001a0932003c00700160022007c01d011a02ac07f85e306a6150c05c83250c261124186400d816a0002005c017001a198400582cf00da0004049817102a5003634c800b05ba0b3c2c581d300021acc04a8bb08017) (ReplayFast.packedGroup 1 0x3000200240a6800d00b6002c17a80c706522edc2348007078a001436186c1180e2ed402a80fb0226003a004c00100b60022006c00100b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21036 : (runProg 6 (evenMask 217) (s21036,get4 s21036 0) p21036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h82 h87 h88 h90 h96 h100 h102 h104 h108 h110 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u110 (R u108 (R u104 Z2491 104) 108) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4377 u26 26) u32 32) u90 90) u96 96)
  have u81 := (R (R (R (R Z4378 u26 26) u32 32) u90 90) u96 96)
  have u33 := (R (R (R (R Z4379 u26 26) u32 32) u90 90) u96 96)
  have u97 := (R (R (R (R Z4380 u26 26) u32 32) u90 90) u96 96)
  have u12 := (R (R (R (R (R Z4968 u26 26) u32 32) u76 76) u90 90) u96 96)
  have u23 := (R (R (R (R (R Z5420 u26 26) u32 32) u87 87) u90 90) u96 96)
  have u36 := (R (R (R (R (R Z5532 u26 26) u32 32) u90 90) u96 96) u100 100)
  have u48 := (R (R (R (R (R Z5538 u26 26) u32 32) u90 90) u96 96) u112 112)
  have u16 := (R u48 (R u15 (R u12 Z765 12) 15) 48)
  have u31 := (R u63 (R u23 (R u15 Z1573 15) 23) 63)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u176 := (R u48 (R (R (R (R (R Z2476 u16 16) u40 40) u44 44) u46 46) u47 47) 48)
  have u206 := (R u176 Z3758 176)
  have u208 := (R u176 Z3759 176)
  have u210 := (R u176 Z3760 176)
  have u212 := (R u176 Z3761 176)
  have u213 := (R u176 Z3762 176)
  have u214 := (R u213 Z3763 213)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3885 u214 214)
  have u136 := (R Z3395 u211 211)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3654 u209 209)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have good : Claims4 f s21036 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6712 u118 118),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1070 u81 81) u87 87),(R (R Z7270 u82 82) u118 118),(R (R Z1070 u81 81) u87 87),(R (R Z1070 u81 81) u87 87)⟩,(R (R u110 (R Z2396 u102 102) 110) u112 112),Z3498⟩,⟨⟨(R u65 Z233 65),Z6836,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1376,Z7594,Z1376,Z1376⟩,Z2688,(R (R Z5232 u26 26) u90 90)⟩,⟨⟨Z492,(R Z6980 u118 118),Z492,Z492⟩,(R (R Z1763 u97 97) u102 102),(R Z2988 u26 26),Z6044⟩,⟨⟨(R u79 Z749 79),Z7118,(R u79 Z749 79),(R u79 Z749 79)⟩,(R Z2109 u33 33),(R u127 Z3163 127),(R Z6344 u118 118)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6735,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,(R Z7408 u88 88),Z1088,Z1088⟩,(R u113 Z2530 113),Z3756⟩,⟨⟨Z281,(R Z6883 u118 118),Z281,Z281⟩,⟨(R (R Z1442 u90 90) u96 96),Z7634,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,(R u113 Z2745 113),(R (R Z5341 u32 32) u96 96)⟩,⟨⟨(R u79 Z557 79),Z7010,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u36 Z1834 36),(R u63 Z3019 63),Z6098⟩,⟨⟨(R u23 Z935 23),(R Z7150 u118 118),(R u23 Z935 23),(R u23 Z935 23)⟩,Z2146,(R u110 Z3219 110),Z6426⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6756 u82 82),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u151 151),(R Z7503 u88 88),(R (R (R u23 Z1155 23) u31 31) u151 151),(R (R (R u23 Z1155 23) u31 31) u151 151)⟩,(R u113 Z2570 113),(R (R Z4754 u26 26) u90 90)⟩,⟨⟨(R Z349 u87 87),(R Z6906 u82 82),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1492,Z7691,Z1492,Z1492⟩,(R u127 Z2846 127),(R (R (R (R Z5540 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 Z656 79),(R (R Z7051 u82 82) u118 118),(R u79 Z656 79),(R u79 Z656 79)⟩,(R (R Z1920 u97 97) u102 102),(R (R Z3092 u44 44) u188 188),(R Z6164 u118 118)⟩,⟨⟨Z976,(R (R Z7200 u82 82) u118 118),Z976,Z976⟩,Z2182,(R u127 Z3258 127),(R Z6526 u118 118)⟩⟩,⟨⟨⟨Z179,(R Z6803 u88 88),Z179,Z179⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z7530 u88 88),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,(R u113 Z2633 113),(R (R (R (R Z5104 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨(R u1 Z415 1),Z6945,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1546,(R Z7768 u118 118),Z1546,Z1546⟩,(R u49 Z2926 49),(R Z5976 u88 88)⟩,⟨⟨(R u110 Z712 110),(R (R Z7093 u88 88) u118 118),(R u110 Z712 110),(R u110 Z712 110)⟩,(R u104 Z2010 104),(R u108 Z3113 108),Z6246⟩,⟨⟨Z1005,(R Z7240 u82 82),Z1005,Z1005⟩,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),Z3318,(R Z6594 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6717 u88 88),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1075 u81 81) u87 87),(R (R Z7292 u82 82) u118 118),(R (R Z1075 u81 81) u87 87),(R (R Z1075 u81 81) u87 87)⟩,(R (R u110 (R Z2400 u102 102) 110) u112 112),Z3551⟩,⟨⟨Z244,Z6842,Z244,Z244⟩,⟨Z1387,Z7599,Z1387,Z1387⟩,(R Z2696 u100 100),(R (R Z5261 u32 32) u96 96)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z6986,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,(R u36 Z1773 36),Z2992,Z6054⟩,⟨⟨(R u79 Z754 79),(R Z7126 u118 118),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2115,Z3175,(R Z6358 u88 88)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6739,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1092,(R Z7432 u118 118),Z1092,Z1092⟩,Z2541,Z3773⟩,⟨⟨Z294,Z6889,Z294,Z294⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z7643,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,(R u38 Z2765 38),(R (R Z5370 u32 32) u96 96)⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u44 44) u140 140),Z7026,(R (R (R (R u12 Z588 12) u16 16) u44 44) u140 140),(R (R (R (R u12 Z588 12) u16 16) u44 44) u140 140)⟩,(R (R (R (R u36 Z1844 36) u40 40) u44 44) u164 164),(R u127 Z3045 127),(R Z6114 u88 88)⟩,⟨⟨Z953,(R Z7172 u118 118),Z953,Z953⟩,(R u110 (R u108 Z2163 108) 110),(R u63 Z3237 63),Z6450⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6763 u82 82),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1188 23),(R (R Z7510 u88 88) u118 118),(R u23 Z1188 23),(R u23 Z1188 23)⟩,(R u49 Z2596 49),Z4781⟩,⟨⟨(R (R (R Z377 u16 16) u40 40) u136 136),(R Z6911 u82 82),(R (R (R Z377 u16 16) u40 40) u136 136),(R (R (R Z377 u16 16) u40 40) u136 136)⟩,⟨Z1496,(R Z7703 u118 118),Z1496,Z1496⟩,Z2860,(R (R Z5601 u32 32) u96 96)⟩,⟨⟨(R u79 Z660 79),(R Z7066 u118 118),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u38 Z1931 38),(R (R Z3097 u44 44) u188 188),(R (R Z6178 u82 82) u88 88)⟩,⟨⟨Z980,(R (R Z7206 u82 82) u88 88),Z980,Z980⟩,(R u108 Z2217 108),(R u127 Z3263 127),Z6538⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z6810,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z7538 u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,Z2647,(R (R Z5140 u32 32) u96 96)⟩,⟨⟨(R u65 Z440 65),(R Z6950 u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1550 u96 96),Z7786,(R Z1550 u96 96),(R Z1550 u96 96)⟩,(R u113 Z2943 113),Z5990⟩,⟨⟨(R u110 Z716 110),Z7098,(R u110 Z716 110),(R u110 Z716 110)⟩,(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R u108 Z3117 108),Z6270⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R Z7249 u82 82),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,(R u110 Z2326 110),Z3372,Z6618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6723,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,Z7331,Z1079,Z1079⟩,(R u49 Z2511 49),Z3642⟩,⟨⟨(R u38 Z260 38),Z6855,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1392,(R Z7610 u118 118),Z1392,Z1392⟩,Z2700,(R (R Z5266 u32 32) u96 96)⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z6995,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,Z1809,Z3005,Z6068⟩,⟨⟨(R (R Z885 u17 17) u26 26),Z7134,(R (R Z885 u17 17) u26 26),(R (R Z885 u17 17) u26 26)⟩,(R Z2130 u97 97),Z3195,(R Z6378 u88 88)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6747,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1096,Z7467,Z1096,Z1096⟩,(R u49 Z2545 49),Z3817⟩,⟨⟨(R Z298 u102 102),Z6893,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1464,Z7651,Z1464,Z1464⟩,Z2775,(R (R Z5514 u26 26) u90 90)⟩,⟨⟨(R u15 Z620 15),(R Z7038 u82 82),(R u15 Z620 15),(R u15 Z620 15)⟩,(R u38 Z1879 38),(R u127 Z3056 127),Z6132⟩,⟨⟨(R Z967 u81 81),(R Z7180 u82 82),(R Z967 u81 81),(R Z967 u81 81)⟩,(R u110 Z2167 110),(R u127 Z3249 127),Z6460⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6779 u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1195,(R Z7514 u88 88),Z1195,Z1195⟩,(R u49 Z2608 49),Z4797⟩,⟨⟨(R u104 Z386 104),Z6924,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1508,Z7740,Z1508,Z1508⟩,(R (R Z2883 u40 40) u184 184),Z5954⟩,⟨⟨(R (R (R Z694 u16 16) u46 46) u142 142),(R Z7080 u118 118),(R (R (R Z694 u16 16) u46 46) u142 142),(R (R (R Z694 u16 16) u46 46) u142 142)⟩,(R (R (R (R u38 Z1950 38) u40 40) u46 46) u166 166),(R u108 Z3105 108),(R Z6196 u82 82)⟩,⟨⟨Z984,(R Z7217 u82 82),Z984,Z984⟩,(R u108 Z2225 108),(R u63 Z3269 63),Z6558⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6819,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1287 u81 81),(R (R Z7555 u88 88) u118 118),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u36 Z2666 36),(R (R Z5197 u32 32) u96 96)⟩,⟨⟨(R u65 Z449 65),(R (R Z6957 u88 88) u118 118),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7806 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2953 113),Z6008⟩,⟨⟨(R u15 Z732 15),Z7106,(R u15 Z732 15),(R u15 Z732 15)⟩,Z2083,(R u63 Z3127 63),Z6290⟩,⟨⟨Z1023,(R Z7256 u82 82),Z1023,Z1023⟩,(R u110 Z2331 110),Z3418,Z6628⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6730,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1083,(R Z7399 u88 88),Z1083,Z1083⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3701⟩,⟨⟨(R u38 Z267 38),(R Z6872 u118 118),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u12 Z1404 12),(R Z7630 u118 118),(R u12 Z1404 12),(R u12 Z1404 12)⟩,(R u113 Z2738 113),(R (R (R (R Z5329 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 Z550 79),Z7003,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1815 u97 97) u100 100),(R Z3015 u90 90),Z6080⟩,⟨⟨(R (R Z889 u17 17) u26 26),Z7142,(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,(R Z2135 u97 97),Z3210,Z6406⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6752 u82 82),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z7499 u88 88) u118 118),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,(R u49 Z2549 49),Z3848⟩,⟨⟨(R u79 Z328 79),(R Z6901 u82 82),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1481,Z7666,Z1481,Z1481⟩,(R u63 (R u23 Z2826 23) 63),(R (R (R (R Z5535 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 Z645 79),(R Z7043 u82 82),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1912,(R u127 Z3063 127),Z6146⟩,⟨⟨Z972,(R Z7191 u82 82),Z972,Z972⟩,(R u110 (R u108 Z2175 108) 110),(R u127 Z3253 127),Z6490⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),(R Z6796 u88 88),(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,⟨Z1235,(R Z7523 u88 88),Z1235,Z1235⟩,(R u113 Z2622 113),(R (R Z4857 u32 32) u96 96)⟩,⟨⟨(R u104 Z397 104),Z6936,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R Z1526 u26 26) u32 32),(R Z7757 u118 118),(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,(R (R Z2907 u88 88) u118 118),(R Z5964 u82 82)⟩,⟨⟨Z705,(R Z7085 u88 88),Z705,Z705⟩,(R u104 Z2004 104),(R u108 Z3109 108),(R Z6222 u82 82)⟩,⟨⟨Z988,(R Z7235 u82 82),Z988,Z988⟩,(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R u127 Z3292 127),Z6570⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6829,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1366 u31 31) u155 155),Z7568,(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩,Z2680,(R (R (R (R Z5224 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨Z459,Z6972,Z459,Z459⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R Z7817 u118 118),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,Z2961,Z6030⟩,⟨⟨(R u79 Z744 79),Z7110,(R u79 Z744 79),(R u79 Z744 79)⟩,(R Z2104 u33 33),(R u127 Z3152 127),Z6310⟩,⟨⟨Z1057,(R (R Z7263 u82 82) u118 118),Z1057,Z1057⟩,(R u110 Z2381 110),Z3491,(R Z6702 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6713,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1071 u81 81) u87 87),(R Z7271 u82 82),(R (R Z1071 u81 81) u87 87),(R (R Z1071 u81 81) u87 87)⟩,(R (R u110 Z2397 110) u112 112),Z3517⟩,⟨⟨(R u65 Z237 65),(R Z6837 u118 118),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1377,(R Z7595 u118 118),Z1377,Z1377⟩,Z2691,(R (R Z5236 u32 32) u96 96)⟩,⟨⟨Z503,Z6981,Z503,Z503⟩,Z1765,(R Z2989 u26 26),(R Z6046 u88 88)⟩,⟨⟨(R u79 Z750 79),Z7119,(R u79 Z750 79),(R u79 Z750 79)⟩,Z2110,(R u127 Z3164 127),Z6346⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6736,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1089,(R (R Z7409 u88 88) u118 118),Z1089,Z1089⟩,(R u113 Z2531 113),Z3765⟩,⟨⟨Z284,(R Z6884 u82 82),Z284,Z284⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z7635,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,(R Z2750 u118 118),(R (R Z5365 u32 32) u96 96)⟩,⟨⟨(R Z562 u76 76),Z7015,(R Z562 u76 76),(R Z562 u76 76)⟩,(R (R (R (R u36 Z1839 36) u40 40) u44 44) u164 164),(R u63 Z3023 63),Z6100⟩,⟨⟨(R Z941 u17 17),Z7151,(R Z941 u17 17),(R Z941 u17 17)⟩,Z2156,(R u110 Z3222 110),Z6438⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6758 u82 82),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1183 23),(R Z7504 u88 88),(R u23 Z1183 23),(R u23 Z1183 23)⟩,(R u113 Z2575 113),Z4768⟩,⟨⟨Z353,(R Z6907 u82 82),Z353,Z353⟩,⟨Z1493,Z7694,Z1493,Z1493⟩,(R u127 Z2849 127),(R (R (R (R Z5541 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 Z657 79),(R Z7052 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,(R (R Z1922 u97 97) u102 102),(R (R Z3094 u44 44) u188 188),Z6166⟩,⟨⟨Z977,(R (R Z7203 u82 82) u88 88),Z977,Z977⟩,Z2189,(R u127 Z3259 127),Z6530⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z6804 u88 88) u118 118),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1273,(R Z7533 u88 88),Z1273,Z1273⟩,(R u113 Z2634 113),(R (R Z5107 u26 26) u90 90)⟩,⟨⟨(R u1 Z426 1),(R Z6947 u88 88),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1547 u90 90) u96 96),Z7770,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,(R u49 Z2929 49),Z5978⟩,⟨⟨(R u110 Z713 110),(R Z7094 u88 88),(R u110 Z713 110),(R u110 Z713 110)⟩,Z2029,(R u108 Z3114 108),Z6250⟩,⟨⟨Z1006,(R Z7245 u82 82),Z1006,Z1006⟩,Z2295,Z3319,(R Z6596 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R Z7308 u88 88),Z1076,Z1076⟩,(R u127 (R u79 Z2443 79) 127),Z3553⟩,⟨⟨Z247,(R Z6846 u118 118),Z247,Z247⟩,⟨Z1388,Z7604,Z1388,Z1388⟩,(R Z2697 u100 100),(R (R Z5262 u32 32) u96 96)⟩,⟨⟨(R Z510 u90 90),(R Z6990 u118 118),(R Z510 u90 90),(R Z510 u90 90)⟩,(R u36 Z1774 36),Z2994,Z6058⟩,⟨⟨(R u79 Z757 79),Z7128,(R u79 Z757 79),(R u79 Z757 79)⟩,Z2121,Z3177,(R Z6362 u88 88)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6740,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1093,(R Z7442 u118 118),Z1093,Z1093⟩,(R u49 Z2542 49),Z3774⟩,⟨⟨(R Z295 u102 102),Z6890,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1447,Z7644,Z1447,Z1447⟩,(R u38 Z2767 38),(R (R Z5371 u32 32) u96 96)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u44 44) u140 140),(R Z7034 u118 118),(R (R (R (R u12 Z590 12) u16 16) u44 44) u140 140),(R (R (R (R u12 Z590 12) u16 16) u44 44) u140 140)⟩,Z1871,(R u127 Z3049 127),Z6118⟩,⟨⟨(R (R Z964 u81 81) u87 87),(R (R Z7174 u82 82) u88 88),(R (R Z964 u81 81) u87 87),(R (R Z964 u81 81) u87 87)⟩,(R u108 Z2164 108),(R u63 Z3241 63),Z6454⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6765 u88 88),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1189 23),(R Z7511 u88 88),(R u23 Z1189 23),(R u23 Z1189 23)⟩,(R u49 Z2597 49),(R (R Z4785 u26 26) u90 90)⟩,⟨⟨(R (R (R Z378 u16 16) u40 40) u136 136),(R Z6914 u82 82),(R (R (R Z378 u16 16) u40 40) u136 136),(R (R (R Z378 u16 16) u40 40) u136 136)⟩,⟨Z1497,(R Z7710 u118 118),Z1497,Z1497⟩,Z2870,(R (R Z5602 u32 32) u96 96)⟩,⟨⟨Z669,Z7067,Z669,Z669⟩,(R u38 Z1934 38),Z3099,(R Z6186 u82 82)⟩,⟨⟨Z981,(R (R Z7207 u82 82) u88 88),Z981,Z981⟩,(R u108 Z2219 108),(R u63 Z3265 63),Z6540⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z6812,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z7540 u88 88),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,Z2652,(R (R Z5147 u32 32) u96 96)⟩,⟨⟨(R u65 Z441 65),(R Z6951 u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1551 u90 90),(R Z7794 u118 118),(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R u113 Z2946 113),Z5992⟩,⟨⟨(R u110 Z717 110),Z7099,(R u110 Z717 110),(R u110 Z717 110)⟩,(R (R u104 (R Z2080 u102 102) 104) u112 112),Z3119,Z6282⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R Z7251 u82 82),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,(R u110 Z2328 110),Z3378,(R Z6622 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6725,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1080,Z7340,Z1080,Z1080⟩,(R u49 Z2514 49),Z3644⟩,⟨⟨Z261,Z6857,Z261,Z261⟩,⟨Z1393,Z7611,Z1393,Z1393⟩,(R u49 Z2706 49),(R (R Z5267 u32 32) u96 96)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z6998,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,(R (R Z1812 u97 97) u100 100),Z3008,Z6070⟩,⟨⟨(R (R Z886 u17 17) u26 26),(R Z7135 u118 118),(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,(R Z2131 u97 97),(R (R Z3201 u46 46) u190 190),(R Z6390 u88 88)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6748 u82 82),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1110,(R Z7486 u118 118),Z1110,Z1110⟩,(R u49 Z2546 49),Z3823⟩,⟨⟨(R Z299 u102 102),Z6898,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R (R Z1471 u31 31) u157 157),Z7657,(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩,Z2806,(R (R (R (R Z5521 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨(R u15 Z621 15),(R (R Z7039 u82 82) u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1891,(R u127 Z3057 127),Z6134⟩,⟨⟨(R (R Z969 u81 81) u87 87),(R Z7185 u82 82),(R (R Z969 u81 81) u87 87),(R (R Z969 u81 81) u87 87)⟩,(R u110 Z2168 110),(R u127 Z3250 127),Z6470⟩⟩,⟨⟨⟨Z139,(R Z6791 u118 118),Z139,Z139⟩,⟨Z1198,(R Z7519 u88 88),Z1198,Z1198⟩,(R u49 Z2609 49),(R (R (R (R Z4815 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨Z390,Z6929,Z390,Z390⟩,⟨Z1510,Z7742,Z1510,Z1510⟩,(R (R Z2884 u40 40) u184 184),Z5958⟩,⟨⟨(R (R (R Z695 u16 16) u46 46) u142 142),Z7081,(R (R (R Z695 u16 16) u46 46) u142 142),(R (R (R Z695 u16 16) u46 46) u142 142)⟩,Z1977,Z3106,(R Z6198 u82 82)⟩,⟨⟨Z985,(R Z7227 u82 82),Z985,Z985⟩,Z2241,(R u63 (R u48 Z3270 48) 63),(R Z6562 u118 118)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6820,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1341,(R Z7556 u88 88),Z1341,Z1341⟩,(R u36 Z2667 36),Z5206⟩,⟨⟨(R u65 Z450 65),Z6968,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1712,Z7807,Z1712,Z1712⟩,(R u113 Z2955 113),Z6018⟩,⟨⟨(R u15 Z735 15),Z7107,(R u15 Z735 15),(R u15 Z735 15)⟩,Z2086,(R u63 Z3128 63),(R Z6294 u88 88)⟩,⟨⟨(R u23 Z1037 23),(R Z7257 u82 82),(R u23 Z1037 23),(R u23 Z1037 23)⟩,Z2341,Z3420,Z6662⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6731 u82 82),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1085,(R Z7400 u88 88),Z1085,Z1085⟩,(R u113 Z2525 113),Z3703⟩,⟨⟨Z268,Z6873,Z268,Z268⟩,⟨(R u12 Z1414 12),Z7631,(R u12 Z1414 12),(R u12 Z1414 12)⟩,(R u113 Z2739 113),(R (R Z5332 u26 26) u90 90)⟩,⟨⟨(R u79 Z551 79),Z7006,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u36 Z1821 36),(R Z3016 u90 90),Z6090⟩,⟨⟨Z917,(R Z7143 u118 118),Z917,Z917⟩,Z2136,(R u110 Z3213 110),Z6410⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6753 u82 82),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1127 u82 82) u118 118),(R Z7500 u88 88),(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,(R u49 Z2550 49),Z3849⟩,⟨⟨(R u79 Z331 79),(R Z6902 u82 82),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1482,Z7686,Z1482,Z1482⟩,(R u127 Z2834 127),(R (R (R (R Z5536 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 Z646 79),(R Z7044 u82 82),(R u79 Z646 79),(R u79 Z646 79)⟩,Z1913,Z3068,Z6158⟩,⟨⟨Z973,(R Z7192 u82 82),Z973,Z973⟩,(R u108 Z2176 108),(R u127 Z3254 127),Z6494⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R Z6797 u88 88),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨Z1248,(R Z7525 u88 88),Z1248,Z1248⟩,(R u113 Z2623 113),(R (R Z5062 u32 32) u96 96)⟩,⟨⟨(R Z400 u88 88),Z6937,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1534,Z7758,Z1534,Z1534⟩,Z2912,Z5966⟩,⟨⟨(R u110 Z706 110),(R Z7086 u88 88),(R u110 Z706 110),(R u110 Z706 110)⟩,(R u104 Z2006 104),Z3110,(R (R Z6226 u82 82) u118 118)⟩,⟨⟨Z989,(R (R Z7236 u82 82) u118 118),Z989,Z989⟩,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R u127 Z3295 127),Z6578⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6830,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1369,Z7588,Z1369,Z1369⟩,Z2682,(R (R Z5227 u26 26) u90 90)⟩,⟨⟨(R u12 Z463 12),Z6973,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R Z7842 u118 118),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,Z2965,Z6032⟩,⟨⟨(R u79 Z745 79),Z7112,(R u79 Z745 79),(R u79 Z745 79)⟩,(R Z2105 u33 33),(R u127 Z3153 127),Z6314⟩,⟨⟨Z1058,(R Z7264 u82 82),Z1058,Z1058⟩,(R u110 Z2384 110),Z3493,Z6706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z6714 u82 82),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z1072 u81 81) u87 87),(R (R Z7290 u82 82) u118 118),(R (R Z1072 u81 81) u87 87),(R (R Z1072 u81 81) u87 87)⟩,(R (R u110 (R Z2398 u102 102) 110) u112 112),Z3545⟩,⟨⟨(R u65 Z238 65),Z6838,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1381,Z7596,Z1381,Z1381⟩,(R Z2694 u100 100),(R (R Z5247 u32 32) u96 96)⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z6982,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,(R u36 Z1770 36),(R Z2990 u26 26),Z6050⟩,⟨⟨(R u79 Z751 79),Z7120,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2112,(R u127 Z3165 127),(R Z6350 u88 88)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6737,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1090,Z7413,Z1090,Z1090⟩,(R u113 Z2534 113),Z3767⟩,⟨⟨Z285,(R Z6887 u88 88),Z285,Z285⟩,⟨(R (R Z1444 u76 76) u90 90),Z7640,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,(R u38 Z2756 38),(R (R Z5366 u32 32) u96 96)⟩,⟨⟨(R u12 Z579 12),Z7024,(R u12 Z579 12),(R u12 Z579 12)⟩,(R (R (R (R u36 Z1840 36) u40 40) u44 44) u164 164),(R u63 Z3024 63),Z6106⟩,⟨⟨Z951,(R Z7170 u118 118),Z951,Z951⟩,(R (R (R Z2158 u44 44) u46 46) u170 170),(R Z3225 u118 118),(R Z6442 u118 118)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6761 u82 82),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1185 23),(R Z7506 u88 88),(R u23 Z1185 23),(R u23 Z1185 23)⟩,(R (R Z2593 u82 82) u118 118),(R (R Z4770 u26 26) u90 90)⟩,⟨⟨Z365,(R Z6908 u82 82),Z365,Z365⟩,⟨Z1494,(R Z7695 u118 118),Z1494,Z1494⟩,(R Z2855 u87 87),(R (R Z5561 u26 26) u90 90)⟩,⟨⟨(R u79 Z658 79),Z7057,(R u79 Z658 79),(R u79 Z658 79)⟩,(R Z1923 u97 97),(R (R Z3095 u44 44) u188 188),(R Z6170 u82 82)⟩,⟨⟨Z978,(R (R Z7204 u82 82) u88 88),Z978,Z978⟩,(R (R (R Z2212 u44 44) u47 47) u171 171),(R u127 Z3260 127),Z6534⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z6805 u88 88),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1274,(R Z7536 u88 88),Z1274,Z1274⟩,(R u113 Z2635 113),(R (R Z5116 u32 32) u96 96)⟩,⟨⟨(R u65 Z434 65),(R Z6948 u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1548 u90 90) u96 96),Z7775,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,(R u49 Z2932 49),Z5982⟩,⟨⟨Z714,Z7096,Z714,Z714⟩,(R u104 Z2066 104),Z3115,Z6254⟩,⟨⟨Z1016,(R (R Z7246 u82 82) u118 118),Z1016,Z1016⟩,(R (R (R Z2318 u46 46) u47 47) u173 173),Z3320,Z6598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6721,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1077,(R Z7317 u88 88),Z1077,Z1077⟩,(R u127 (R u79 Z2446 79) 127),Z3602⟩,⟨⟨(R u38 Z251 38),Z6847,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1389,Z7606,Z1389,Z1389⟩,(R Z2698 u100 100),(R (R Z5263 u32 32) u96 96)⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z6991,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,(R Z1791 u33 33),Z3002,Z6062⟩,⟨⟨(R u79 Z786 79),Z7129,(R u79 Z786 79),(R u79 Z786 79)⟩,Z2125,Z3182,(R Z6366 u88 88)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6745,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1094,(R Z7451 u118 118),Z1094,Z1094⟩,(R u49 Z2543 49),Z3794⟩,⟨⟨(R Z296 u102 102),Z6891,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1452,Z7649,Z1452,Z1452⟩,(R u38 Z2769 38),(R (R Z5372 u32 32) u96 96)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u44 44) u140 140),Z7035,(R (R (R (R u12 Z591 12) u16 16) u44 44) u140 140),(R (R (R (R u12 Z591 12) u16 16) u44 44) u140 140)⟩,(R u38 Z1873 38),(R u127 Z3050 127),Z6122⟩,⟨⟨(R (R Z965 u81 81) u87 87),(R Z7176 u82 82),(R (R Z965 u81 81) u87 87),(R (R Z965 u81 81) u87 87)⟩,(R u108 Z2165 108),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),Z6456⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6767,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1192 23),(R Z7512 u88 88),(R u23 Z1192 23),(R u23 Z1192 23)⟩,(R u49 Z2598 49),Z4786⟩,⟨⟨Z380,(R (R Z6915 u82 82) u118 118),Z380,Z380⟩,⟨Z1499,(R Z7730 u118 118),Z1499,Z1499⟩,Z2872,(R (R Z5606 u32 32) u96 96)⟩,⟨⟨Z671,Z7071,Z671,Z671⟩,(R u38 Z1943 38),(R u108 Z3100 108),(R Z6190 u82 82)⟩,⟨⟨Z982,(R (R Z7212 u82 82) u88 88),Z982,Z982⟩,(R u108 Z2223 108),(R u63 Z3266 63),Z6546⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z6817,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z7544 u88 88) u118 118),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u36 Z2653 36),(R (R Z5194 u26 26) u90 90)⟩,⟨⟨(R u65 Z446 65),(R Z6953 u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1552 u90 90) u96 96),Z7795,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,(R u113 Z2947 113),Z5994⟩,⟨⟨Z718,Z7104,Z718,Z718⟩,(R (R u104 (R Z2081 u100 100) 104) u112 112),Z3124,(R Z6286 u118 118)⟩,⟨⟨(R Z1021 u88 88),(R Z7254 u82 82),(R Z1021 u88 88),(R Z1021 u88 88)⟩,(R u110 Z2329 110),Z3412,(R Z6624 u118 118)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6728,Z35,Z35⟩,⟨Z1081,Z7359,Z1081,Z1081⟩,(R u49 Z2515 49),Z3661⟩,⟨⟨(R u38 Z262 38),(R Z6861 u118 118),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1394,Z7620,Z1394,Z1394⟩,(R u49 Z2707 49),(R (R Z5327 u26 26) u90 90)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z6999 u118 118),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,(R (R Z1813 u97 97) u100 100),Z3012,Z6072⟩,⟨⟨(R Z887 u17 17),Z7136,(R Z887 u17 17),(R Z887 u17 17)⟩,(R Z2133 u97 97),(R (R Z3203 u46 46) u190 190),(R (R Z6394 u88 88) u118 118)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z6749 u82 82),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z7489 u88 88),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,(R u49 Z2547 49),Z3842⟩,⟨⟨(R u23 (R u15 Z308 15) 23),(R Z6899 u118 118),(R u23 (R u15 Z308 15) 23),(R u23 (R u15 Z308 15) 23)⟩,⟨Z1478,(R Z7658 u118 118),Z1478,Z1478⟩,(R u63 Z2811 63),(R (R Z5525 u26 26) u90 90)⟩,⟨⟨(R u15 Z622 15),(R Z7040 u82 82),(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z1897 u33 33),(R u127 Z3061 127),Z6138⟩,⟨⟨Z970,(R (R Z7188 u82 82) u88 88),Z970,Z970⟩,(R u110 (R u108 Z2173 108) 110),(R u127 Z3251 127),Z6482⟩⟩,⟨⟨⟨Z141,(R Z6794 u88 88),Z141,Z141⟩,⟨Z1201,(R (R Z7520 u88 88) u118 118),Z1201,Z1201⟩,(R u49 Z2610 49),(R (R Z4827 u32 32) u96 96)⟩,⟨⟨(R u104 Z392 104),Z6931,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1520,Z7745,Z1520,Z1520⟩,(R u104 Z2891 104),Z5960⟩,⟨⟨(R (R (R Z697 u16 16) u46 46) u142 142),(R Z7083 u88 88),(R (R (R Z697 u16 16) u46 46) u142 142),(R (R (R Z697 u16 16) u46 46) u142 142)⟩,(R (R (R Z2001 u40 40) u47 47) u167 167),(R u108 Z3107 108),(R Z6200 u82 82)⟩,⟨⟨Z986,(R Z7228 u82 82),Z986,Z986⟩,(R u108 Z2271 108),(R u63 (R u48 Z3272 48) 63),Z6566⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6826,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1343,(R (R Z7564 u88 88) u118 118),Z1343,Z1343⟩,Z2669,(R (R Z5222 u26 26) u90 90)⟩,⟨⟨(R u65 Z452 65),(R Z6969 u118 118),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u38 (R u36 Z1723 36) 38),(R Z7815 u118 118),(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,(R u113 Z2956 113),Z6026⟩,⟨⟨(R u79 Z742 79),Z7108,(R u79 Z742 79),(R u79 Z742 79)⟩,Z2089,(R u63 Z3140 63),Z6298⟩,⟨⟨(R u23 Z1038 23),(R Z7259 u82 82),(R u23 Z1038 23),(R u23 Z1038 23)⟩,Z2347,Z3488,(R Z6668 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6733,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1086,(R Z7401 u88 88),Z1086,Z1086⟩,(R u113 Z2526 113),Z3704⟩,⟨⟨Z275,(R Z6881 u118 118),Z275,Z275⟩,⟨Z1429,(R Z7632 u118 118),Z1429,Z1429⟩,(R u113 Z2743 113),(R (R Z5333 u26 26) u90 90)⟩,⟨⟨(R u79 Z555 79),(R Z7007 u118 118),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u36 Z1822 36),(R Z3017 u90 90),(R Z6094 u118 118)⟩,⟨⟨(R u23 Z922 23),Z7144,(R u23 Z922 23),(R u23 Z922 23)⟩,Z2144,(R u110 Z3215 110),Z6412⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6754 u82 82),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R Z7501 u88 88),(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,(R u49 Z2551 49),Z3854⟩,⟨⟨(R u79 Z335 79),(R (R Z6903 u82 82) u88 88),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1490,(R Z7687 u118 118),Z1490,Z1490⟩,(R u127 Z2837 127),(R (R (R (R Z5537 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 Z647 79),(R Z7045 u82 82),(R u79 Z647 79),(R u79 Z647 79)⟩,(R (R Z1918 u97 97) u102 102),Z3071,Z6160⟩,⟨⟨Z974,(R Z7193 u82 82),Z974,Z974⟩,(R u108 Z2177 108),(R u127 Z3256 127),Z6502⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R Z6798 u88 88),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R (R Z1256 u17 17) u26 26),(R Z7528 u88 88),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,(R u113 Z2624 113),(R (R Z5074 u26 26) u90 90)⟩,⟨⟨Z406,Z6938,Z406,Z406⟩,⟨Z1535,(R Z7766 u118 118),Z1535,Z1535⟩,(R u49 Z2920 49),Z5970⟩,⟨⟨(R u110 Z707 110),(R Z7087 u88 88),(R u110 Z707 110),(R u110 Z707 110)⟩,(R u104 Z2007 104),(R u108 Z3111 108),(R Z6238 u88 88)⟩,⟨⟨Z990,(R Z7238 u82 82),Z990,Z990⟩,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z3316 u96 96) u112 112),Z6580⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6831,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1371,Z7589,Z1371,Z1371⟩,Z2684,(R (R Z5228 u26 26) u90 90)⟩,⟨⟨(R u12 Z472 12),Z6974,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R Z7852 u118 118),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,Z2977,Z6040⟩,⟨⟨(R u79 Z747 79),(R Z7116 u118 118),(R u79 Z747 79),(R u79 Z747 79)⟩,(R Z2107 u33 33),(R u127 Z3154 127),Z6326⟩,⟨⟨Z1059,(R Z7266 u82 82),Z1059,Z1059⟩,(R u110 Z2393 110),Z3495,Z6708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1074 u81 81),(R Z7291 u82 82),(R Z1074 u81 81),(R Z1074 u81 81)⟩,(R u110 (R Z2399 u102 102) 110),Z3547⟩,⟨⟨(R u65 Z239 65),Z6840,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1382,Z7597,Z1382,Z1382⟩,Z2695,(R (R Z5260 u32 32) u96 96)⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z6984,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,(R u36 Z1771 36),(R Z2991 u26 26),Z6052⟩,⟨⟨(R u79 Z752 79),Z7125,(R u79 Z752 79),(R u79 Z752 79)⟩,Z2113,(R u127 Z3166 127),(R Z6354 u88 88)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6738,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1091,Z7422,Z1091,Z1091⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3771⟩,⟨⟨Z287,Z6888,Z287,Z287⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z7641 u118 118),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,(R u38 Z2761 38),(R (R Z5368 u32 32) u96 96)⟩,⟨⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),(R Z7025 u118 118),(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140)⟩,(R (R (R (R u36 Z1843 36) u40 40) u44 44) u164 164),(R u63 Z3025 63),Z6110⟩,⟨⟨Z952,Z7171,Z952,Z952⟩,(R (R (R Z2162 u44 44) u46 46) u170 170),(R u63 Z3233 63),Z6446⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6762 u82 82) u118 118),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1186 23),(R Z7509 u88 88),(R u23 Z1186 23),(R u23 Z1186 23)⟩,Z2594,(R (R Z4773 u32 32) u96 96)⟩,⟨⟨(R (R (R Z375 u16 16) u40 40) u136 136),(R Z6909 u82 82),(R (R (R Z375 u16 16) u40 40) u136 136),(R (R (R Z375 u16 16) u40 40) u136 136)⟩,⟨Z1495,Z7699,Z1495,Z1495⟩,Z2859,(R (R Z5587 u32 32) u96 96)⟩,⟨⟨(R u79 Z659 79),Z7058,(R u79 Z659 79),(R u79 Z659 79)⟩,(R u38 Z1930 38),(R (R Z3096 u44 44) u188 188),(R Z6174 u82 82)⟩,⟨⟨Z979,(R (R Z7205 u82 82) u88 88),Z979,Z979⟩,(R (R (R Z2214 u44 44) u47 47) u171 171),(R u127 Z3261 127),Z6536⟩⟩,⟨⟨⟨(R Z190 u100 100),Z6808,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1280,(R (R Z7537 u88 88) u118 118),Z1280,Z1280⟩,(R u113 Z2636 113),(R (R Z5127 u32 32) u96 96)⟩,⟨⟨(R u65 Z437 65),(R Z6949 u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z7785 u118 118),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u113 Z2940 113),Z5984⟩,⟨⟨(R u110 Z715 110),Z7097,(R u110 Z715 110),(R u110 Z715 110)⟩,(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R u108 Z3116 108),Z6258⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R Z7248 u82 82),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,(R (R (R Z2319 u46 46) u47 47) u173 173),Z3325,Z6600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1078,Z7322,Z1078,Z1078⟩,(R u127 (R u79 Z2447 79) 127),Z3613⟩,⟨⟨(R u38 Z256 38),(R Z6854 u118 118),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1390,Z7609,Z1390,Z1390⟩,(R Z2699 u100 100),(R (R Z5265 u32 32) u96 96)⟩,⟨⟨Z512,Z6992,Z512,Z512⟩,Z1808,Z3003,Z6066⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z7131,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,Z2128,Z3188,(R Z6370 u88 88)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6746 u118 118),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,(R Z7459 u118 118),Z1095,Z1095⟩,(R u49 Z2544 49),Z3813⟩,⟨⟨(R Z297 u102 102),Z6892,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1454,(R Z7650 u118 118),Z1454,Z1454⟩,(R u38 Z2773 38),(R (R (R (R Z5510 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨Z618,(R Z7036 u118 118),Z618,Z618⟩,(R u38 Z1874 38),(R u127 Z3051 127),Z6130⟩,⟨⟨(R (R Z966 u81 81) u87 87),(R Z7178 u82 82),(R (R Z966 u81 81) u87 87),(R (R Z966 u81 81) u87 87)⟩,(R u108 Z2166 108),(R u127 Z3248 127),Z6458⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6776,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1194,(R Z7513 u88 88),Z1194,Z1194⟩,(R u49 Z2607 49),(R (R Z4788 u32 32) u96 96)⟩,⟨⟨(R u104 Z383 104),(R Z6916 u82 82),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1500,(R Z7739 u118 118),Z1500,Z1500⟩,(R (R Z2880 u40 40) u184 184),(R (R Z5750 u32 32) u96 96)⟩,⟨⟨Z688,Z7072,Z688,Z688⟩,(R (R (R (R u38 Z1948 38) u40 40) u46 46) u166 166),Z3101,(R Z6194 u82 82)⟩,⟨⟨Z983,(R (R (R Z7213 u82 82) u88 88) u118 118),Z983,Z983⟩,(R u108 Z2224 108),(R u63 (R u48 Z3267 48) 63),Z6548⟩⟩,⟨⟨⟨Z194,Z6818,Z194,Z194⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z7545 u88 88),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u36 Z2664 36),Z5195⟩,⟨⟨(R u65 Z447 65),(R Z6956 u88 88),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7796 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2952 113),Z6006⟩,⟨⟨(R u15 Z731 15),(R Z7105 u118 118),(R u15 Z731 15),(R u15 Z731 15)⟩,(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R u63 Z3125 63),(R Z6288 u118 118)⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R (R Z7255 u82 82) u118 118),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,(R u110 Z2330 110),Z3417,Z6626⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6729 u118 118),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,Z7374,Z1082,Z1082⟩,(R u49 Z2518 49),Z3697⟩,⟨⟨(R u38 Z263 38),Z6862,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u12 Z1402 12),(R Z7621 u118 118),(R u12 Z1402 12),(R u12 Z1402 12)⟩,(R u49 Z2719 49),(R (R Z5328 u26 26) u90 90)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z7000,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,(R (R Z1814 u97 97) u100 100),(R Z3014 u90 90),Z6078⟩,⟨⟨(R (R Z888 u17 17) u26 26),Z7137,(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,(R Z2134 u97 97),(R u110 Z3209 110),(R Z6398 u88 88)⟩⟩,⟨⟨⟨Z88,(R (R Z6750 u82 82) u88 88),Z88,Z88⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z7491 u88 88),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,(R u49 Z2548 49),Z3847⟩,⟨⟨(R u23 (R u15 Z320 15) 23),Z6900,(R u23 (R u15 Z320 15) 23),(R u23 (R u15 Z320 15) 23)⟩,⟨Z1479,(R Z7665 u118 118),Z1479,Z1479⟩,(R u63 (R u23 Z2815 23) 63),(R (R (R (R Z5534 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨(R u15 Z634 15),(R Z7042 u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,Z1911,(R u127 Z3062 127),Z6140⟩,⟨⟨Z971,(R Z7190 u82 82),Z971,Z971⟩,(R u110 (R u108 Z2174 108) 110),(R u127 Z3252 127),(R Z6486 u118 118)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z6795 u88 88),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R Z1208 u32 32),(R Z7522 u88 88),(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R u113 Z2621 113),(R (R Z4856 u32 32) u96 96)⟩,⟨⟨(R u104 Z394 104),(R Z6932 u88 88),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R (R Z1522 u26 26) u32 32),Z7747,(R (R Z1522 u26 26) u32 32),(R (R Z1522 u26 26) u32 32)⟩,(R u104 Z2902 104),(R Z5962 u82 82)⟩,⟨⟨Z702,(R Z7084 u88 88),Z702,Z702⟩,(R (R (R Z2002 u40 40) u47 47) u167 167),Z3108,(R Z6202 u82 82)⟩,⟨⟨Z987,(R Z7229 u82 82),Z987,Z987⟩,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R u127 Z3291 127),Z6568⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6827 u118 118),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1345,(R (R Z7566 u88 88) u118 118),Z1345,Z1345⟩,Z2678,(R (R Z5223 u26 26) u90 90)⟩,⟨⟨Z455,Z6970,Z455,Z455⟩,⟨Z1758,Z7816,Z1758,Z1758⟩,(R u113 Z2958 113),Z6028⟩,⟨⟨(R u79 Z743 79),Z7109,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2090,(R u127 Z3151 127),Z6306⟩,⟨⟨(R Z1048 u17 17),(R Z7262 u82 82),(R Z1048 u17 17),(R Z1048 u17 17)⟩,(R u110 Z2380 110),Z3489,Z6670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6734 u88 88),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1087,(R Z7402 u88 88),Z1087,Z1087⟩,(R u113 Z2527 113),Z3706⟩,⟨⟨Z276,Z6882,Z276,Z276⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z7633,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,(R u113 Z2744 113),(R (R Z5335 u26 26) u90 90)⟩,⟨⟨(R u79 Z556 79),Z7008,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u36 Z1828 36),Z3018,(R Z6096 u118 118)⟩,⟨⟨(R u23 Z934 23),Z7149,(R u23 Z934 23),(R u23 Z934 23)⟩,Z2145,Z3216,Z6414⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6755 u82 82),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u23 Z1130 23),(R Z7502 u88 88),(R u23 Z1130 23),(R u23 Z1130 23)⟩,(R u113 Z2569 113),Z3866⟩,⟨⟨(R u79 Z344 79),(R Z6905 u82 82),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1491,Z7689,Z1491,Z1491⟩,(R u127 Z2840 127),(R (R (R (R Z5539 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 Z648 79),(R Z7050 u82 82),(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R Z1919 u97 97) u102 102),Z3086,(R Z6162 u118 118)⟩,⟨⟨Z975,(R Z7199 u82 82),Z975,Z975⟩,(R u108 Z2178 108),(R u127 Z3257 127),Z6522⟩⟩,⟨⟨⟨Z173,(R Z6800 u88 88),Z173,Z173⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z7529 u88 88) u118 118),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,(R u113 Z2632 113),(R (R Z5077 u32 32) u96 96)⟩,⟨⟨(R u1 Z414 1),(R Z6944 u118 118),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1536,Z7767,Z1536,Z1536⟩,(R u49 Z2921 49),(R Z5974 u88 88)⟩,⟨⟨Z711,(R Z7089 u88 88),Z711,Z711⟩,(R u104 Z2009 104),Z3112,Z6242⟩,⟨⟨Z1004,(R Z7239 u82 82),Z1004,Z1004⟩,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),Z3317,Z6590⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6833,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1375,Z7591,Z1375,Z1375⟩,Z2686,(R (R Z5230 u26 26) u90 90)⟩,⟨⟨(R Z484 u26 26),Z6979,(R Z484 u26 26),(R Z484 u26 26)⟩,(R (R Z1762 u97 97) u100 100),(R Z2987 u26 26),Z6042⟩,⟨⟨(R u79 Z748 79),Z7117,(R u79 Z748 79),(R u79 Z748 79)⟩,(R Z2108 u33 33),(R u127 Z3162 127),(R Z6342 u118 118)⟩,⟨⟨Z1069,(R Z7269 u82 82),Z1069,Z1069⟩,(R (R u110 (R Z2395 u102 102) 110) u112 112),Z3496,(R Z6710 u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21036 ok21036)
