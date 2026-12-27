import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s32089 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473755) (lf 90117) (lf 90117)) (node (lf 1876101) (lf 8265123215508996046876) (lf 1876101) (lf 1876101)) (node (lf 1712209) (lf 1004406080929234964) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 14764703792) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624270987) (lf 13087506460) (lf 13624270987) (lf 13624270987)) (node (lf 1548429) (lf 100060658843700) (lf 1548429) (lf 1548429)) (node (lf 120960574963860) (lf 12617244732) (lf 120960574963860) (lf 120960574963860)) (node (lf 9150697582724241866934) (lf 8707800054874742849596) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013707411) (lf 7896161305839299887120) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 136353267253326) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555767885) (lf 9002839845076273135624) (lf 53332555767885) (lf 53332555767885)) (lf 1007735)) (node (node (lf 85837127537679366701088780) (lf 123151745384472) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 5839118407) (lf 9150566961834990714964) (lf 5839118407) (lf 5839118407)) (node (lf 7852597349) (lf 111060607123476) (lf 7852597349) (lf 7852597349)) (lf 3408159))) (node (node (node (lf 1597587) (lf 3195235) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 117659019165736) (lf 127005875364007) (lf 127005875364007)) (node (lf 7584096337) (lf 1004423674323501094) (lf 7584096337) (lf 7584096337)) (node (lf 7852679219) (lf 7674674294856513683506) (lf 7852679219) (lf 7852679219))) (node (node (lf 702640716170477700) (lf 1008926169741606947) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941189333009) (lf 7516815412) (lf 26941189333009) (lf 26941189333009)) (node (lf 712789) (lf 14093639762) (lf 712789) (lf 712789)) (node (lf 1153058410315284664) (lf 127556905664586) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 83418980840614172431630340) (lf 85767007469592) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416630952) (lf 15033303136) (lf 12416630952) (lf 12416630952)) (node (lf 123709890977949) (lf 8707908112678497615880) (lf 123709890977949) (lf 123709890977949)) (lf 2023647)) (node (node (lf 121506572181645) (lf 1117012562409111576) (lf 121506572181645) (lf 121506572181645)) (node (lf 860241) (lf 9298167939321234718810) (lf 860241) (lf 860241)) (node (lf 15638257831) (lf 8560118003799113007142) (lf 15638257831) (lf 15638257831)) (lf 3359023))) (node (node (node (lf 10134560903) (lf 3506545) (lf 10134560903) (lf 10134560903)) (node (lf 10920940892388331929608) (lf 8265105207707556298792) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 102158438020455122562727954) (lf 105015977410608) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329169461) (lf 103366441533496) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 26939175854089) (lf 6420223621556246741008) (lf 26939175854089) (lf 26939175854089)) (node (lf 133053390700723) (lf 12214730806) (lf 133053390700723) (lf 133053390700723)) (node (lf 794649) (lf 1004423676470984774) (lf 794649) (lf 794649)) (node (lf 16846119099) (lf 134155988795496) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159251) (lf 1116985074618007576) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 1135023662652096588) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 9002839847275296391180) (lf 778331) (lf 778331)) (lf 3187075)) (node (node (lf 86441664369572614215221262) (lf 6862972507520915324956) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 981897982089117834) (lf 1004413776705437704) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1117020816129425576) (lf 8560118005998136262698) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3522871))) (node (node (node (lf 92918464454789) (lf 3416479) (lf 92918464454789) (lf 92918464454789)) (node (lf 10994736881380117200906) (lf 8043618181331607306286) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1744981) (lf 1004411580500721714) (lf 1744981) (lf 1744981)) (node (lf 1117027414004498644) (lf 8707800052675719594040) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 114908697043081) (lf 119856431841296) (lf 114908697043081) (lf 114908697043081)) (node (lf 93091568025198314593337364) (lf 136351925076026) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956933029675210) (lf 7674512142180183867400) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 141304224719085)) (node (node (lf 10537361555) (lf 12482723864) (lf 10537361555) (lf 10537361555)) (node (lf 139100906021021) (lf 7896161339924160348238) (lf 139100906021021) (lf 139100906021021)) (node (lf 876645) (lf 9932505108) (lf 876645) (lf 876645)) (lf 3457297)) (node (node (lf 1318945) (lf 10469900316) (lf 1318945) (lf 1318945)) (node (lf 100949364644900102929465358) (lf 1004411577950584844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 936849882931986480) (lf 16846250155) (lf 16846250155)) (lf 3260747)))) (node (node (node (node (lf 90119) (lf 3244381) (lf 90119) (lf 90119)) (node (lf 30239724199943) (lf 95668786282536) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535523155985) (lf 1004413777510744084) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040911023) (lf 1044943972181000240) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 1597516) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 1135009369000722484) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 1062972120223285308) (lf 1761367) (lf 1761367)) (node (lf 8121131065) (lf 8707854098070271393852) (lf 8121131065) (lf 8121131065))) (node (node (lf 12013756563) (lf 963849492611383312) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 123159530176596) (lf 1515577) (lf 1515577)) (node (lf 53332555702301) (lf 8560136001704948105224) (lf 53332555702301) (lf 53332555702301)) (lf 909407)) (node (node (lf 85837127663781805736230924) (lf 954876376337989656) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023044231) (lf 9298167936022699835476) (lf 127008023044231) (lf 127008023044231)) (node (lf 1908965) (lf 127553281785876) (lf 1908965) (lf 1908965)) (lf 3522847))) (node (node (node (lf 1409392645) (lf 3342691) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583082487942) (lf 136350717116456) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 123709085573265) (lf 122606955397162) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662547) (lf 9002857882564526833714) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301985295) (lf 79168327057424) (lf 5301985295) (lf 5301985295)) (node (lf 1369121227842846736) (lf 981901273039798324) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8120967255) (lf 15570108479) (lf 8120967255) (lf 8120967255)) (node (lf 2056315) (lf 120960238452816) (lf 2056315) (lf 2056315))) (node (node (lf 117108525670533) (lf 1008892084880637976) (lf 117108525670533) (lf 117108525670533)) (node (lf 16644513960) (lf 16912449648) (lf 16644513960) (lf 16644513960)) (node (lf 139103322218709) (lf 828739301008605196) (lf 139103322218709) (lf 139103322218709)) (lf 1827007)) (node (node (lf 8117288054694580748428) (lf 1135030259721961496) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663051) (lf 1004379691844468744) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 127554489745446) (lf 16577781927) (lf 16577781927)) (lf 3244337))) (node (node (node (lf 13355835527) (lf 3277173) (lf 13355835527) (lf 13355835527)) (node (lf 15637749927) (lf 9298140890235679752232) (lf 15637749927) (lf 15637749927)) (node (lf 133605361361107) (lf 1826864) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434676543674628493180980) (lf 8560136028093227171896) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 26940249612297) (lf 95667175669776) (lf 26940249612297) (lf 26940249612297)) (node (lf 33538930286643) (lf 981884780365316150) (lf 33538930286643) (lf 33538930286643)) (node (lf 1794139) (lf 1062970465587028060) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 9003074085033454960744) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429905047) (lf 1135002771930857496) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 1117010363385823308) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 114358605185036) (lf 1827035) (lf 1827035)) (lf 3318163)) (node (node (lf 1564833) (lf 954848888547082268) (lf 1564833) (lf 1564833)) (node (lf 51132727140427) (lf 1004384090159480844) (lf 51132727140427) (lf 51132727140427)) (node (lf 136355080077480) (lf 127554758180906) (lf 136355080077480) (lf 136355080077480)) (lf 3506491))) (node (node (node (lf 92368171745412) (lf 3359103) (lf 92368171745412) (lf 92368171745412)) (node (lf 12550758539) (lf 116559910174766) (lf 12550758539) (lf 12550758539)) (node (lf 64327672045651) (lf 1099000916571226162) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 8707908139066776682552) (lf 8121147447) (lf 8121147447))) (node (node (lf 936828446616682632) (lf 138548129792016) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424767508531) (lf 13825065036) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956382669815962) (lf 8560036922513145774088) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304224653501)) (node (node (lf 12550627475) (lf 13825064984) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 9298113889528636407886) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 6936777493816350752788) (lf 1892581) (lf 1892581)) (lf 3375385)) (node (node (lf 2214797329) (lf 981870486714155036) (lf 2214797329) (lf 2214797329)) (node (lf 114912858300559) (lf 1099000914021089292) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930637) (lf 12616958000) (lf 68727060930637) (lf 68727060930637)) (lf 3408207)))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 819747494782468136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750412305) (lf 1099000914557960212) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695761) (lf 1098992666072973360) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9887797105876965343236) (lf 14228676692) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 96218744414351) (lf 14362001460) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116164759) (lf 14966898758) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775554745) (lf 111063962566726) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220629) (lf 981863891120898064) (lf 1220629) (lf 1220629)) (node (lf 31339772715033) (lf 119861129461846) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718556701) (lf 115457848393736) (lf 68725718556701) (lf 68725718556701)) (lf 2105583)) (node (node (lf 103914386186381) (lf 1008922871206674456) (lf 103914386186381) (lf 103914386186381)) (node (lf 1035945575395639430) (lf 1008923971792142422) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 9002947938064399990804) (lf 1892455) (lf 1892455)) (lf 3424553))) (node (node (node (lf 10000375941) (lf 3260781) (lf 10000375941) (lf 10000375941)) (node (lf 31339370061863) (lf 92366493548584) (lf 31339370061863) (lf 31339370061863)) (node (lf 123159329751184) (lf 1004406082405629994) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846315731) (lf 115460666966066) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892722831) (lf 954842291477086224) (lf 13892722831) (lf 13892722831)) (node (lf 32439284441139) (lf 1008923970718318644) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120885273) (lf 15839256684) (lf 8120885273) (lf 8120885273)) (node (lf 16980599027) (lf 120960372670546) (lf 16980599027) (lf 16980599027))) (node (node (lf 116558232961156) (lf 92362466721816) (lf 116558232961156) (lf 116558232961156)) (node (lf 94902964506261946789871642) (lf 981897974504865868) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1135030266232520916) (lf 945832893065068556) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 8658067553)) (node (node (lf 8117414157133615890572) (lf 92369446043676) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 99740291179273090748661770) (lf 1004396184519131144) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121098345) (lf 846770192460939306) (lf 8121098345) (lf 8121098345)) (lf 3375413))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416524425) (lf 9298275998224501112872) (lf 12416524425) (lf 12416524425)) (node (lf 120410953375891) (lf 122610311200816) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664576213) (lf 111063023042616) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82209907429028706310520840) (lf 1008885487811067920) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 64325524299827) (lf 9298276005921082507318) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510733439179) (lf 5460866824533992112136) (lf 121510733439179) (lf 121510733439179)) (lf 114852675792889672658288700)) (node (node (lf 1677893641) (lf 117653515960344) (lf 1677893641) (lf 1677893641)) (node (lf 33539064504349) (lf 1117012562409111628) (lf 33539064504349) (lf 33539064504349)) (node (lf 106390194929471084095471648) (lf 129751768203276) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3178765)) (node (node (lf 1564827) (lf 100066027552796) (lf 1564827) (lf 1564827)) (node (lf 51132458688525) (lf 105012756086796) (lf 51132458688525) (lf 51132458688525)) (node (lf 7181262891) (lf 828760191729549360) (lf 7181262891) (lf 7181262891)) (lf 3547567))) (node (node (node (lf 2885787659) (lf 13087408144) (lf 2885787659) (lf 2885787659)) (node (lf 129205167022219) (lf 11677859886) (lf 129205167022219) (lf 129205167022219)) (node (lf 6241820693) (lf 1004411580903374904) (lf 6241820693) (lf 6241820693)) (node (lf 16712130791) (lf 114361826410556) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 1008885487811264528) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 15033172044) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 9127198728) (lf 68725987057755) (lf 68725987057755)) (lf 139104664395965)) (node (node (lf 14698373275) (lf 15033171992) (lf 14698373275) (lf 14698373275)) (node (lf 1564847) (lf 981897975981359182) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 7674674278363839266836) (lf 1925351) (lf 1925351)) (lf 3490073)) (node (node (lf 15100813469) (lf 1134992876326453276) (lf 15100813469) (lf 15100813469)) (node (lf 131405532717255) (lf 105013292957716) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788191944845590604) (lf 990895278289027120) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3162451)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 102265856147496) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436448785) (lf 12819152934) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279995991999184976) (lf 1099005860212703280) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10537246859) (lf 1597552) (lf 10537246859) (lf 10537246859)) (node (lf 1071961176664260774) (lf 16643981364) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108007568553951382) (lf 13960208464) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641238713) (lf 134153707094086) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 46731190542357) (lf 9298275985030361579536) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279119913) (lf 123159932829786) (lf 66524279119913) (lf 66524279119913)) (node (lf 105181121531399715726983196) (lf 134149546344456) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 2056431)) (node (node (lf 121506840682645) (lf 1008923970718318616) (lf 121506840682645) (lf 121506840682645)) (node (lf 5436399625) (lf 1135024762163953750) (lf 5436399625) (lf 5436399625)) (node (lf 6912794663) (lf 936839987327270950) (lf 6912794663) (lf 6912794663)) (lf 3244331))) (node (node (node (lf 2617319431) (lf 3375473) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241161) (lf 8265096200508301541416) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033618231379) (lf 1004423674591936554) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 134152364916786) (lf 2007157) (lf 2007157))) (node (node (lf 13892706439) (lf 85771570872336) (lf 13892706439) (lf 13892706439)) (node (lf 133603213631667) (lf 12214435894) (lf 133603213631667) (lf 133603213631667)) (node (lf 991317) (lf 16375513183) (lf 991317) (lf 991317)) (node (lf 16846315739) (lf 127558113624156) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691192343) (lf 963862685005709336) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648939) (lf 963886874261880908) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135028616763703452) (lf 6936804511016068513804) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 17249050849)) (node (node (lf 221207) (lf 8043537106642709839900) (lf 221207) (lf 221207)) (node (lf 120410416439435) (lf 12818907144) (lf 120410416439435) (lf 120410416439435)) (node (lf 108807751488355205487820840) (lf 1098971775351783466) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3359031))) (node (node (node (lf 2751602697) (lf 3187075) (lf 2751602697) (lf 2751602697)) (node (lf 1044936279962468488) (lf 6863008546213539004462) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8043744303020015894674) (lf 1004406082942500914) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664461525) (lf 127555697705016) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 79724190736521) (lf 9664299024) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864341) (lf 117660227125306) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733373595) (lf 666607514862911496) (lf 121510733373595) (lf 121510733373595)) (lf 139105067245757)) (node (node (lf 1269787) (lf 12214255640) (lf 1269787) (lf 1269787)) (node (lf 1423205656064114740) (lf 1135030259721961548) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1013431976714698912) (lf 6936723450620822208532) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3326221)) (node (node (lf 1826967) (lf 116558702215196) (lf 1826967) (lf 1826967)) (node (lf 59928820162573) (lf 1004406080392364044) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 990889780730806320) (lf 15906726059) (lf 15906726059)) (lf 3293511))) (node (node (node (lf 10403029131) (lf 286744) (lf 10403029131) (lf 10403029131)) (node (lf 1941675) (lf 1008901981559586862) (lf 1941675) (lf 1941675)) (node (lf 121510330785941) (lf 1004423675531460664) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880247) (lf 134153036005436) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 7896134284241535614992) (lf 5570207763) (lf 5570207763)) (node (lf 100617327796375) (lf 116562057658446) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294557) (lf 97865662087176) (lf 51133398294557) (lf 51133398294557)) (lf 9445872513900345000124)) (node (node (lf 51129237020685) (lf 113254932774936) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630403) (lf 8265105231896812109908) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 9002839851673342902292) (lf 1925315) (lf 1925315)) (lf 3473693)) (node (node (lf 352291) (lf 954848890426392604) (lf 352291) (lf 352291)) (node (lf 8191291231262545068174) (lf 860288693830090772) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138554371817700) (lf 13288128560) (lf 138554371817700) (lf 138554371817700)) (lf 3342675))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 155653) (lf 155653)) (node (lf 15302197380) (lf 9298140883638609985564) (lf 15302197380) (lf 15302197380)) (node (lf 5436465229) (lf 12819005460) (lf 5436465229) (lf 5436465229)) (node (lf 16040943823) (lf 15570108464) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 13087653934) (lf 11476885643) (lf 11476885643)) (node (lf 1941693) (lf 100063074762804) (lf 1941693) (lf 1941693)) (node (lf 134154714497172) (lf 14966816828) (lf 134154714497172) (lf 134154714497172)) (node (lf 2039929) (lf 9002947960054632546364) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 8265096187314162008080) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 138552290541646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057749) (lf 103363220307976) (lf 68725987057749) (lf 68725987057749)) (lf 1007727)) (node (node (lf 85837127663781805736280084) (lf 7516815384) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821735768159698950) (lf 9298140914424935563348) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852630117) (lf 114359142055956) (lf 7852630117) (lf 7852630117)) (lf 3440927))) (node (node (node (lf 873778601320824964) (lf 3228003) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 127005338427527) (lf 119858042454056) (lf 127005338427527) (lf 127005338427527)) (node (lf 6510223377) (lf 1044957720237375526) (lf 6510223377) (lf 6510223377)) (node (lf 7718199347) (lf 9002839868166017318962) (lf 7718199347) (lf 7718199347))) (node (node (lf 1171471) (lf 136347495825443) (lf 1171471) (lf 1171471)) (node (lf 62125695688745) (lf 138546787221556) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120885333) (lf 14966997074) (lf 8120885333) (lf 8120885333)) (node (lf 1121531563521933496) (lf 129755928952906) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 83418980840616371454885892) (lf 954848888546885656) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 136351858475176) (lf 136354475212896) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103053766869) (lf 666609713886167052) (lf 139103053766869) (lf 139103053766869)) (lf 2023615)) (node (node (lf 121508719730837) (lf 1135026961187029016) (lf 121508719730837) (lf 121508719730837)) (node (lf 663561) (lf 1117015860944175200) (lf 663561) (lf 663561)) (node (lf 16040911047) (lf 103365233573926) (lf 16040911047) (lf 16040911047)) (lf 3457327))) (node (node (node (lf 11208302727) (lf 3539313) (lf 11208302727) (lf 11208302727)) (node (lf 89464347826477860678582280) (lf 963862686750916648) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 120410953392339) (lf 122608163455024) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389332) (lf 7305757431078695960632) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 26939175837705) (lf 92368640737296) (lf 26939175837705) (lf 26939175837705)) (node (lf 133053122240658) (lf 136351656640566) (lf 133053122240658) (lf 133053122240658)) (node (lf 8120967193) (lf 1099000917913403462) (lf 8120967193) (lf 8120967193)) (node (lf 9298289549712696230074) (lf 134156257230956) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642899) (lf 1134999473395925016) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109979) (lf 981902372551442508) (lf 138001260109979) (lf 138001260109979)) (node (lf 778327) (lf 103363488743436) (lf 778327) (lf 778327)) (lf 3219847)) (node (node (lf 1319067) (lf 95667980976156) (lf 1319067) (lf 1319067)) (node (lf 1053955576127045770) (lf 1004417075240370184) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 128108541542568) (lf 103365502009386) (lf 128108541542568) (lf 128108541542568)) (lf 3359035))) (node (node (node (lf 756683911430455428) (lf 3473789) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12550791339) (lf 8264979110216524578862) (lf 12550791339) (lf 12550791339)) (node (lf 6241820755) (lf 936853737799548978) (lf 6241820755) (lf 6241820755)) (node (lf 1135041812513980628) (lf 9002947957855609290808) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 114909770817677) (lf 123154966773776) (lf 114909770817677) (lf 114909770817677)) (node (lf 11363716799950966136852) (lf 138550948364346) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8191345281055680184474) (lf 8117233999950018412552) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 141304224719069)) (node (node (lf 10537361547) (lf 102259682131992) (lf 10537361547) (lf 10537361547)) (node (lf 16980091037) (lf 8043735292514105196622) (lf 16980091037) (lf 16980091037)) (node (lf 942181) (lf 990873288056373268) (lf 942181) (lf 942181)) (lf 3490065)) (node (node (lf 2214830105) (lf 136349911810076) (lf 2214830105) (lf 2214830105)) (node (lf 100949364644900102929432590) (lf 909804095509356556) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 990893079265738800) (lf 15772246187) (lf 15772246187)) (lf 3293515)))) (node (node (node (node (lf 155659) (lf 3277149) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 7895990182247599030312) (lf 56628540203047) (lf 56628540203047)) (node (lf 6510223439) (lf 1004423673115541524) (lf 6510223439) (lf 6510223439)) (node (lf 16040714415) (lf 1098989367538040880) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 13826023502) (lf 1155085) (lf 1155085)) (node (lf 26941189349415) (lf 622644) (lf 26941189349415) (lf 26941189349415)) (node (lf 5839151175) (lf 1099000917242314812) (lf 5839151175) (lf 5839151175)) (node (lf 8121032761) (lf 9003002003250161090620) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161240211) (lf 9150548910053085855760) (lf 14161240211) (lf 14161240211)) (node (lf 31339772813353) (lf 14227996756) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057693) (lf 108860778528776) (lf 68725987057693) (lf 68725987057693)) (lf 115457138689183988937637950)) (node (node (lf 86322065875085) (lf 981897974504865816) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035945575865442498) (lf 1117009263874408532) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443613413) (lf 129752305074196) (lf 16443613413) (lf 16443613413)) (lf 3162407))) (node (node (node (lf 9463472261) (lf 3211625) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981128999046) (lf 138549740404776) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15034097870) (lf 1004400584847409194) (lf 15034097870) (lf 15034097870)) (node (lf 16443662515) (lf 108863597101106) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956875) (lf 9663873040) (lf 9731956875) (lf 9731956875)) (node (lf 1369155862660497448) (lf 1008922871206674484) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 6510272537) (lf 15570821224) (lf 6510272537) (lf 6510272537)) (node (lf 8389615707) (lf 127557308317776) (lf 8389615707) (lf 8389615707))) (node (node (lf 85771907383428) (lf 85769423388696) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 138555109113976) (lf 1531963) (lf 1531963)) (node (lf 123709890928797) (lf 846753699786522636) (lf 123709890928797) (lf 123709890928797)) (lf 9445859000902036996286)) (node (node (lf 8117414157133615939732) (lf 136347495825432) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 50033081294923) (lf 666607518017028104) (lf 50033081294923) (lf 50033081294923)) (node (lf 15503777959) (lf 8560226090190170095654) (lf 15503777959) (lf 15503777959)) (lf 3260721))) (node (node (node (lf 11208417415) (lf 3309941) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335497) (lf 9150593959243499175976) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410819158163) (lf 122609103093808) (lf 120410819158163) (lf 120410819158163)) (node (lf 112434676557187076642734132) (lf 8707709980683172020280) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 44533509398537) (lf 9664102416) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339638579221) (lf 1008906378532192310) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398278219) (lf 1062972122370768988) (lf 51133398278219) (lf 51133398278219)) (lf 68727329235005)) (node (node (lf 963870385950048390) (lf 426008) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150619963546) (lf 1135024762163740748) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 115458116829196) (lf 1827031) (lf 1827031)) (lf 3482023)) (node (node (lf 1826977) (lf 1008892084880834588) (lf 1826977) (lf 1826977)) (node (lf 59928820162635) (lf 1004393985764278284) (lf 59928820162635) (lf 59928820162635)) (node (lf 1925227) (lf 129753781469226) (lf 1925227) (lf 1925227)) (lf 3522875))) (node (node (node (lf 92368641532038) (lf 3383707) (lf 92368641532038) (lf 92368641532038)) (node (lf 15772115115) (lf 117659421818926) (lf 15772115115) (lf 15772115115)) (node (lf 51132995624981) (lf 1004406083345154104) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986896951) (lf 9003074058645175894072) (lf 7986896951) (lf 7986896951))) (node (node (lf 936836693155233932) (lf 954842291477512208) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 93694038668630720082395158) (lf 14227767372) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810525) (lf 93467615510536) (lf 1810525) (lf 1810525)) (lf 141304224522429)) (node (node (lf 14698111123) (lf 14227767320) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 963883577471844430) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 97866467393556) (lf 1925349) (lf 1925349)) (lf 3408153)) (node (node (lf 6509830169) (lf 1008892084881031196) (lf 6509830169) (lf 6509830169)) (node (lf 131405666967751) (lf 1004393986301149204) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788193594314408036) (lf 891816085010481200) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3457359)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 11274715176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843434513) (lf 1004400584578973734) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695729) (lf 1098993765584617520) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9887797112474035109892) (lf 14362894422) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 131403384971431) (lf 14630469684) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116066455) (lf 13557555274) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775456441) (lf 114362497499206) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15944596496403) (lf 1008885488885170192) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524279136297) (lf 123159664394326) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718491165) (lf 120955406614536) (lf 68725718491165) (lf 68725718491165)) (lf 2105567)) (node (node (lf 121506572230797) (lf 116555749425176) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486466157489704943750) (lf 9150593984532266614870) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274567) (lf 8560280123490093989908) (lf 7047274567) (lf 7047274567)) (lf 3506473))) (node (node (node (lf 1155205) (lf 3309933) (lf 1155205) (lf 1155205)) (node (lf 26940786663433) (lf 1116985074618302504) (lf 26940786663433) (lf 26940786663433)) (node (lf 123159329751184) (lf 12819185706) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846315699) (lf 120958225186866) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222795) (lf 1008885487810838544) (lf 11745222795) (lf 11745222795)) (node (lf 92487031301390908245950482) (lf 123152819290164) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 794709) (lf 15838576735) (lf 794709) (lf 794709)) (node (lf 16980599019) (lf 127557442535506) (lf 16980599019) (lf 16980599019))) (node (node (lf 954848892909928580) (lf 11274616856) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550665770) (lf 1008919572671742028) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008927827197329564) (lf 990868890009862156) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 8658034801)) (node (node (lf 270363) (lf 756690504405811228) (lf 270363) (lf 270363)) (node (lf 99740291233316286277107722) (lf 1004400582565707784) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528037642281) (lf 11408900138) (lf 66528037642281) (lf 66528037642281)) (lf 3391797))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 15637881001) (lf 11677368366) (lf 15637881001) (lf 15637881001)) (node (lf 133605092909203) (lf 129757338239024) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028069) (lf 114361557975096) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 82209907429036952849072140) (lf 79172353818640) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64324987412501) (lf 12482871354) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003542139091) (lf 6789032397843495747592) (lf 138003542139091) (lf 138003542139091)) (lf 114852675792889672121417788)) (node (node (lf 3825410069) (lf 123151745187864) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860085) (lf 1135026961187029068) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345474257) (lf 134149814779916) (lf 141302345474257) (lf 141302345474257)) (lf 3195149)) (node (node (lf 1826971) (lf 819740899189112860) (lf 1826971) (lf 1826971)) (node (lf 59928551710733) (lf 122604942131212) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 846774590507466800) (lf 16040960235) (lf 16040960235)) (lf 3162439))) (node (node (node (lf 5033271307) (lf 954870333050617872) (lf 5033271307) (lf 5033271307)) (node (lf 1053944579064422538) (lf 136351119769646) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 7852433429) (lf 936853738202202168) (lf 7852433429) (lf 7852433429)) (node (lf 16712130775) (lf 120958896275516) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675923) (lf 79172354015248) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 917580) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 891787497708060680) (lf 53332555816989) (lf 53332555816989)) (lf 139104127525053)) (node (node (lf 8043618171440365453450) (lf 917528) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 1117005965339525198) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 8117396136133673811988) (lf 1990887) (lf 1990887)) (lf 3375389)) (node (node (lf 15100813457) (lf 7896161312436369653788) (lf 15100813457) (lf 15100813457)) (node (lf 113813078204559) (lf 122605479002132) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314358860) (lf 1044938474622779440) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3195219)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 100616656707719) (lf 837761894768394280) (lf 100616656707719) (lf 100616656707719)) (node (lf 62128917192781) (lf 11140849702) (lf 62128917192781) (lf 62128917192781)) (node (lf 111225898279995991998988336) (lf 1099008059235991600) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9731940485) (lf 16644595832) (lf 9731940485) (lf 9731940485)) (node (lf 1071961176664260750) (lf 16912449588) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108007568553853078) (lf 13959422032) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956185273) (lf 114362765934666) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46732801155093) (lf 756690501989793816) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279119897) (lf 14630649946) (lf 66524279119897) (lf 66524279119897)) (node (lf 105181121531399715726917660) (lf 8707754990291166740488) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 2056415)) (node (node (lf 103914654638221) (lf 117655261069336) (lf 103914654638221) (lf 103914654638221)) (node (lf 860231) (lf 9298276023513268551766) (lf 860231) (lf 860231)) (node (lf 16040927463) (lf 97867675353126) (lf 16040927463) (lf 16040927463)) (lf 3260715))) (node (node (node (lf 4764803079) (lf 3408241) (lf 4764803079) (lf 4764803079)) (node (lf 31339370061833) (lf 954855487496159272) (lf 31339370061833) (lf 31339370061833)) (node (lf 63228026200147) (lf 1062972119015325738) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727597867093) (lf 8117477217419641045042) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892968591) (lf 7600761199080276983824) (lf 13892968591) (lf 13892968591)) (node (lf 133602945163411) (lf 113261912113206) (lf 133602945163411) (lf 133602945163411)) (node (lf 696345) (lf 16376389748) (lf 696345) (lf 696345)) (node (lf 16846315707) (lf 129757136912476) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838675991) (lf 981877083783626776) (lf 5838675991) (lf 5838675991)) (node (lf 103916399648923) (lf 981901273039798348) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135030266232471708) (lf 101164465455116) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 17249018081)) (node (node (lf 778267) (lf 8264898035527627112476) (lf 778267) (lf 778267)) (node (lf 129206509461643) (lf 9127583752) (lf 129206509461643) (lf 129206509461643)) (node (lf 136904835915945) (lf 97867943788586) (lf 136904835915945) (lf 136904835915945)) (lf 3408183))) (node (node (node (lf 2751668233) (lf 3219847) (lf 2751668233) (lf 2751668233)) (node (lf 1400875) (lf 100067235512366) (lf 1400875) (lf 1400875)) (node (lf 8929188018558074372242) (lf 12819251250) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618513108) (lf 129754720993336) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 114908697059469) (lf 113259361976336) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325524299797) (lf 119859250413626) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003542139035) (lf 6789068426640514777096) (lf 138003542139035) (lf 138003542139035)) (lf 139105067180253)) (node (node (lf 3959660571) (lf 100060658843672) (lf 3959660571) (lf 3959660571)) (node (lf 11658900734477227950108) (lf 136347495825484) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1153045214564941984) (lf 801722100888240148) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3375377)) (node (node (lf 1564815) (lf 117658213859356) (lf 1564815) (lf 1564815)) (node (lf 59929625468941) (lf 12818939916) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943819) (lf 1098976173398310960) (lf 16040943819) (lf 16040943819)) (lf 3342663))) (node (node (node (lf 11476770955) (lf 548888) (lf 11476770955) (lf 11476770955)) (node (lf 12684976269) (lf 1135002771931398190) (lf 12684976269) (lf 12684976269)) (node (lf 134704470319253) (lf 1062972119954849848) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781975) (lf 8560181066288524214332) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570453523) (lf 8265069165716397735952) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418983) (lf 117661569302606) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605901) (lf 6936804508817045258248) (lf 68725718605901) (lf 68725718605901)) (lf 9445872513899808129212)) (node (node (lf 51131384569877) (lf 116553870311448) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663171) (lf 963886876006727764) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 103364025614356) (lf 1990851) (lf 1990851)) (lf 3490077)) (node (node (lf 417827) (lf 9298113862040845713436) (lf 417827) (lf 417827)) (node (lf 8781650092566125297806) (lf 828743701672427540) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 13556596784) (lf 1957999) (lf 1957999)) (lf 3277145))))) (node (node (node (node (node (lf 286725) (lf 3178845) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 9298167905236374257692) (lf 1368103) (lf 1368103)) (node (lf 53331750412365) (lf 9932890132) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943791) (lf 15838576688) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 1597492) (lf 13624369291) (lf 13624369291)) (node (lf 1941645) (lf 1135007169977434164) (lf 1941645) (lf 1941645)) (node (lf 1098999269653364884) (lf 990895278490615868) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121131113) (lf 8117513251714218213436) (lf 8121131113) (lf 8121131113))) (node (node (lf 12013723795) (lf 954842293356625936) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 117661971955796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555767837) (lf 7305757404690416893960) (lf 53332555767837) (lf 53332555767837)) (lf 1007711)) (node (node (lf 85837127663781805736280076) (lf 136347495530520) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023109831) (lf 1008922872280514644) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906709733) (lf 115458653700116) (lf 15906709733) (lf 15906709733)) (lf 3473695))) (node (node (node (lf 872488965) (lf 3260771) (lf 872488965) (lf 872488965)) (node (lf 819750800968704134) (lf 123156577386536) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7583965201) (lf 1062972118746890278) (lf 7583965201) (lf 7583965201)) (node (lf 16577896691) (lf 103366038880306) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154255887) (lf 702640708586242064) (lf 3154255887) (lf 3154255887)) (node (lf 62125695688721) (lf 1008919572671742004) (lf 62125695688721) (lf 62125695688721)) (node (lf 5839167513) (lf 14764728412) (lf 5839167513) (lf 5839167513)) (node (lf 1153058410315186360) (lf 134153975529546) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 83418980840616371656237060) (lf 963856087935844376) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16644513974) (lf 138553498501216) (lf 16644513974) (lf 16644513974)) (node (lf 121510733455517) (lf 6789068428839538032652) (lf 121510733455517) (lf 121510733455517)) (lf 1958111)) (node (node (lf 121508719730829) (lf 123152819290136) (lf 121508719730829) (lf 121508719730829)) (node (lf 7047094281) (lf 1135030259722092640) (lf 7047094281) (lf 7047094281)) (node (lf 16040911015) (lf 8117414160427787976742) (lf 16040911015) (lf 16040911015)) (lf 3178801))) (node (node (node (lf 13355786375) (lf 3178869) (lf 13355786375) (lf 13355786375)) (node (lf 12416524455) (lf 9298122875837170237480) (lf 12416524455) (lf 12416524455)) (node (lf 133605092925651) (lf 1564720) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434676557187077582258228) (lf 7674692312553558081592) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 44531361882121) (lf 7822176171160722800656) (lf 44531361882121) (lf 44531361882121)) (node (lf 133053390676114) (lf 138550679928886) (lf 133053390676114) (lf 133053390676114)) (node (lf 991257) (lf 1004418179181199434) (lf 991257) (lf 991257)) (node (lf 2072701) (lf 8707854109065387671632) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 95661001654296) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 1008923970718318668) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 108861046964236) (lf 778319) (lf 778319)) (lf 3285391)) (node (node (lf 1319063) (lf 10469408796) (lf 1319063) (lf 1319063)) (node (lf 1053962173196812426) (lf 1004423672310235144) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1117020816129425576) (lf 108863060230186) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3391803))) (node (node (node (lf 79174032212100) (lf 3506557) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452171) (lf 837765195719196718) (lf 11745452171) (lf 11745452171)) (node (lf 7852433491) (lf 1004423675128807474) (lf 7852433491) (lf 7852433491)) (node (lf 1135043461982748884) (lf 8707854095871248138296) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 114909770817673) (lf 9664593936) (lf 114909770817673) (lf 114909770817673)) (node (lf 1499191) (lf 963872580610654266) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 6936723444023752441864) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224719037)) (node (node (lf 12550643867) (lf 102262098051096) (lf 12550643867) (lf 12550643867)) (node (lf 138551150198940) (lf 8265096221399022469198) (lf 138551150198940) (lf 138551150198940)) (node (lf 942183) (lf 1098959680723877908) (lf 942183) (lf 942183)) (lf 3522833)) (node (node (lf 2214830097) (lf 138548935098396) (lf 2214830097) (lf 2214830097)) (node (lf 114912858300615) (lf 1004423672578670604) (lf 114912858300615) (lf 114912858300615)) (node (lf 9224444023324234301610) (lf 1044936275599491120) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342667)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293533) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 8264925063722461151272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7583965263) (lf 1044940126843371540) (lf 7583965263) (lf 7583965263)) (node (lf 1076488969238724782) (lf 1044949469739221040) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 42333143965709) (lf 14227767331) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943850287122169870) (lf 13825065012) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804116164807) (lf 13289119814) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950943288) (lf 8707908141265799938108) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161436819) (lf 9298122862643030704144) (lf 14161436819) (lf 14161436819)) (node (lf 31339772813337) (lf 136353669906516) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718556749) (lf 111059801817096) (lf 68725718556749) (lf 68725718556749)) (lf 2105595)) (node (node (lf 103914386186389) (lf 113257214492696) (lf 103914386186389) (lf 103914386186389)) (node (lf 963883583311200390) (lf 8265123247394833252438) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1941733) (lf 134150351650836) (lf 1941733) (lf 1941733)) (lf 3211559))) (node (node (node (lf 10000343173) (lf 3178861) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652230) (lf 954855485617045544) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 123159329751184) (lf 1004403883382341674) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577880275) (lf 111062620389426) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956871) (lf 79169937670160) (lf 9731956871) (lf 9731956871)) (node (lf 11216124826914795094032) (lf 116555749425204) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 991319) (lf 15570108511) (lf 991319) (lf 991319)) (node (lf 8389615675) (lf 129756331606096) (lf 8389615675) (lf 8389615675))) (node (node (lf 954848892909928580) (lf 1134992876326060056) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33539064487979) (lf 954876376337989708) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218653) (lf 9395634188) (lf 139103322218653) (lf 139103322218653)) (lf 8658067577)) (node (node (lf 8117414157133615939724) (lf 138546787516440) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 99740291233317385855918146) (lf 1004384089891045384) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 9076870068535266164902) (lf 9002947947960004640806) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162419))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160359) (lf 9298167911833444024360) (lf 128105521160359) (lf 128105521160359)) (node (lf 133604958691475) (lf 114362027737136) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104933028083) (lf 9002857885863061717048) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82208726765350394861289480) (lf 79169937899536) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 64325255864371) (lf 1116992771199696950) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357961242) (lf 1099000919389798492) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 68726792364093)) (node (node (lf 1677910037) (lf 5100699672) (lf 1677910037) (lf 1677910037)) (node (lf 9224227823600260169882) (lf 1008926169741606988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 120955675049996) (lf 1827023) (lf 1827023)) (lf 3383707)) (node (node (lf 1269911) (lf 85769423585308) (lf 1269911) (lf 1269911)) (node (lf 44535388921869) (lf 860280996711710732) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742795) (lf 8117477213021594533930) (lf 7315742795) (lf 7315742795)) (lf 3178813))) (node (node (node (lf 92368641532036) (lf 3408255) (lf 92368641532036) (lf 92368641532036)) (node (lf 15771984011) (lf 119858445107246) (lf 15771984011) (lf 15771984011)) (node (lf 64327135158293) (lf 12819300408) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 108864268189756) (lf 7986667575) (lf 7986667575))) (node (node (lf 936836693155233928) (lf 963849490866470928) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 93696104730989123407855638) (lf 14362001484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817045) (lf 828737101985349640) (lf 53332555817045) (lf 53332555817045)) (lf 139104664527069)) (node (node (lf 12550627467) (lf 14362001432) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 9150548944137946316878) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 6936804515414115024916) (lf 1990885) (lf 1990885)) (lf 3424537)) (node (node (lf 6509830161) (lf 85769423781916) (lf 6509830161) (lf 6509830161)) (node (lf 114912858267791) (lf 860280997248581652) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429734148749317144652) (lf 909830483788398640) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3490127)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 1134999473396023336) (lf 100617059377319) (lf 100617059377319)) (node (lf 6510223437) (lf 1004403883113906214) (lf 6510223437) (lf 6510223437)) (node (lf 62129722499121) (lf 1062970465587003440) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 86321394720907) (lf 14631329882) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384938639) (lf 15033172020) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553951430) (lf 13556768842) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956283625) (lf 127556637229126) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 29138736029715) (lf 9150593946049359642640) (lf 29138736029715) (lf 29138736029715)) (node (lf 66524279136281) (lf 14362214486) (lf 66524279136281) (lf 66524279136281)) (node (lf 105181121531399715726983244) (lf 127552476479496) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 2105535)) (node (node (lf 88521223348365) (lf 1117009263874179096) (lf 88521223348365) (lf 88521223348365)) (node (lf 663623) (lf 9298167937122211463254) (lf 663623) (lf 663623)) (node (lf 7047274535) (lf 828753594659766310) (lf 7047274535) (lf 7047274535)) (lf 3162411))) (node (node (node (lf 1220741) (lf 3342701) (lf 1220741) (lf 1220741)) (node (lf 57727649128487) (lf 1134999473396219944) (lf 57727649128487) (lf 57727649128487)) (node (lf 15034097808) (lf 11409285162) (lf 15034097808) (lf 15034097808)) (node (lf 16309182643) (lf 127555295051826) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706443) (lf 79172353589264) (lf 13892706443) (lf 13892706443)) (node (lf 92487031319405306755432466) (lf 1135030259721961524) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8120967253) (lf 15839518828) (lf 8120967253) (lf 8120967253)) (node (lf 16980599003) (lf 129756465823826) (lf 16980599003) (lf 16980599003))) (node (node (lf 116558702747780) (lf 92364077334552) (lf 116558702747780) (lf 116558702747780)) (node (lf 94905178124558541550665754) (lf 1117005965339246668) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811344028) (lf 97865930522636) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8657969249)) (node (node (lf 270351) (lf 7822176177757792567324) (lf 270351) (lf 270351)) (node (lf 99740291233317385788735498) (lf 1004403881100640264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584161833) (lf 936842186350526506) (lf 7584161833) (lf 7584161833)) (lf 3424565))) (node (node (node (lf 22541666230281) (lf 3473785) (lf 22541666230281) (lf 22541666230281)) (node (lf 15637749897) (lf 95665028235310) (lf 15637749897) (lf 15637749897)) (node (lf 133605361344659) (lf 828760194346844210) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028053) (lf 115461069619256) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 82209907429036952849072136) (lf 100065222246416) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 33538930286613) (lf 113262180548666) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733439131) (lf 76974940848136) (lf 121510733439131) (lf 121510733439131)) (lf 139105067245805)) (node (node (lf 3825410057) (lf 7516618776) (lf 3825410057) (lf 3825410057)) (node (lf 68723570860061) (lf 123152819290188) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890896033) (lf 8707773006888699510796) (lf 123709890896033) (lf 123709890896033)) (lf 3260685)) (node (node (lf 1237135) (lf 102265050841116) (lf 1237135) (lf 1237135)) (node (lf 59929625501773) (lf 1004400582834143244) (lf 59929625501773) (lf 59929625501773)) (node (lf 16846266603) (lf 11945787440) (lf 16846266603) (lf 16846266603)) (lf 3211591))) (node (node (node (lf 5033517067) (lf 3489947672) (lf 5033517067) (lf 5033517067)) (node (lf 1548459) (lf 138550143057966) (lf 1548459) (lf 1548459)) (node (lf 64327672045589) (lf 1004417078461595704) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 127555966140476) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 1116971880478769168) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669491) (lf 16643981388) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398294605) (lf 990866690986606600) (lf 51133398294605) (lf 51133398294605)) (lf 9445872513900345131228)) (node (node (lf 1286173) (lf 16643981336) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 1135020364117442638) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 8560117993903508357140) (lf 1892547) (lf 1892547)) (lf 3391773)) (node (node (lf 123156108116112) (lf 8043735265026314502172) (lf 123156108116112) (lf 123156108116112)) (node (lf 131405532684431) (lf 801722103908155412) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484331) (lf 1062952873400696880) (lf 16980484331) (lf 16980484331)) (lf 3227987)))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 1204363) (lf 1204363)) (node (lf 127005875314855) (lf 11274911784) (lf 127005875314855) (lf 127005875314855)) (node (lf 53331750395921) (lf 14966636582) (lf 53331750395921) (lf 53331750395921)) (node (lf 111225898279995991730552880) (lf 6936804531906789441586) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10537279629) (lf 16913031292) (lf 10537279629) (lf 10537279629)) (node (lf 1071961176664227982) (lf 116553870311476) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 14966980688) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284712) (lf 115462277578826) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 46732801187861) (lf 783712100156669976) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279021593) (lf 136354072559706) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709890978005) (lf 9002947931467330224136) (lf 123709890978005) (lf 123709890978005)) (lf 2056383)) (node (node (lf 121506840682637) (lf 1117010363385823256) (lf 121506840682637) (lf 121506840682637)) (node (lf 581641) (lf 1008926170815397978) (lf 581641) (lf 581641)) (node (lf 16577798375) (lf 6936804525309719674918) (lf 16577798375) (lf 16577798375)) (lf 3309867))) (node (node (node (lf 4765048839) (lf 3457393) (lf 4765048839) (lf 4765048839)) (node (lf 57728186064937) (lf 9150539916047970631720) (lf 57728186064937) (lf 57728186064937)) (node (lf 63228026216531) (lf 122607492284464) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867061) (lf 9002947954557074407474) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187857) (lf 7822122127965194256400) (lf 1187857) (lf 1187857)) (node (lf 133603213598867) (lf 116560447045686) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120868889) (lf 1004413780866187334) (lf 8120868889) (lf 8120868889)) (node (lf 16846250203) (lf 134155183489116) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691175955) (lf 1008898681950502936) (lf 3691175955) (lf 3691175955)) (node (lf 138001394393267) (lf 1008922871206674508) (lf 138001394393267) (lf 138001394393267)) (node (lf 1826911) (lf 7674674273965792755724) (lf 1826911) (lf 1826911)) (lf 141304157634784)) (node (node (lf 188431) (lf 9297915703657241051164) (lf 188431) (lf 188431)) (node (lf 129207314768011) (lf 14966390792) (lf 129207314768011) (lf 129207314768011)) (node (lf 136904835899561) (lf 6936804527508742930474) (lf 136904835899561) (lf 136904835899561)) (lf 3424567))) (node (node (node (lf 79790579942186610048679940) (lf 3375485) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994520702000933650442) (lf 819750797209681966) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8929206032956583854226) (lf 11946156082) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863588) (lf 134152767569976) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 114908697059465) (lf 116557896908816) (lf 114908697059465) (lf 114908697059465)) (node (lf 11363464596172608782356) (lf 123157785346106) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 120410684874907) (lf 6936642379230459625480) (lf 120410684874907) (lf 120410684874907)) (lf 139105067180221)) (node (node (lf 6107144219) (lf 100063074762776) (lf 6107144219) (lf 6107144219)) (node (lf 12685107357) (lf 138546787516492) (lf 12685107357) (lf 12685107357)) (node (lf 9445746397716005126304) (lf 828743699055116308) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3408145)) (node (node (lf 1826959) (lf 119857237147676) (lf 1826959) (lf 1826959)) (node (lf 1695823) (lf 9396019212) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 846777889042399280) (lf 16040943787) (lf 16040943787)) (lf 3162443))) (node (node (node (lf 13624254603) (lf 1597464) (lf 13624254603) (lf 13624254603)) (node (lf 15906349227) (lf 9298276001523035996206) (lf 15906349227) (lf 15906349227)) (node (lf 134705007206549) (lf 1099000916973879352) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781943) (lf 8117477222917199183932) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 9150512881256066826256) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 123159127523406) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398229021) (lf 101164197019656) (lf 51133398229021) (lf 51133398229021)) (lf 9335178535360133824700)) (node (node (lf 51131384569869) (lf 117653516156952) (lf 51131384569869) (lf 51131384569869)) (node (lf 1728707) (lf 9150548947436481200212) (lf 1728707) (lf 1728707)) (node (lf 1089999768121016514) (lf 9002857866071852417044) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3522845)) (node (node (lf 1384581) (lf 8265105201110486532124) (lf 1384581) (lf 1384581)) (node (lf 8781650092566125265038) (lf 1004403881905946644) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211023) (lf 13959299120) (lf 7584211023) (lf 7584211023)) (lf 3359067))))) (node (node (node (node (node (lf 548869) (lf 3195229) (lf 548869) (lf 548869)) (node (lf 30239724216359) (lf 6862972514117985091624) (lf 30239724216359) (lf 30239724216359)) (node (lf 62127843434573) (lf 14966489108) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 16375513136) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 13087752250) (lf 13624500363) (lf 13624500363)) (node (lf 129754989936780) (lf 12482723892) (lf 129754989936780) (lf 129754989936780)) (node (lf 134155184283796) (lf 1004423675799896124) (lf 134155184283796) (lf 134155184283796)) (node (lf 66528306077753) (lf 8560280145480326545468) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161207443) (lf 9298113855443775946768) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 119860995244116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057741) (lf 7674692286165279014920) (lf 68725987057741) (lf 68725987057741)) (lf 974959)) (node (node (lf 85837127663780156267462668) (lf 138546787221528) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 118211393151111) (lf 9150593983432754987092) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443580645) (lf 120956211920916) (lf 16443580645) (lf 16443580645)) (lf 3490079))) (node (node (node (lf 1409359877) (lf 3309923) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981531660455) (lf 11275206696) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 62128917192721) (lf 1099000915765919782) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846332147) (lf 7674692309255023198258) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301739535) (lf 756683904919994384) (lf 5301739535) (lf 5301739535)) (node (lf 62125695639569) (lf 963886874261880884) (lf 62125695639569) (lf 62125695639569)) (node (lf 794711) (lf 14967079004) (lf 794711) (lf 794711)) (node (lf 1153058410180968632) (lf 115462680232016) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 117108525670547) (lf 981870486713761816) (lf 117108525670547) (lf 117108525670547)) (node (lf 136351858475176) (lf 16643981424) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103053766813) (lf 81373255860236) (lf 139103053766813) (lf 139103053766813)) (lf 1958079)) (node (node (lf 6936696433977169445004) (lf 1117015860944044056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 860169) (lf 1135043453861691504) (lf 860169) (lf 860169)) (node (lf 16577781959) (lf 114360350015526) (lf 16577781959) (lf 16577781959)) (lf 3211569))) (node (node (node (lf 11208351879) (lf 3228021) (lf 11208351879) (lf 11208351879)) (node (lf 11342766217) (lf 981877085260431400) (lf 11342766217) (lf 11342766217)) (node (lf 118211795902611) (lf 778288) (lf 118211795902611) (lf 118211795902611)) (node (lf 112434528969722038816768052) (lf 8117414170323392626744) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 44533509398541) (lf 9297915697060171284496) (lf 44533509398541) (lf 44533509398541)) (node (lf 1089973376620322962) (lf 963870381587398710) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 12691900407449786155032) (lf 1062964968028889170) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 68727329366109) (lf 9003056057440805912656) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642887) (lf 11677319192) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029098) (lf 117655261069388) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843423) (lf 111060070252556) (lf 1843423) (lf 1843423)) (lf 3293443)) (node (node (lf 1319055) (lf 85767007666204) (lf 1319055) (lf 1319055)) (node (lf 8634058124478159274122) (lf 860268902083624972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355080093864) (lf 114360618450986) (lf 136355080093864) (lf 136355080093864)) (lf 3440955))) (node (node (node (lf 756683911430455428) (lf 3539325) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15772016811) (lf 11677564974) (lf 15772016811) (lf 15772016811)) (node (lf 5704933397) (lf 1062972119552196658) (lf 5704933397) (lf 5704933397)) (node (lf 8121147479) (lf 9003002001051137835064) (lf 8121147479) (lf 8121147479))) (node (node (lf 720655664502898824) (lf 136349106503696) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772796967) (lf 1116994970222952506) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 91268592222216) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 141304224653533)) (node (node (lf 14698127515) (lf 622616) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 954876378217087054) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 6789203541226405904404) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293461)) (node (node (lf 6509830173) (lf 954848888547278876) (lf 6509830173) (lf 6509830173)) (node (lf 131405666967755) (lf 1062972117002059788) (lf 131405666967755) (lf 131405666967755)) (node (lf 1941613) (lf 1098979471933243440) (lf 1941613) (lf 1941613)) (lf 3359055)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952419553314) (lf 9150368779262130241576) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 62128917192783) (lf 1062972117538930708) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946225) (lf 1062963868517138480) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9887580933094851559428) (lf 14227767363) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 91277957943850287122137102) (lf 14227767348) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 118211661586583) (lf 13288333382) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554793) (lf 9003074060844199149628) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7748434236364146507923) (lf 8265123208911926280208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 138552693194836) (lf 66524279136309) (lf 66524279136309)) (node (lf 51132995575837) (lf 114358336749576) (lf 51132995575837) (lf 51132995575837)) (lf 2105591)) (node (node (lf 121506572230805) (lf 981901273039798296) (lf 121506572230805) (lf 121506572230805)) (node (lf 1035941177349128326) (lf 9150566962934502342742) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007269) (lf 8707754996888236507156) (lf 2007269) (lf 2007269)) (lf 3227943))) (node (node (node (lf 1122437) (lf 3244397) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 1008898681950797864) (lf 1384489) (lf 1384489)) (node (lf 14027440272) (lf 860290894329774122) (lf 14027440272) (lf 14027440272)) (node (lf 16577880243) (lf 114361155321906) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745239183) (lf 927820693310210064) (lf 11745239183) (lf 11745239183)) (node (lf 1466419) (lf 1135023662652096564) (lf 1466419) (lf 1466419)) (node (lf 712729) (lf 15571083368) (lf 712729) (lf 712729)) (node (lf 8255135803) (lf 134154378182736) (lf 8255135803) (lf 8255135803))) (node (node (lf 116558702747794) (lf 783718697226534936) (lf 116558702747794) (lf 116558702747794)) (node (lf 67624059232307) (lf 963883575726948428) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103053717661) (lf 909804095509233676) (lf 139103053717661) (lf 139103053717661)) (lf 8658067569)) (node (node (lf 8117414155484147122316) (lf 1135043453861691416) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 99739700883462732043010058) (lf 1004393985495842824) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908841) (lf 828755793683021866) (lf 1908841) (lf 1908841)) (lf 3227955))) (node (node (node (lf 13356032135) (lf 3408249) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 1134999473396514856) (lf 128104447402121) (lf 128104447402121)) (node (lf 133605361377491) (lf 122609640030256) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641320661) (lf 108863999754296) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 82209907356971112272592904) (lf 954842291477315600) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 33538661834773) (lf 1116992771199991862) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608357357895706) (lf 1099008066416705644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 114852675792889672658419772)) (node (node (lf 31337759285257) (lf 116553870114840) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 119854284357708) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 127552744914956) (lf 1843297) (lf 1843297)) (lf 3293449)) (node (node (lf 1269903) (lf 1134992876326256668) (lf 1269903) (lf 1269903)) (node (lf 59929625469003) (lf 1004396184787566604) (lf 59929625469003) (lf 59929625469003)) (node (lf 7315742763) (lf 9002947950159027896362) (lf 7315742763) (lf 7315742763)) (lf 3350935))) (node (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 102816082649227) (lf 123156980039726) (lf 102816082649227) (lf 102816082649227)) (node (lf 7852499029) (lf 12348809272) (lf 7852499029) (lf 7852499029)) (node (lf 16712130803) (lf 111063291478076) (lf 16712130803) (lf 16712130803))) (node (node (lf 936836693155217544) (lf 981863889644388368) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 93696104730989123407757334) (lf 14630469708) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555817037) (lf 846751500763267080) (lf 53332555817037) (lf 53332555817037)) (lf 139104664527037)) (node (node (lf 14698111115) (lf 14630469656) (lf 14698111115) (lf 14698111115)) (node (lf 1564855) (lf 9298122896727891165262) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 101165002326036) (lf 1876163) (lf 1876163)) (lf 3473689)) (node (node (lf 10805813393) (lf 1116978477548535836) (lf 10805813393) (lf 10805813393)) (node (lf 131405666967695) (lf 1004396185324437524) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429788193594314408012) (lf 936852081955274800) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3539279)))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 1138823) (lf 1138823)) (node (lf 96218610196615) (lf 100066832859176) (lf 96218610196615) (lf 96218610196615)) (node (lf 7583965261) (lf 1004406082137194534) (lf 7583965261) (lf 7583965261)) (node (lf 62129454063665) (lf 1098999263142838320) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731940491) (lf 15033983072) (lf 9731940491) (lf 9731940491)) (node (lf 855780147877691534) (lf 917556) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 999917328870719638) (lf 14966931530) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956283577) (lf 129755660517446) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 29139004497941) (lf 1116971880479064080) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638497305) (lf 136353804124246) (lf 31339638497305) (lf 31339638497305)) (node (lf 105180088500219139439820828) (lf 129751499767816) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 2056439)) (node (node (lf 103914654638229) (lf 1135023662652096536) (lf 103914654638229) (lf 103914654638229)) (node (lf 7047094343) (lf 1117010363386036310) (lf 7047094343) (lf 7047094343)) (node (lf 7986798631) (lf 846767993437683750) (lf 7986798631) (lf 7986798631)) (lf 3195179))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 57728185999399) (lf 7896161319033439420456) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728595) (lf 14966669354) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 129754318340146) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222791) (lf 702640710196887568) (lf 11745222791) (lf 11745222791)) (node (lf 102816619585683) (lf 102266795671606) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510256153) (lf 16376127604) (lf 6510256153) (lf 6510256153)) (node (lf 16980598971) (lf 134154512400466) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237015) (lf 954855485616750616) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 1135020364117164108) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520860) (lf 8560090967907697573900) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17249050873)) (node (node (lf 778273) (lf 7895963154052764991516) (lf 778273) (lf 778273)) (node (lf 129207314800843) (lf 1004406080123928584) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121032745) (lf 990885382684278826) (lf 8121032745) (lf 8121032745)) (lf 3506485))) (node (node (node (lf 1677860873) (lf 3506553) (lf 1677860873) (lf 1677860873)) (node (lf 128105521160329) (lf 1135002771930906670) (lf 128105521160329) (lf 128105521160329)) (node (lf 8929206034056162730178) (lf 846774592856358962) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905641205973) (lf 120958627840056) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 82209907429036952849055752) (lf 102264245534736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 64325524332597) (lf 116560715481146) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003542139083) (lf 7305541231908302716936) (lf 138003542139083) (lf 138003542139083)) (lf 139105067245789)) (node (node (lf 84626873552489231146975240) (lf 138546787024920) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570810909) (lf 1117015860944044108) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564942032) (lf 9002947933666353479692) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293453)) (node (node (lf 1564823) (lf 10469605404) (lf 1564823) (lf 1564823)) (node (lf 51132727140365) (lf 1004403881369075724) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906726091) (lf 936846584397054000) (lf 15906726091) (lf 15906726091)) (lf 3260743))) (node (node (node (lf 9597722763) (lf 4496719896) (lf 9597722763) (lf 9597722763)) (node (lf 1400973) (lf 981880383795314734) (lf 1400973) (lf 1400973)) (node (lf 134705007206611) (lf 1004418177973239864) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880279) (lf 129754989428796) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 7822347307946563190800) (lf 3422724115) (lf 3422724115)) (node (lf 101717107859607) (lf 16912449612) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605909) (lf 1044909887320358920) (lf 68725718605909) (lf 68725718605909)) (lf 9445872513900345131196)) (node (node (lf 33537050976269) (lf 16912449560) (lf 33537050976269) (lf 33537050976269)) (node (lf 680003) (lf 8043744303011894837332) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 8707691946493453205524) (lf 1990891) (lf 1990891)) (lf 3440925)) (node (node (lf 319523) (lf 8265096193911231774748) (lf 319523) (lf 319523)) (node (lf 8781650092566125297862) (lf 1004400583371014164) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484325) (lf 1098981670956531760) (lf 16980484325) (lf 16980484325)) (lf 3277139)))) (node (node (node (node (lf 1597579) (lf 3162467) (lf 1597579) (lf 1597579)) (node (lf 100617059360903) (lf 116559507521576) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843418129) (lf 1004411579695415334) (lf 62127843418129) (lf 62127843418129)) (node (lf 7852679251) (lf 101167015591986) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246853) (lf 116561319460940) (lf 10537246853) (lf 10537246853)) (node (lf 8781505959233624260750) (lf 123151745384500) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510272597) (lf 14094426194) (lf 6510272597) (lf 6510272597)) (node (lf 9445854497302812360888) (lf 120959835799626) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 83418980840616371656237074) (lf 10469212184) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 136901614297257) (lf 138553095848026) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103322218715) (lf 8560280116893024223240) (lf 139103322218715) (lf 139103322218715)) (lf 2023663)) (node (node (lf 103914386137229) (lf 1008926169741606936) (lf 103914386137229) (lf 103914386137229)) (node (lf 7047012361) (lf 9150593986731289870426) (lf 7047012361) (lf 7047012361)) (node (lf 15638257863) (lf 7674674288259443916838) (lf 15638257863) (lf 15638257863)) (lf 3326251))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128457) (lf 9298113868637915480104) (lf 57727649128457) (lf 57727649128457)) (node (lf 102158438020456222141603906) (lf 122607894986800) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528305913909) (lf 8707908135768241799218) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 26939175854093) (lf 7895909104260166680592) (lf 26939175854093) (lf 26939175854093)) (node (lf 102266796662930) (lf 123157516910646) (lf 102266796662930) (lf 102266796662930)) (node (lf 991329) (lf 1004417079401119814) (lf 991329) (lf 991329)) (node (lf 16846250171) (lf 129757942218856) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838921751) (lf 92366493253656) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 1117009263874179148) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 8117396131735627300876) (lf 794719) (lf 794719)) (lf 3162371)) (node (node (lf 778255) (lf 783712100559470620) (lf 778255) (lf 778255)) (node (lf 1053962173398212802) (lf 1004411577682149384) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136355080093924) (lf 101166478721066) (lf 136355080093924) (lf 136355080093924)) (lf 3506487))) (node (node (node (lf 92918464454791) (lf 3391869) (lf 92918464454791) (lf 92918464454791)) (node (lf 10994736874783047434250) (lf 102266258800686) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929206034056095482002) (lf 14966734898) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863572) (lf 8560226100085774745656) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 88520417976457) (lf 117657408552976) (lf 88520417976457) (lf 88520417976457)) (node (lf 11363716799950966136882) (lf 12483166266) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 138003407855771) (lf 81372987424776) (lf 138003407855771) (lf 138003407855771)) (lf 139105067049149)) (node (node (lf 6107389979) (lf 1135007169977434136) (lf 6107389979) (lf 6107389979)) (node (lf 16980091067) (lf 1135043453861691468) (lf 16980091067) (lf 16980091067)) (node (lf 1153045214564843680) (lf 846758097833033748) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3440913)) (node (node (lf 8191210140627507527822) (lf 123155772080156) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644900102929465414) (lf 14966423564) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846250187) (lf 12348489776) (lf 16846250187) (lf 16846250187)) (lf 3195211))) (node (node (node (lf 11476787339) (lf 13087146008) (lf 11476787339) (lf 11476787339)) (node (lf 15906201741) (lf 12214255668) (lf 15906201741) (lf 15906201741)) (node (lf 134155184283858) (lf 12819333180) (lf 134155184283858) (lf 134155184283858)) (node (lf 16577650871) (lf 8560226102284798001212) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 9298086833846011674640) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 13825343566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 7674674271766769500168) (lf 68725718605853) (lf 68725718605853)) (lf 9445872510601273245884)) (node (node (lf 85835946946058649289785356) (lf 119852807847960) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630279) (lf 8265123246295321624660) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 108861583835156) (lf 7315726437) (lf 7315726437)) (lf 3359007)) (node (node (lf 1876137) (lf 963856089681149980) (lf 1876137) (lf 1876137)) (node (lf 8781650092016033906830) (lf 860290892853379092) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 14093533232) (lf 7584210991) (lf 7584210991)) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p32089 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x138e2a484e289cf152427345598a8e15622abc5470aad15762a3855c9f930de47e44fa186fa3e827efc58f1ecd3c3e2a58f0e9e270dbc7894fdd8b0e19723b6c8530ed93f6e08181328f031e040e04fd98b0e17047ebc5730cb91e4642987908f7b214c3de4fd5844a089c7e9c00f0ad2080a7e8c76710953f3e0238fc704513f360b7812e9f971cac14a81de9f93013c2d583929f8f02dc05980229f8b14a42ad4fc39ac637c40bb8d329da305b47684fc188ca11cc6c2445b86fa116a7dfc46d1d613ef62368eb29f77079c40e81830efb1f443be443982be1abc21c84cc94831adc1a344a3896a128c5204fb9897a12d4251899890a3214c4284313862624cc18a8a1686270c7418989589f6f2c2c58a843916353ed62d085c09f6736342338eb69f631c3c38b86f488b718d422d4ac3958625d27d7c1630132069a22dc10d08b53eb61bd85e30af90d261b683489f5700bc02180629f53173c038856704be20a43cfc7cf0f3d2b0e514831115853e9e081845c9f4b16a47d1c04304553e862a4854b08ad16a62d485a50e553e7e1318346856707ec1594f9d854a29ca7cdc6b706913e661be845a8e9f203c3a74f978b42089a147c0a5051d0d2e1b6834a9f2b0db435b834a9f2714b421a4f918e5a18f43684f8f83de0274075429d86e20a72065c0cb1f1109760fc807104b93e3614c8f8b8c1218142be4f8983f201c41304f8782aa05446924d299a9a34a46a84f85848a0c0c1164d29879e351a065c7950ea103160658ced018a34a2065c0c70196334a7c1cd5d02a233b27bfcee71efe29fc7c0c31515313dfe773894a9efb00d40954f7b8e2e1c343524b5d969e2d742788b549ef31cbc3684f7786da189c315834c9eeb0f4475d4f7386da189c31583469c7707e403a82609b9b197c314848090bb163c32e4767901e1d9a3d0c5710ae61b0a3ccc56b0ada1b0a3b0c5ab10b919ae08e818287f738ec1968dcc8427151c21480b107f504f621381ed0e6a14fc2ff836b014a0cac408881710d620fc3bf87a110d21d8441e828d051e034c06a861b0c3a096c2ca803900e200942e7857f04c21e743cc880f109a1d1c411878f001a159c109813d0cd6070438581590d520d2a146c5ff06d60a94052828c9077217c430883a9ee314fc39a84270aa11bfe04e80990dfe011c01145f18b061b242f84f6f9e9a1cdc3954f6d86f215342a583929e9707cc7a54f6b8d261a6c395412182a211cc0904f6980ea097a3d6c26504ce0f12077c8590f5903a607781c701d13d9e01a82029ecb0a8c4644f638afa19342fc4f61821a117a176c36905d93d7e0128d489ebb127c255897a9eb70de402480bb07253d660118eef05760c0a7abc07d07813d562a58ef1004605840ef4f5390d61e827a8c8131e9f21843ba4f4d8d661ac42be4f4b815e03b27a4c5db0c193d1e03e83c29e7b3ab479e8e9a9e8b177c1df86b90af93d0e2c386990b813d0635a85270df53cfe0ae84ce9e7b0f4c6a44f3b8bfe0a8c30e4f038a9a02ec7814f3980fa0f1279bc6b90892139279ac52706c61bf2799cead07b6352240cc81b10313cc60188f0500453cbe357815f06693cb62a3852b0ab53cae2a4836d0d821caa794c203006a121a793c6550df13c9631a810d058506c6312857d0ce219820d7c1af038606c278dc5671e3617c2791c31115713c8604185750ae209cc0b480228d4f00c409546a38d4e1c3c3514f1f8d8e0f6c2f84f1d8ace3c6e4168859103d3c6636384750c913c5e2e685ec905f21344174f158d921922789c67f02920c0a788c01700220192091c46d01f2048a787c67f029212623eec7dd10b21d4209ac68f0d2a1caa097c6b509c901b609a8013025d01ae036800f00d5157e2a3855e9e130dec78445f38b42093417bc2f70bdf012c11545618be615842f74f0d9e0a04aa785c5cd079e17c2784c5e3010e0f0a783c57d0c1a189c3954f0581fe03f40ef4f038c160fea780c3710c160a7214dc37105353b362a6860b07fd1bfe0c581950132077c07e8ecc8dfb1bf438686fe9d9b0284011818b032a3b3277fc54d07f51f6640787d88fa721643ee47418e821f4a3cac8590f2920ae2e78efe8fef0f3c70047458e8a1fda3a1c74310551f563a187d49dff20b42f84efd8e921e723f1c72f0c391e3642d878c852f0dc414b47498e921f8a77dc78d10b61e5a3c5c8590f151ebe3d78ef9909a1e6277bc0d71deb205c779c83f0ec13bc60a1814700453bbe0a2814100453bb635a816709c92176027822a8e9b1f0c435885c8e9717fc20d87350a8202940f685511022205c3a6874b0ffa1d8441e84cf01a60f4c30d4eeb82020b0a774c05f00c2008a332c7150e22099414d465f8cca15b432f4ee79dce0c6c18789589dcf2b0c18689749dcb12dc25a849f13393b8e2318e549dc3185c30a8e689dbf040476ec62b05853b6e0e281cd03593b6672b83d11ca138f64c28b5709562d22713ce5107a6396a710ce271c7a38841688e629c7b0b5c1648e3c9c4f389c72282cd1d053b5e0e381cf03593b5617883249da715cc15c822c9da31c54386826906953a3644c8871054a220a599c101004615ec1624611966618543088df2966737d430b8e8c91f723ec206c4170842103459948fb91f62d5421188f291f7105420c840311f53b3e0238ecd8096077a765c0310265) (ReplayFast.packedGroup 6 0xac4176870b8f821c2a7bac7311ee942767e3829ca1370df41bd84e2a13302ec14e50978cda0bb284ac01902551e0e3c187ee9f533ea406a50938e1a1c4427381cf1dfd42463be8184a11f1dec3e4486782b61ab44338184a11b08a418247758a161dd2845c2650535421e10a8299052e1c7c8435089842a0a74843c1d5060942161318f9f81763e7a841c20504854206006879ca0ff3c14098507d8d7e09ac1a5504186da410283dc02d1eb2008a83cc1cf01d941de2d38390a0eb059c29081aca0e70404098507183e61ce42af506f8ad615dc330506184d24182836c11903011ffe3ff8812a0d7029c06950699ee6419e2c786609e8b17a47a2455d8e721572832c7192015418e10f9061856e008a82fc5890b89417612382969fdb1ce47f6416182c2058c774505b84c63e5219bc15b066d41660b0816300450cde1aa8336a0af0be416150559de61e123f4c7ff0fd13e162da80591f09414e0b28f94a0a3058409381aaa09f1c3c38b86faa09b1ce435b86faa0971ce42ad50498b1209247da504784923f7a822c6770e55410e1d5860107c1410635d8349207f18bc395502d82ca40b281ece0107a237ea81dc5e104e540e62fc90378d7e0d2a81ac6b50a3e1bea7a2c0a50bfe3d12819c6250cc140c6131900b039e3e52817c50b0e62154279dc817107a3bcc4088f53054e02942ff8f3b051e08e406a413d854a04f2816c2632057402c814c71906950cde3568336a04f02c47c7502580ae0352811c51f0ab5408635783ab099d407e13385e4a03b018404d80e8a0373bbc182501981520f8a80bc6c109d1405604d80970045404e27484e7088614ea7f4c5fd1fd1404601880a0a01f1aec0b482bd06994036057900b84c60a6a3e7c5e90e5e144c0ae86ab07561b4c3e784ce8f033d3c3c048678da61df63be8866a013057c35783369f0306147c080d2a00f09d414d5005815e3e3a801c0430451400611483069eeb3dd42a84fff8b4208a22aec1f10a5a15727fec1f10abd3fee0b384e69ff316ac1c84ff782ba13fc35584ce8f9f1f3c4324ff582e21b042734ff38232060a7f8c1e70aa13fbe057829a9fdb14b47e24feb805e080a7f4c0a707c13f9e0c28f510aa13f960f9855a9fc700bc7b14fcb83e6157a7e2c1f10ab5019e7ac80669f8300bc0344fb38aa2206640c88409087210c06a4fa98fce1d6a7cfc60b05353e367e08e069f0b0354421861c9f033bcc3bc4f758da620dc4094f699ee23bd406a47898f3e1e227b2c0351ec716241014825904a20427acc03f0082077a3c3c00d0f0d3bde2138ef71ee13d16069861b10871d944214063802e018a79fc6ab101d207605380d48f971f2c40e4f33821a18d41624f278da2160c369413d86da04f237fc0310dfd3c7e1b88fca9e3307e47d44ac39f0a08a2437c36f1eb121b62c58f628e9713bc3a5486b86e23e32434cfc11f650486013812090c3160c78c485f8b063c7a42dcf331d5121662a38fc48873150421c485387a63dd2147c36b051d21361b88f9e90930c347c0431386262b0a41fc2a71ec9206e2e88f688f5b0dec3d6480f8a823cfa401c37b1e891f4639b8f2684c307e4130425f83f2097a1dac3750769154629f855085df0da4177420f83ee083a108c1f7042108360fb820c87630dd41d842eb86d20baa199c36706650ad60fd82b487070dcc1c1443f86ee10fa267c541099d0f862a283e08f071f443c147cb8fa21f2a3e0c7d10f811d963e887648383206c0e0477b90361dea3f6c81b0fd91f3e40d88028ec7206c3b1477190361dc23acc7cf0eb10036407800c901b203c4064757901e1d5a41ec83f10791fae41f87ea8f4720fc3d147b590a61ed241bc86110bd1ffe43087fe8f8b21843e247b390c21eca412c86b10491d1e43587468ffb21ac3fe47e790d61f9a3e1c86b0f851ee643587b8905320dc424480b906e202a3fdc8370ff5202642688088f5321343d447a790b61e9a40fc859103d1cfe42c873e8fe321643f8470b90de1c2a413c86d0e152096434870a8acf20942b348239046159a410c8210acd207e40f85668f1320a42b34787904e159a0e0c78703811e163c281c08f071e240e0477f8f0607023a3c77f038100363a3800c8e7f1cfc006477583ce14fc2a8881310c21dd40ad818310be1ab436888111fc321ac3e182d306690cc61b38330866b0d9c19a433786ce0cda266c54109990f7e2a283de87c715141f143af86ea0eba1d9c37507650eb61ba83ac88830ddc2204fcd8a923f32520c36d148104be2a4812e9f57091c7d54f9b86da3e6a7d3c37d1f4d3dc60f68f709c77174471d4f5786f63d5a7b0c6351ec13ce61bd8f389e5b07c47964f2f86ce3cba7a3c37b1e8d3cde2a48f369ddb149c776429986e20a6214fc371053d0ffe2a683fe89c3152427043c786f60f1a1e0c37b07810efe1bd83be87f315341fc43f78a9a0fda1fec54d07f90c061b78300860b0dbc182430786de0c1a22bc37d08ad0d361b6834c868f0db41a3434586da0d1222fc37d08bd11661be845887230de41c8449d8a96127224dc54b093512662a5849885ff0dbc17f430386de0c0a332c0b30cc90e4e1bc8392871f0de41c7438b86f20e2a1c6c37907190f0e1bd83c2878b0dec1e2445d86fa117224ac54b0929125e2a584968ab7151c2ad44e98a9213a2272c54909c9)) (q (ReplayFast.packedGroup 6 0x467631582c4806f00dc39f519b8a9615247b051998a9615242a6838b071a15c400b83c693470c1c1924927924e46644cf850b1345466627984ff1351465e080835d058946561818f7ea327152c2a48b4309e22d2a8c8c3050581463e1b186fa90331cd42138f71103218728c6c28b0421462e081845ea31316347b351858a9615248c2518782023df27d0c6291f41461608184589ec30df47b051838b1a3faa8c0c5490a9a45fe2eb83bea2fb01141c649fb93f613c44fa517b8d8205c41a5503d86aa25827fcd03d1a5924b60278ff8924f249c4968928a2f300f4108516180e60f448b051778f8a0cd28bac5f90ae217542e98f6b22d145ce2cf838e973f2e7c21f516f886e13ac8b751718d6a13828b7c4e109960f4459d516d8bae0f0a8b2c97b09862cf28a7c5e307894486061910380e60f4c04850c98a6214ec0b384e89e373c3c16143b180e617341d8412385b63c540bb884b0ece048a620c2f1045530be214838e87630f4c1d84c0d85e20b0a5ffc67f21912fe62b5856907ca0e3c5f8c01707852fb6134816d06892f4610882ad0f521e3a542c4d11f4d295e07d86230881002e00582b4841730640fb871d0e2a0dbc1b886390d921bdc52b8f1b04162a125e6c0ef0f992f1e118916494f7453c1b6836f057e0b042bb8371003a09cc8b6914322ce306453d8bc717e20a045e68bd105162fb25f8d167228645b41b7836d058215dc1b882bf003a09cc53d8bc70bce1c7438a86f717e244846174bf185b2306454d86c917da0a2c6204bed85b20dc45294bc78bce306438e871506e22f1c5f682810dee2ffc5f882d722e129ee1b6836f057e0b042bb8371003a09cc881916d0bce450c8b38c190e3a1c548b78bc717f22fb414082530dee2ffc5f88c0d0d920a2c3098a7aa2df0db41b782bf058215dc1b8801d04e645b42f3914318321c7438a8bdb18660a0437b8c7f22de31128b8c6c90516295a8b7c28b05b61b2452b512185b644828b6cbdb050a32c289ec02b227945ae009801d014145a62c285be9e2b11b430f8f14a29f0abc8a7516786da0dbc850516585160aa2155c28b0555458e1f2842e90bf173c42f516189960eca8afc55b086545765dc802517b5450615289469f2f18a47cc4c1998320dbc1b88f97228145260388073186645246494f9784923e5a8a0d14118311e262e887891c754506655915d228232341cf8bb8a2bb091c880515b8ae217e2096c1a3025945662c5865b0aee17e28abc2a514d1443626884569423443450846878d0e2a628aac5770cb9454e314810308f63e628a8c00f003204c2191c36f0645453e1b6836f196e448c62d514d80f609ca8a5c071012145261b68371218f178c04382729c7b38f45a290c712f9451e1528a66a28b09147b34e3d891238f425484b113013f462b883c282433f44090514386da0dbc8914b9f8e8a1f5a3a5c15f0d5e1d2a4d0c9a109562e7a8a0c36f06e244fe2d5804f045944f6032913b802e028289cc3e51e1144de2688f38a26b01141c8513380ea17441d951318c2617aa897c68508e6191a163c10d0c6a0b1a896c5d70bf144ae3528ee6a25315fc2f6c6130bd9449e52988cb054a2a5a892c14f1295448e31582c0a2431b2454d511f803a04c288ec5870cc1446e376865ea233167c1c851178d122a6288ac47b2227040c0984323a2120c8a888c6210c8d443e3148fa6a21b284c188894aa2170dbc19051098e2a1c8c34e5107805e44162c78202a2070db41b782c1057e15b40098202a2030dbc1b88043044943fe2b9838f08a6127281fc633207d43f635686d2a117008c7e3908a8e970a943a550fb8ca219647c550f985360a7413382190af943de21487110abd43d62ec85f8a1e7073427450f182e21b0427250ef8e6e195435050ed8e761a82875c0ab015a008a874c52b21cf1cec7e250e582b61ab419a50e386be3e52870c67d060d437e39d842f0abd04fe336813f05dd43762898866a1b717a449a486786aa219a86ccef109353cc603d8f30a1af13fc27c8b889d9319a41774e69a1ae39a43448ec8a1af1a143458e6aa1ab12c425e8b78a1a7433c4d390d1895a2662867c4af098a2e4a866c4bf09662652865c5b114a12676260899ca193052424e492d89e224b24cec4bf094e267274fcd2910a63a7a863c4c31c794316085810703bd430e283850909de280a860d0c10a0e142c49050c1930e142449650bf87fe10aa85ec5070a1214044fd50b98d5613dc7bc509783e214ac2ac505782ca0d2a829ced320ad2e8e30580bb07f9245609f909691eb065c782455d86c2414a202c4010aba23d47c780b1080a2e8c20b8b56880b10845ad840516e523d685c8915122e106c47a50bb82ca3e6a85cd0b9083a109c5ad50b99746107c5ab45c983ca1cbc0468f448b8f171c2b485c89deb3bd4069505b82ca416a85bc26306951eb63058f9f01760a743d6821704320e441ff50b38f7e0bb282ad05501a505fe2218498817f056c1b381e5216605fc05f80c3216b1dfc3b68156a1671ddc3b9876d0e8e03040ab50a9a15205ac15f50b18b161972857c42f2133182c84c50a99e4a42a416050ad822e078c0c150ab8d561b4a847d08f030542a631984e4a14f00b403250a582820bfa851c7eb102d3cbe1588f2e8f8304fc3e050a182020afa84fc14909351f062a183670cda) (ReplayFast.packedGroup 6 0x174c2c2857c986f168c1c74c318e4e1c7c2a581470936244e02481de91e323c42118421082a23ca478cc311226105c4784c31884a10645aa49a984360c124cbc997171212ec4d44997896613044cb4c2983de02b40ef4c21985230c41cf8c20986330a468783971a2930a66858c21074a3a4a610cc211d5530962ca821098430e941cc8e94983f09547f143239fbe3d9c2c48322981f40fc1624c0b8a9a02c40ef4c0986f216ac7a64be98d06433c8684be79ce60f3c7374be597ca2f9c547811712d52f9e08e811912952f9648f89c5023627624d3cee5134e3b942528b9285c30ac41704be18bc6021c29383c497b3180c2be4bd38e323bfa5e7c2a5014a109c77a8f7087c7029c20985fd07c52f2e04284d907892f1638887190de92f0639b869c977f079c0c24a37946e12a451c4baf8c52117a5d2c62b0cb927ee4fd89f6971f163c122820294f32d9c5c28411120929de1cd82b294c7094403442b385660e9c53b42b3a352307c1598569048e3faa159c7130e4216bc7b68c1f056629e45c78a6300022ea4661869f0b030b6434342b39eda307c02181d90e420abc1598303048e08aa159cf6d183e29845d28ba919860b4c60f8ba91986160460f8621056603bc422912e971f3db45c74ba9848e441a5d2c5af000129e62a5854d14f10ace17282f118c203dc1594b8f983e092c0218c4096fb04440004b5d834214ca53ccc611f92304a53bc54b0a9a2efc7e48bae94c7152c2a68c711f923052530c24b1f4526560fc828b1035083e17882c08003301c0008285041e00040d085470a9214cc107800108fa1c4c0d0871b0a8e152414086f70a6d00060008bde914711945be482383da3bda107c001195e1c6c389854b03a6153441188a3132a1b1437a86fb1fbe09d4140822f21c62f3c5f38bd3235e173c2bf861317aa17ac416878b14c22f5c1078bcb1f92091c5f0839f1751083e2ca828b05ce083a530c28104a227be1d38ba8932b228c4118001195e1c9438d81dd0a8e074c2a4899516ba29e4140827705360d2c4f78b8f0b1e46bc8a28a77199630946298c891876319c145832d14c213c45314a7783a61c6c1a581dd0e4a0a6c53b8c5118ca321c61c8c210c260cb41458a6494ef0774392829b0a8e15243668c43182e29dc6184a79995e1c940ee85470a922f945f386c70d9a2fa45ec858f04ea451414d8bcf17a62f2c53bc28b0c2629dc2788a78971f333c66686cd19152d765ae858f23462e3c5eb8c7b18f20a043668c6a971f0764390865d0c5646525aec9ef17d2333c66686cd0502322a4f7c9ef0d8e1b2c5f38281191127be5f28ccb0d920a0464349a185860d324cac823000232bc4d089ef132a332c3098b2893df152458f4995934226543098cb4932b151c2a48994934315242a68bd318a6314414082770afe310c61489a11eae312a4d0c5cf079e3c2c03a882d0f2a1f4c71d83b3065a132c61e919b189d26565d284ef16b9228e6058823181e00045e48caf0e361c4c2a385490a9a3d5c60483cf05021bec5f9861316b9208e000828517bd191e23b8fa08003191c00047898d8e190a323ccaf23322e3a2f6c28b1e3110f61458bd082670074099443b803a04aa003c101025500162158c9c800326846038a57195e208c00280070002325c6518bc50506320c21d846108fa32ec2c0861f0d0a09e461b85d10f12159c414864306a6191a21dca57194632bc3898721234e1a7465d868508ca43544ca4001995e295c65a8ca30afe001c00080050a96325c6248bc50b9a0f4c30985ed105a1f4c40f83b30c3e10f421d8cbb08fa2dea411c8a3196a26846038caf13de160452b808b0e3607740e98c97194631245e283750c3e00d4141858d190609e4044834b186e07e42e8878910460cb477c8c5f1036040459982bf0516080c10d8c1c93df268460388a3196a469c65d48a3980e268465788a313de11f465d49ef94ae2f044f78cc10c2631224f7c3d30b9a01cc2bf8c4f0bda20cc3ab89ef012533062a585491f6d2f0652b854b0a92331462586131f6d228e65788a30b9a2f02451cc970e4218e438989a1180e1a746578a5706ea0f4c2bf8ca3178a312430f86850bda184c41688a3103d32f62ca8039047208425a8c1a30a8e152423e919e94af11e48c249ef82ea01b24d0c08b0396074c52b89a1181630240d483d1182232bc38985470e421a743428b5113de13cc5ab4b518a922d425e0c3a707362f048d48cbc8f071e0c1f04bc58a9615342ca8593183a3f2464849a1978a295c65787130a961c842a6869d192e32ec34289a10996328c1cd8cc1192215cc1c54b8f873632424d0c5470a9615244d08b8e9f13010c0344cc38a9615346138fc9198533062a5854923152f1665783a7178a46a41cd8cc094af295c6538c9707a23e84045871b0a8e072c0e985491946132c8b78b4d0a0614145a989e916870d8c0d64a57980e329c230847b168630dc64b85d11946132c8b087e50fc21e7c3a28a5718be3e248d7c62b235b04041624f8986563e225a1c47b0a8e152c2a482791946325c65384cb10a62d0c5a684ab12fd46ae1288feaa1ab43542a3854b16fa12ac5c350d58a8e152c26190d49edb01147b651a98a9615348be51a78dda151c2a4847d0a6146962bb845ea3471c4c39086a4a34315242a680870bc60f1a8cfc6f10a69))) (q (q (ReplayFast.packedGroup 6 0x434c2b68451072224b400c8c87058a268a228c09d09320e1c80a844708a143368668b22a48b496c074920720f21c447e592450e3e434c38c87110e3e0de493a892d24ae07fc1408bd90c561bda93ac3790e3e12641c381ff24e911462288532a4eb2f642299014a48b1c7c869877d0b4618342ee90e3248949ae2c391f6a4b71c4438c926b0df6496c1f58429050249a2935d25b016249c49355273a4d2026c04b924ca4e307bc04e80e6a4df32244ce526d890614ca935d25b07d610a438f926b0a6626748f5849508a2126c0a3901521c949ae92d83eb085249a438c87110e3e0a0437b8477092a2672934c71f21ca434a933c01d0589496e388925b24cb3f9421552638b460e2a930cf33090143960e290e4a4bf02b40a28050a47f15a491f525b8efa496c61b871f0856497628f852923a2489a92dc0ad03fe467c38c8711085614a414086610ded496600b800f04363bbc02852579346096292ac2cf1c45494e59489e106aa2b7a928ce4d1ada0b4c70e52238e4e1c7c9118ac304b1493e4a5891f06ae25da922c71f186e013c00c8259058a49127ddcfbb1301493686c899c90df26a443750d9a3d64362925c88511360c6c43e52499116100c4445207838a481a923c97103c6277a869c49b133b26748695245864a48a61228306970f269c8668b86a43b18ac90e521b8e3e30dc1c5804f093209640ff921b0649489e91384ad245148ee143834904e51036080923a881710342054e219c422a62921c58523ed490639387190e4a1c4433491f7247f15ac306523d8f860cc291dd1ff21d548e628984ff169947fe2bd82c28aeb15d48ff52258e4e1c643928711244948de1a68364a46b176c1e15233816210aa918c62b10b948be03c807703bd48b6024838ea4570ac448a522989422c32913cb1709722c12912c5a90459488e2cd85a504b14886494811d12a541e60e19078a43f120424386290cb948768f48482a43747a418352198636284a42cc1f310b148160e29204a42f1d3487e52159e660c0a0c1c6ab09fe05740c15213897a2cf2908c4ff15dd47d629291f4a41f130c43e520d863e1a82905c59b0b853d467a88eae8efb15cc2bb860c8307060c3be8f90979b151409c80be86b72f341ad520986060c040a28228a40f0754076520583aa03aa901c351017d4806222849890ab1ccc31e85e910aa1a328ffc5790c1919ae0ad83510cd547f618391fb9e663c3a8fcceed06aa056c84751f78b3616fa5ecc60717b135de31f8d789aeb35dc3098d74a3eb112463251f38b6236228f8c215063e09628f7c44523db126424a8147071d47ae1be8379092947a61be86350af9479e0158068a3cb3c3c19051e3886e12128e8c49b23a212525afcb5f0c7e2a8a3f4cef50fd23be28f0c11b023226fa368c6ab02ba1b448efc77d030547763208a98a3b704e450b51d98d5a0cca7ddc4c516ad3d4676083971d31273608b89cc955b1ee43e182eb05160cca4fcc149060d27361ab8f508e1727e438589cc93f3045c08c8aac8e17046c4fc466d9f76154209fc3690cda1c2c09f51d7838613928eac1ef1815474e2948486a3a3050c22e4b2392e2131459151cf82720bb2427c837109d473628f84e6a39712fc4ba51c99e0a052a8e3c4291f9543de0f990f6a38b04240ef51c39c4e34ea733c6cd0d92399a8e0c599070534860b8816908b9346e68d839b1a4146fe0a48304a37b006403251798b3245e219dc1090675467e073919f01d142ae862845ca123057484890aaa377345c0d9c39d1d2d062608b8156830f061c0d98188a37304342404f518a1633347a881888eeb1cc43ba51b79f923d6c14b5185871e02dc14b4ee1a352013c3058c36959f46141804a8382d23ba24d5c9ab15322a0c18a8954935726ac18d830f12b926ae567830d135539867708e610c26397a8dac31d12e5266e4cd8381131946ce7998306948712c452151b182e20d328d4c04f0451102e57f840b1641416e059905aa1af1c6438890d686770cec16250cd898243325f4c6131d592e1e5f48b86a34f131454c51a3898a251a8cfc1f308554666388871f0d494656008801700d1462e0218041060d46160a082c4a2df1d3c3ce512f999601b2887cefb04214406294842aa1ff0c1c19050f98e4e1c9416182c1067604140ef505b80f60a5a42ad05b10a943960ea80e6a1af14a437a50d5a18a117a868c7110e3e1a72867c04522e5427e1f5842aa0eb02bc14b4817902e416e41e8618a0a72c9c54b831b12e5410e149860ca05f070c0e780e6a05b07bc0d3502187ce3d1a7f1c045071d3ee631080f705693ede08482c29f4b07bc0734fa39f1643e27d0c5db078921be2bd886e8f13160c3c44f1585b63c52091c58302453db602590528b93107c2e4477586a61dd278cd1011f4930e62cd8c38934f3ee44d34bcf83da2f3a785c4f321ad3be605490429def0d748164ef582be40824d4c14513513bb61aa90e49dcb0d7c82d4ccf83e241d2666c1e7205d332e39c8858903707e440d4cc588f6443a661c5491dd9308e53b8c22998301c42e7825e993b13441e2412d806a04b2644c67f213d19a62cd859d0e550bb633482ec990f162412c4c7984c645ea633c01d0026038c0ce80a098cb059c2724c6183e21562628c5750ade16fa621c04d071930f600c814321fd30ee2ed83c69873) (ReplayFast.packedGroup 6 0x4ace1cb8df8a5632bcc20a8b20a55f05446b652ad821a120a8efc26302ca0d741a544cd8d56057427f84cc8da7477c36952ab88564012666c1030c6d1f2e66687cb066d4aa60bf8536a4d305ac93452a78a6e121a952c58b17493ede1a58fb7068d0b863da82e09a830d8c7a04d019a02030c6a052a3a2ee23a284fc5db07ce0efa7f3cf9d06ae427a0dcc2ed03720cd274fc5230de934a60f68fe690a734a474f885307b63a8a950c5211f894a7e1a98ad2a53b130c5784fe7811a14247f34d3d9a7a030c67f529b89762a3a901c8e906ae232a8e7cf3317fd3fce2888ff2a2ef22e41aa88d6862b045c09c83150562056c90191cf0e0a45dc3dd52998bd243f290bd217066d4a5e0e2855aa52b14a437c52938986260a6decdbd11a94a461a8835313c93fee2908ffaa51b0d4c5705287805602820c1c35703054a0e13b917aa423484457b527d8a521bea8abd157161549de0f188b88aeb078c08b85749cc7397c3428e62a4cf174c2fc525794ea294c1a98a5ea4971c64388828505021bda912c35315bd47fe2fb857ca3f3185443351c186362f428c7d16b0d4d45062588b14a277043422e50f98a3e1bd287bc8cb11ce0c6c4554dbd9b7a2b0284fc9e120ff0a944e14f9d96520a9453a4f51884e10745794e23807a47026e0c02b00c936f61528a5a80a30e1c0284da1952e0a94529445188a236766ba84c517a1363e53385e914e92c5658a88de96872d0c4714b1594d60a9458a4b4396862c826bac8e71f3a2c9a5e8c973228222aa5a1c2a514dd2c062418487088614da567c10308fd26ae79991af0901266e007913a92cb0d8c298487f9cc635c416d8e448aeb0ac48fc445192ca02740f7887f0ba611444cd8575247e05845678b229337259404e928f16452596228887f164626ac591887f050a4a3c4b2845110fe3dfc02f92251336490c4ba83250b62368413c8dc10516251a4cdc87f0ba6114459181f3133602749478575247e0584567c5f90a5a2d0a4cdc45110fe2c8c4cd89ab84a2174c38c871f21ee1df430685a5050609e49448301039a05041a582c492cb11444d5887f0ba618342c8805f186e489405e822f0e320c94141827912ca49cc6ce8dbd1c860a2c01e8bd093371314591845110fe017c142928f186e014c38c8f7f13c649f41418279160225961a58347150604248ff495d8b1617e243fd27708a2018402f87270e4a2b3c0f78d8f20a635d443f894b12ea0584591928f213e490461b877d247e26b432e863d1ea203740ef907f06ba25944ae814913363a624aec32512ba43e41588e22a0ff075439387251db6069c295907e9b1f49dc567845100c2017c6c78f7f0612492c8c792050282499c2149256a4cf1c7c3be82470602499c162835d050d495e9418f7ea31f1c7c9444d8fa4ee1144591928f248235d46c789749aeb13146ba509f8e321c44296918e9aeb2b3c591871109763cb45864acf959e25cc56784c5164d2c5e1348088959f49dc591928f247e1df4228871f162e4a4c1af8acf1ae9363e2d882511cb135d658b8b2324ee4a3c228924103e601843888251250e037492b8d7510b22f9258bcb1708a21c7c6c78f7f2512052484f831b095a25b284fc4ad1521363e84f927716464a3c2ba845103e61c9c38c87250e224a34948836504ea4a1c06e8a83069a077c0828ee90112176c1df8be50a3a3f92541c16d15052c5e93b8b23251e48fc3be845100be30dc029871f12ea278c93e8d8f25260d7c5808acf86123dfc1238acf25112c060f1871f14e62c04570836b0a8a02a40ad90b5026e04ec24d8b16a5271c6438886f70df614a43304d8f88a249f402f927716464a3c61b871f25220c247bf8b2b1602091c8df8301162e461c1c08af50bd2363a948c45124ee2c8c947924103e6018412892871aea037492b528f83e602c421480eaa51b307c128928b9c96184c724528984a2091c1825287983e0944730527788a2038493b80d901be025c04e80610e3e307c1288247050209dc7749289039a05a41829286a5131c9c38c872503be0d2c77792879efe3984942d2731c814a0e0a4899ca4ef0de493b525d93be2b741aa8b24a43713cc577445188a2174c388871f24363f947e584290efa48fc30685f90b46497290dc451133a486c940c28501d1486e92185d30e3e0a14872849b0b460fac90d42eb82720baa93fc5a307253a0674086131cfd49f654c8975022e278a934d26909d149ee2f48f74a4f3045c16e5267a0c2499c8e5443995222a1c5498439151d49de1bd857524eb02c41fc5273952e2b7c1a889e0a4d3139c225853aa4b702b40285197a32e461a228c4510e223f2c5914c5183ce07ac48f44518e3e1144920842907d649ca228c7110e3e11447f28c510136025c21583eb2499495e39387251e193146872871108a23f9438f8c5107d6434a628c71124ca11466288451013a0a04911909fa13e491654c84c51295427e92784c5213e278a911ce75074e340a84fc3571655314638f90e518a210a40f980e7015a30dc24d80ab08a2427c8e5828706ca14ac91351cb8bba09ca84fc0ad0aea43948e58259244607f484f9224a39715d4872871f064a091492b81fd213f0adc8754c51a13e49a2591cb230982472a228c71124b63f2c07492070e4e1c64392871f248a19a48fb8c51248249ac5e286f706be)) (q (ReplayFast.packedGroup 6 0x325247cc54315d922fe8798911197215142a1840126ca22fc31d88f90aae157c28f81c716de4de477f48f9997222fc31d936521e624442a285430e722dbc5a58b9926f2084a45fc40121e624442a28543117e2d8428e855903e623b65b588f9083e2cba45fd0f312224d3c2a1840116f61474598855718c2156484981f3225a22fc4768425168d22fe20c8543121a242445f85e90a2633225bdc5431672105c5bd53658d0643cc4888cb90a86100438885571f96147c28e936d26c62e66341863b26ca107c5cc537b82d6008a9bcc46f08ca32942688ca08877004421d50f3a6ce43cc2cf934ca1e743cc7f19326a6ef2f641fb83fd076e075499d857ca1e743cc9b3c395191d43ce879891126ce113c1be934f070a2e042008f0326ce43cc246934f0a7e4d3499393771dfe02c45a18c46a6ef1c4490591f704ae1a829bac59f226a4c9e1d18bbaa1e743cc9b34bd3839a07545e984e8a1e724442008b71264e1c7c38c83f121e61262993d34d08022dc4993891103aa3bfc1dc8143070e0e141bc8023269e10042e1901d11e14c9e2008b71070a0de4488934f09321c5c33b83f31dfe2e061db857c87e7073c1f984e896e3125c24a81d50e3e0ff25a7c4c517012cc639c932692232e749ba88ef0e221cec9a785450a8210049a685bf0b3e0ff4598841716e123be5ce84010a823f2c5a78911082e23ba5a7c419084a2d3a9bad3750a8a150420b8425166202c447753758a8a15045b88b4f01621064488537399660e8c1ec8bbb00562f725cec53f0a822e729b8c1cf09d1405e0b89016a6df105c5a2536d96922d2c31d8b38a6d70f2c65953698d721af42be53678a8614fc5a2841717214d96486863b12154d8e20c8900973b2d3420b8b9ca6c302141e24133802204ca59bc59d0cee15f259acb370c762cd29afc03304054d762378ca4a6b71cec2ab53598bae15f22e8c5450a8201d42e883b494c700bc53153478e72155a1d6c3ad268e14529abc73b26490ebe2a28541075d4d5623c8fa6a6a711e454245158a8214fc28a53518a82150c30f843ea69f16249a6c3a119594d2e06f8c0aa69301f401145158d8e14521d6c5450a8217341d643af80e60eba9a3c7d310094d160e2849684bb0cb4145825c876717341d953438e6a15429a0cfeb200715a4801533f8c9a194c5ec533d86de19d4395514f840a0a72779c087229d3b3e027933c9b8b19cc34f47799d9e08b23b6cdc51b920e7c67540cf83d2045c04681870eee1de43b68ef302ae06f4067533d8b560e3a99dc67b09354ce681f82c0a11f056c8478336a3bb18ec8ee53378c6218b4395533596822a7431e8b3ea66702cc14d53318c4e1894395532f8b1e198a996c12702523f1a995c6710cde15f28ffc5f523fd4ca613c9086a36719fc8d953278a52155a992c6730d391f7688187dd07614c8e32a8bc0a6430ee41ff531f8d6a4c7639b86f4a63700b403453198c9a2f0298bc48f009a0e4298ac67309353e162ff80a51f0947b62b4856d23da474422e8019071d28265048a26a2af455c46e52638716498c989c5a70e554c4633485be9413282415288c2a61f24b414e860b24c54c3639d855aa617008c7e3804305392ebe2438baf09014c261a98ad6a56f1ccc95b484f909e1b3a983c62908ad4c162b9922c927b24f47004a3b947a16c451d53038bbe0efa980c65525ff14bc37e52fda3f63c4a8d9c14919123c3c8d491b2a5f71c3438b869ca5f318446f752f78b7a16ec7a64a778e2e1b5c5e0412594ee32ba08fc73b0abd000e0928003023d4bd62cf85c2a5e703e407b8e30a5e305e40be8d5e96b70de45ad52e5936228ac1aa8a18a58b1cd43988b28a4ef4b145124397872e39626d5c231047a36aa78ac5831e29048e01481229edb04147b645c9854a1722821c5dd20853f6e0d08fdaa40307a493b51cd8cee480280cc6b5239918063009018987b19dc61e51f58d7247d28dfc67f237d46a62d591a8a043176c81050bb86c242ea105c58304151e0e2a28782a2eb16148ba4f85884a3e127a2c41f1e893b862d28ee09e7b0fac61b4b5b8b4615f25aacb5516b5351e79e92e507b20f2c6a352ef943a2bd418e8966a5db396c72983d91a754a4e1e58e5096ab4a4c5aa4e198d121a2c70c52eb8026006403452e989aa05ca973c5db077d4b966a883cd1d454b8e749839b1d554b862cd860ca5bf073427252dd89fa14245bf4d95810a13740b9493d9ac211d470342399bca33b46ca823912794b6e05780e6a5b316941134fb392ce12ac576461b8e6a3ecc30d52d78bba0a1a40bc735102e1542821c5a520854b562cd92d38b12170a968c5a307d618325c5c5b70b6a2e2a7e6cfcd22d91e1e01e87868f3720a43cd52cf9c0e11cc6b04fdb806211e47ed52cd8c3e1922965cdfd074633c2964c59b0b0a170a963c2a3128d4b1659082a314dd4af66fe8e03074a33c249ec93d097e13044a0493d927a13145254c31871630dc95a92bd09aa30c2961c5b70b6a2d6a960cd031cea0e947384f4987e23d2295fcec308ca3ad295ecc37256a006422e513b8c6a44ea95dce03073637e2959ce03074e33c2958c3cb1bf5491e6fe92b31c05484e958841708422bc259dc4f316750e5e72983971c9d2d5e9098b5698a331449235213a426260295cd0c508b14ade2d8861ca56b1c7c2d191ed24c5) (q (ReplayFast.packedGroup 6 0x30648bc8c8d0412324c04883d919320f943d390cf1956184c06382ac8123048c619825d1962311458e8cc10f2a20b42e7912919562444048420b87ca433a048c123186609746588c45163a33043ce87572292022c5dc915d01860242104c123186609746588c45163a33043ca882d0f3a1d243ab808b0b9e0f4c1d8912907ba32ac8678bb922ba4482091c25d196231141b68371218e324c1ba85cd04ee2f6c1e982090ac2030c5dc827518fe048c62d820b064515862b0827518fd158613b820904ba0d3c6588bdb0246316c191837106da431c64983d3229217341ba85610122082c8ae45618ac2082462287530f4e0aa2191c34f17b607240e883711806069c16783228ac3311460c83b3846608d45dc82c7983e32aa104c37106da431c649825d196209dc5ed83d318320dbc1048207157108261b8836d218e324c12e8cb104ee2f6c1e991490b9a0dd46228209054a030c5dc827518fe048c62d82c710661d5c049820b1805024e014817701250b1e12e8cb104ee2f6c1b8836d218e324c2e683d304ea31fc0918c5b188a07240e885f12252158465b8cab0d8a2cbc12a81a725c908261b8836d218e324c12e8cb104ee2f6c1e985cd04ea31fc0918c5b041245741d99103196e1d6441a85f082470db41b782c72286459c64f8cb70246300a104c27518fe0dc41b690c719260974658827717b60f4c2e683750412082e5978cb705a218841054b2f84ba32c46228fdf183e09446558c6d0c2627061648a96841331fc1b8836d218e324c12e8cb104ee2f6c8a48375183207dc0e481d106de300c0d3802901ee05dc88187510e7e08244e843b386e20db48638c9304ba32c413b8bdb07a645241ba8c1903ee2ee48ae803922061d443e9873f076603ec07b84c9193e3314601425d965e0d3c62281c903a20dc413c828518662c745ed825d18b6450c8b38cb71806069c16d832382ee26fa12ecbdb069e30641b681c903a20dbc1b8832d04ba29643cb82e70f1a31b45a383231806069c0bb89c0968f30641288253177232f465540c7817a031c8b18c98966b3c448b64b2f850631fa58ecc19051630ca488c59f04aa4b4a487cf05005a04c2486cd8b08ce3ad2485d1ff0ded24269788d2302f634aa47cc9e71682142c59e48ef83f201c439f48ed861a36f23c3c1f70f0d22fe2a5854d07e51ee620d9342888303e4236861f08811ec6887825e83730c3c15886ad0c7a06e416fc7b105bd06e63dc87c303710b8617087c6914746a405d8ece90e700c4839465b8cb628b2382c6730929196e25d89348c77195c327857c8af70dc4304872a8a7b07bc04e81ac87e7167c1c5416f82de4dea1f8c02b2691084e2bb8662836f242c9a783f10e1e14f48f5840104260fcc0db8711117e15f41db88728a7b150c29f88ef0427150c29e8aed07e60fc439c8213080215ec28e9093076e257431d457b87e21ce439d88ec8a7b0fcc1f887390e7606dc3878213080223e49a7865a87ef3c4c89d8f0e87e72e74109858f042606dc1f8873907e61a0c32e43f387e22e742a0873b163906de1f881b70e7615cc2b688a2836f14fc0db854108020fc438882130c52150c5c68577169a106448780b11dfe3ce43878401240a12620dbc2130c520fc4386870f0a8614fc0db90f109ca31940e181cd07e60fdc29e849916f227f42878ca48a7b0fdc1f8870d042618a40db84e5039a1c3c2a1853f09322d121fbc3f108021c341098629036e13940e1855887e710042ac82130ca2150c29f91cd172a2d144fe8ab10a260d5c1b28c84836f10041f8870d0e22084c31483f3077215ec2bb853f09d61b8c29e851d0a4a193c0db91cd1de23eec10986e312ba4dca0dbc705037606dc2a1853f172a2d144fe8ab117260d5c7c888650ef606141ec8c81050632ca1f9c3f707e63bfa29ec3f104261b8c38a87110e1a14f432f8135269923fe08b8aaa90e721cc77f48ef972214fc2a1936e91db197c109489f8a7643c22afc1710d820d221f8c3f126ce4dd49a643f187e2071c200855f07e221ce05888f08c7732941ea8cb287e30fc4477444f86f6162c9ac43f9a66218a422743f187e24d3c20083fd070a3bfc1db837b042614f41fc857d11fe113e31281d709310fe61bd86290af90fc69a7821308020fc4314871f23d62f621f8c71f16e212641f88bd28427100465c934f122243cc10988ed0abe07140e3863b10e64de477f83f90e3e181c30183790932113c2be48738c7643cc20088ed0abe07240e381c51222155c28e8fcb04264d3c29e88730832227c484487390e6242645f88ff0e3e2f64227849891ff4da43958eff0cee2e0231dd0f31222100447685570a3a3f2c2a2863b11ee1064596463ba1e61004476855f038a24442ab851f1f96084c65c85450c7619cc98a89090d3918ee47f8b35083e2dd431d8b7291ff23fc31d88fc91db23b4485c3a1195a4d9c484d0cf264d23e628e817f038a1562476c401269e2444109870f23d622fc879873b114522fe2b9838526ed228e2df934c842743cc488934f197215142a18401117e23b4388873b0e722db45cd8b971692107c2f4890b03e6084c2ac84d1225a14744518cc691db100487985450a863f2c47690f3122210042ab851d1f96150c47c9363167123e687984010abe071c48885570a3e4d3c65c93791dfe180c2fc88f926d6) (ReplayFast.packedGroup 6 0x38b424480871b7601a48ca8f11045e02f46ea8613048e366c3d3cb8105160ab63cb87a7055910b62168dd48913375417e8d9b07a638b41ed8e330bde01a41ec8e2f0fb236ec2f18f0917960fa424447d9846a184c5c087970f4e0aaa216c23517020a2c3cb878d18490bf603483d31c5a0f6471785ed1c560e7c67c8231848e00bc7c4406987a638b41ec8e2f0462366c1ed8e331c6a01a421685a104920bf400b808704524b5414d42fd8462366c1e98e2d07b238bc2f68e2b05fa010c5e945ef8bbe135c1e242fd9c6a01a41188d9b07a638b41ec8e2f0bda09241ed8e33085a16840488c5f011608a4115848b09a2135c26c82fd17fe17bc2f981df0aaa20842c48f6b1f6917be1bd809118be17bc07281df005e3bba2f7c0e721ca1554091899c8bdb0f94767448b9de63e7c1e042fd87a638b41ed8e3307b238bc71a80690462366c21684d709b210bc1f383e51c5610d42d0809118be154c2aa872b03be0bf41ce85ef049e33e2216cd6b03aa011c1f487db22e613447158e310bda10b428e8521092e122c23389f3011a24022f6c0470b4202bc1248228846301a46b5802907b238bc1ed8e3307a638b40fb823101020fa43ed83c31e1213442b88dbb25e638c4916807106ee38ac01e800d0f3a30ca118c205103e08c46dd83d31c5a0f6c71985e31de6135c5e584899e02431c13a8348846301c41ec8e2f07a638b440f83e707ba17b4715803d0b320dcc0fb80691ad600a471a809118be0f6c7198dd517020a2c3ce87970fb200343c6838301e24bcc8bc848909a208bc118845f0b8e387c34d9336903f0f6471785ed1c5610bc1e98e2d1e1236ec038803d06e607dc0348d6b005238d40488c5f07b638cc0458dd5233e2e0414582550f3a1e5c2e3800d0f1a4bcc8bc84d10462427c9818f6b1c3d17b671a83d91c5e024462f83db1c660f4c71683e522e6005c02683c109b2077c2aa8a8480d338d41ec8e2f07a638b42f6881f173e01a471583e522e6005c1e047db81020fa41e04069903e366c1ed8e3307b238bc0488c5f07a638b40348553173e427c5ed8e3109163bcc6dd87db077e15c42b58c0317a70e7467c47db807a16641ee838317a61f6a619cb811ba92e7e1ed8e3300d21484036481f9b360f64717809118be0f6c71983d31c5a207c26484d109ae38c44108c33026a38e430f846508560f741f28e2b0b3200f42458b9f070530ce03490cc950b0f642158e2e90430f9c215481f83ee01a41ec8e2f07b638cc1e98e2d1de614c46dd85cf103e30cc371842b1c720f741f285831c56166401e88211c622a14622c5730ada16fa410ce2b06e6187c4104c33903e0f4c7168ef31b76173c1ed8e3300d214cc0d1853107b238bc84f81f70122317c5ed8e3106ee30cc39586d7260638e41ee83e50b06187c7158599007a2086410848b0faa0e0a619c0690bce1c5c37b85872065207e1ed8e3300d214cc0d185310bce1cdc40f87170d1e1bda40fc3d31c5a0f6c7198c5f012201a41ec8e2f213e14c439b8bdb1c620ddc7798dbb0b9e01c4299817503ee0dec39585df0dae4c0c1e28e3907ca005c2c1861f1c564bdc2cc8435103e02f498d875119f200940474bdba66e2a122f6c20b1c6910fe26b9302841709242d092d280d30f6471783db1c660f4c716846108fa11e471c8e310b06187c5ed8cf9041638ac2458dd5087e01a46cd443f8b320ddc1e98e2d087e0f7478485ed1b7501a60168043049e01a221fc3d31c5a166401e83830fb61f5c3cf8745170210fc6dd84c91de5300e12a85c297b70f6c71984791c6211f471c861f08c20f6471783d31c5a0e74715913907ca167c6dd91731d9e0e2c00b8d9b09120f04264843f0ff22f4e6ea879f17012ee631484d108b92e760ad835503092e6e27f90909733473c78942138ad6084a5cbca2b054e23a25c9cdcd0cb92e061458cc093ab271494889d496f70ac470e4b75824a4cc25b8c54b208917162b9856d0b8919ae287866a96df15b42fc41b587561abc0af8ef5099e20040da87eb07c12db62438c9d09052dae0a4867f1e260c1c5b0c21506512d7e0b5844b09c52d2685d83490d76198a5a3cdaf1ba20cb46ee40d783de06aa068c0d1036a035a597c0a71f520f8a3ffc3290609133e2a887ff099d2c7620e8d2894f73b3c6444a658e5e4a6252ec5690ae6198a0dcc3530371296605d93372155295638c87250e2219a47a14a078cea1a92488caf5106b13144b347538ea6354a419d33523ba2d7a3acc88900451d5e1eb83d51aa11d4e76183d91d5d1d262eb83c48b83259c55c830d151515e62dd85bd0af915be8e481de879b34ec72983cd1ca1158650e8a6705462bca1d9cef3050d0c8e2b8856b0b810b1e2bc856f0bf10976787876084130dbc0a091c5024719d418140c7a0b2069a048cc1906da0dbc1b88c45024630cc58e809117b629ec62d8209018e2ee4119828118fe0cb452c8a0705ce094c6364209812229ec62d8c4502462c7412e8cb106da0dbc1b88cab0c26299452e82b114a9031e063809114f6316c5ed8c4502462c74619836d06e20a0412a8c7f065a281a063cc45183208d41634091988a30641d98123186609746588c45163a33043cb878d011630640ed81c922f232341048c9301220f6464c83e5018e039c21740c7824630cc12e8cb1188a2c7466087970f1a))))) (q (q (q (ReplayFast.packedGroup 6 0x220633a830490fb1c5c37c48719d863a941e98d5290cf2f9c73b48658fe22114966486383de027496d4801862e0c7454c47eb9b0e119c758462388c636121bdc62306f51f3e215843501620ffa3d7c3a11d291d666a584651aa51d2e33a90ec8c37074c395437d8cea0c021bdc0fb056b0cb415a87af1c750de60b28344827b04f42138f3a858f092411541b589061bc424040218e2e1c34350401f8d3e006e38b86f6802b47ac163889d22e20b1c44e801b112e0de400f80151fda028200dc2c7113a0dec449889506f2022c0da8899110621c4010801b003e00545e784ef0eb10dee1bc808b113221c40da888309d61d2c5e7889686f321c4163889d06f2225c1be837b0a5a186a1bdc1b51d1a0dec3f5437d858e22741bc889720da22540da8e8d06f60df43e78d2f099634c23f5cff911111f3e1bc88970e9606d47468d328e970b1c44e906d112a06d47468899110621c405284eb0a5a14a444488811122107c0f2815d01a61d747a78d5486f3226443881b511060de42758bcf10e20b1c44e837d0e962254661861a8e9721c43e784c9036a220c44c887109d63dc44088f53051a096c2a782c7113a2224299874b0aba221a3e7c2c7113a14bc30dc889011a22021bcc899058e22741be88931dca22542f3837909da483c448847f0caa226a163c2c723d50de60da88830bfe21c474681ed084e186a163c37911020b1c295887c858f22243628899058e17a41bc88812136225427d8eba86f31b14163889906f2225c0f387311112144c0ba86c506f60df42f487b9102620dc87e8887202e14dc75d4379911206d4441837906f60df43e78355110e405c3f5888b1132172443188708fd722544448513036a220c1ee83ab1e7e20043f592491df11f3e4448899036a220c1bc837b0b9221c43e7888b10c710a493a47cf836a220c2f485ff0e5e144c1bd837d0f9e101c44a9017110e299443288630fda20f4300839b0c3106d644281b510ce0df41bd9269202e2254440889d06ae485c44580210036007c00a88990f9e1d62934c1b510ce220444e835706ca219c44e8889058e22642f48e7690cf47ac43391718e7207cc2ad852910fb224425d887ca0db147c4494d55a0da21f20dacd55036a3fb444b41b5a42e219c4458d55113217f4444900508021cd40da4d55858e45c444a889d1132485c445837b111217a46aa517190ce401490b909b08553b961bd885311111e0609c83690f0242b25f1c71f0531224e1bd837d22e1219e44c8871242e222c2fe84131112219c44b84310e6a224c0da889d058e17a475641b5a42e222c1be8cc31dca225444384ef0369224e43888890826007c00a8881014202346a44867911221c44458899003e00541bd837d2552219c7f688810142224c44a86b50a3e1382449c871011a17f420980a706f20dec1be83ab02ba2f8c3c1887d026e04ec24b889290cf2224445889906f62274163872f0bd2219c84d88951aab0eac7514867911221c400f801506f60df444080a10a2602344338d55110e0eac934509b8a42426a8f5c89723d612fc44d51eb894e47ac44950fd86aa43f2954c1e910f94a660468822a42f182c90b5269a02e225290bc37906f602ec1ff51eb8ce647aa84dc16721353b3605d8ecca3bb46747998109025d473e31884569147228c14d51cd8a2227aa8e4c31d12ed292e8e48a4b097228e28e4c4bf096628f28e3c6b52646117261bd099186e0a728e2c6e70db61caa8b6ca99098a12fc4a95167a55214ea8b1d28f219945761aa9216a2b74cdc22e5155860a169c33f9134962f05b458b49f583ce13cc336450189de142428089f49eeb142c0f38f74a2931cec35251438b4e19cc89a514189a61b0a89cc5070a0228fa7e0c0451f8144860f9811e942f0c3450b510f8ba6175439548a7925e0a9445351078ad2456a879d0f3152d440e49982a7115543ce46582a7142542ae7c5857d0bb20a6a849c70b125604744aa50918e1a18da822c6d50db6121a819c6e10dce121a7fec6751f771cdc3524fb58ba617647f74fa989a20f1a75ad099246a3ad2649c8d9192628727c8c56b22a93c0618f8d9e9dff207c0868f0e9d6b3c2414c4e818e763ff2560cac112e60c3454b4e33888e38c60a18bb89c5b1a9439b86629b9b18a422e4dbb80fe02042f24be997a212dc5a14ab38c9a194c2be48d39566107446946179b76185c5f44dbb9d56185475f40eb83e603aa6d7c97706a625826cfcd7522822f426cdcd7517a212f48ab4d2b89562c52473ca29164e0a9c4734d299af611cc73c4d23a1323c22664c2a7143d2b8e1ab8ae28c2318447404cc7888e120a65ec719053132de6c6846f1b0d3096378932e84bf169c339839280130a2c2e78c250012097a658c251220d23b64768bd0995729a41518b0a993f14ec29b8c9989a2120a646d2690a6d0bf62bb82fc907f20fc6468a7099270a9c5794c8d85422392642c0b101560f0a63fc2351b3d31b6314844e82670264099400b865a002c1304c618dda257262dd1271bc130ce39d8c038ce61a925edc7370dee1c5c5e04bd3815e0a725e5c02f00c92ee63398498973f1cec8e34a858c764c924fcc4c11295207e33f89f8891309ac216c6bf06990bf6133886a84bb09747e4406987a638b424480871b7601a440f8cf905fa366c01c842c920311dc5dc481f87a6) (ReplayFast.packedGroup 6 0x2ed445f839d18e1295e2d787130a8e152c39086a51339076607d82d303b232c465d41d981f6076465783a7177925fe5e8811b22ad076616982af0e4a07742c4825304ea080c14d800f1976001465381d90e421bc434c865d064e15cc80040fb8e5225fc07d8bfd03f7000439281dd0396307c1298275175a0a045f5829b17de2f245f980e7051608cc06188c081f707ec3948005194e295c5be8bdf18ee0ddc07d8c1f05064bcc5da828104ea31ec60a8bd7185a30fc01c802500e242045c04b5d801e42525a8c0ef18f925fe3948c6b180203bc00047298e523122471c03508fa41ca394c1cb2256307c0ee8b5116ba2f54073872911c644ac60f82cb25ee2ecc061814f11551ca6609912b0b121ca4392871b03ba1c4c4bf85a90492080c00780130452402c8ce497f982618ac0e5912b183e07745a88b5d17aa039c0ec83090a8e1c842a6830505860064978897f11f62f0c65f4bd5982644ac2c483090e3607640e9872100660a0413b820318020d2c12482cb060a448c62c4b5d96a2304c8958589183e0c2438d81d903a61c841a782d505922fdc31588e3006609dc101834b04924642471cbad039607742a3854b1792039c06188e311be12ac4554b518396304c8958c1f000a329c0ee85470a9600d423e907316a20b245d98b5d01ce2f5406188dd11c6305e24f88de96bb0014653847d0a8e15245ae4b51806a411c0028ca708fa41cc0ee8725053a0c2439081d9060a2d4460f85470a92305c62c82e716ba072c0ee80e71b79304e0ec83090e42304c10283050e261a847734c13a25600146538c2705b20b3416b8beb25e6304c60b810103463df25f5c5890e4a07745f58c010492168413a82030536003c1144c27a256162439281dd184e4bcc12485a11822080c16a800f1916401c114512b824a0c2439081d9040a0c14389912aa5ef31641408bd4a5e716241248f66a5e3152c2a6921a858f1684163521b8b3e0e4a63ac43311f631d255fc30d157d464e1ce8bbca30316842e14bc3873a0e545e14bdf81de2df251ec39b0a96153464883a722fa2ef2208c41116c9128e2a3854b094628f24bfc5470a9a10ca002c4eb000a46048c9897f0e36151c2a58bdf12f9464e8c9836312ff00148c0854912fd464e8c080050a923d728c0c0050a8e2bc27aed21b13ad325e57a896706362a2a278caef09e22bda4becf5d12fa12dc59c4bdf8fa238f25a9c24b17a527a659d89f109e227a24bfd1930956261c278897e967713cc2858b5287930f242828b3a879327a427689e6800b2f7c2a3854d192e0f240024bdfa3022f7a96ec03900760aca651cca3196b466c62f4bdf8a9215347ab8cb507b62f7a52cc60b0a9a0dc452c503da07a247a954cf8b21392e1625984bb1301018e0088062882310442098b848c9346a464440ef8b124aa2005c6210b061b242e78649108a1e54077800aa4eb49d40a184969aab0f6c70247ef8ce61a823b2c15d1aa918760f680a5054a1cd42ff87ef0fce1d9441c80d5074e1872415d1330fa620aa35cc6b908aa3192966c5870cc5244e02689129fe31cd47f845a9840a16a42d0812485c30b8479752b78de218a46908f9a899f05740f384ce9ed3109c0f68f68a553094c7b35275892a322433b82c2855b0ab466052698d6a1bda92cc51116b1492638f87110d3d487628e855b038a05fa421c1e900ae210c95b521786c606ba907c5a10b0e1a5409a93310bc215f2855c5a32625005600a90aa9567005455951ff802a47fa84ec01521390bf600a82fc950b00545424579802a15e231dc0150c750fc600a83f09217005448551ef802a4da259bc015166d05be00a816e818f005406351eb802a4c2a8dbc0152659416600a9058a2e30054995501b802a406a881c015267d418600a9060950700545414161802a058287ec01524b12f6600a8bd89873005461c50fb802a43ea845c015211543ae00a90ea9f4700547d14f31802a3cc27c5c0151f15418e00a9062a0f7005483d5015802a40527e7c0151f9d21ae00a886a8dff005437f4f6f802a3dba436c01510d93d5600a8f54836300540d84f4d802a3d32783c0151e0d3bbe00a8eee9de300547784ee9802a3ba2011c015004515f600a857ca1370d4c797506d9e12122c9739332a06b18c4269845ea0630d740954ff3825e0d9230dc1d10c353cfe2b68f3e9e771cbc79d489d88de22725bac35f2061295660c8b748e4f1c9c52a43f98a960fe274fc6b51d3d3b9633b8ee49f8f091c9a04fc38cde4c6264dc1b719353d1600a8fc68473096411c4c318b4630c2336c1e70cd90c561a883149e7f15cc90e46d189fe1b4279dc2a51e893be60f18ff290df19e44374ee58ae647ba4e6c1e3139904fe2a1813e9d63143c96e4ea59f3e46da69ace3700d234d2746c0550199395639c90349aab13fc8564d538b6618726a5d0e9065134ce0f98cca9a6339542338d6e9a5f07c429581a8999319d41904be78232046c4e34a658c1648d251bc1a1141301f480844a3894628da484c6710b591e1e2cc8786915f22bc68583951a1d22be1ce83a31d2522762328eb0913711bc2318eb6913313e428885051741225e4848fc2912b0d5454d483f907e2822449c4e909c61ad429d48919616332446e488ba20625ca444c41f080e22ba443c5850bf1221600a864f0cae3e8a441c39f1c9d)) (q (ReplayFast.packedGroup 6 0x47ae2cf933aa38b1c8c0eb849aa3631aec1a6519b8e2e466a8d0d1710d39466e2f28d84a3271b048d851758b1e1a8a8adc16903be04141a64caf802e32ba0c1c1170305452e789892ca25707240ed80e6a21f1c2c8498992a1ab24bc42e50c580020e42861d07713d205ca855c1ef0351425638b833d060d42065be8852881b00d4206507b8e6e0c92786c6df1e1941de07180db03bd41066c28380a07f1c5c19e830284570dc414c829b008e08aa638c01718e140ae4be8b3ca0473cb4218500780020e32801c5731f31400639b88be9f0f13144994f6f93661f2c50d4f6b92861304526422b8b5208aa7adcf2524e92afe54a8abf12e13d662ea86bb0af931c60078c7096e32dc433d857c938f142c4e34b139a8a0e6c6a742b385662c1458484ab12d50ace15984b7094a2c4a798c967253a2bd278fd00f069a3c7635f857c92070dc45528f5a881f23dc207890299a33e1c0a98cd09e3310bc4574f178e423e62786c6eb0701334e7c38cd29e0f11cc2388ebc9e0b2a941c74ee19b12337c1cf8d7e9b0b19f433c857c9ab305bc2734d1b8c12181431d90d099cb177c1c04cdd9532253c2618aaa99af1a4434b8380997f19cc1c04cbb9a9e0e9c1cd8cd6996b17642be4caf803a052a374c10f1e891b7636e86e907010e667388d03073239b263dc15518f5124e0268492994f3ba48758088994739d41cd8e6c99233bc46214c8b95060d2a0d9c1b31a35320e8b8869e98fb33940a88d5898f7054c66e4c77a55e33ea449c8930a651de61028c1903be3bbc3bc4c758e6e1bda638c01923d531ae38b870d0d3d31a60ce819303bd317e0228ecf186d2d865b0832498b3052c0ef42bd857a15f2629d1710a8d313e370892e919f24bc2be48bd8202008a45bc6c70d9a37da452c8bd116e22a408e88a4916f046408d88b6917b22c446781171179032e065914a989746741608141182531267a686f484e30adc1388022987f02140ef4c2d84d61792270d1ef09c130ae2b8827298272204182859d0b7d07de0fb8c1298533bc424b4c278c7607ea4b6c96d095e129c4b8496d92da13045894c238e560b0a60ec5df078d137e26f861a982b47bc2734c138b9a0dd42c1861f1e3a3c5a608c16d181f05a40114493892641da603c585225930066fe8bfda56238125fbc31f210d2fce05a80ab08652dee1868b7a97df0edc35e937107fd09be137816d20552fae2c292f497bf1ce48114bd7891a134c26a838100023cf25eac3e51f912f26025804703bd2f0e08686351819228e77088a323512ef624c814302612ede01684a29767361c6c284691b192ec604181de96fb0f0c1e085df09c92d460ef90590945244e06f80d903ba077a000c00112252ac6000920e954b00048554a5780024ce251ec001221d283e000915a941b00048e2456f800215ba2bdc0010af5243e000890e841300041044a0b80024ae24fac001181d27be000931093d30004917496580024cda497c001266123d600092628ef300043bc40678002019a45fc00126791d460008c288cd30004334473f800245d2395c001207d1ca600088f48e4b000479847218002431238dc00120f51c4e00090408dff00047ac464780023c7a2a6c0011e31152e00086fe8a9300047b5454780023dba09ac001026912a60008f0689470004786446d80023c121c0c0010e55077e00081de864f000499b90d4856725c424f896c83f745c435041dd8002062c78641d98002244c1c74093a18627a2002c02b1f11000600280010a9615348be8c910126074e25384c112a1072e2b9856d0b8504960ae89f481f715cc33040938002151c2a5854d154a0e045584005a3260492000c093000a000452b872503ba094460f82752356308c14d90028127001452b80010e4a0774049827504a6162414d8203001e3ffc60e409394ae001404987130e4232bc34e8c230566091419382f103950016624820503ba1c9414e800514ae2f7c1198001069e07ec0a88bc303a6295c5ef8093000203ec13a8253126e24bc241828b233630aa002c1d3040a0774392829d0126000452b87130a8e152c39081d9000a094460f8275195e1a7423682350516283c50684a91415001652b8bdf012603ec0028ca70a8e152c2a48bb31ec249b2236ca5717be024c07d87130a961c842a48c2b17623d841288c1f090632bc34e82350945076652b800117be024c07d81d9196a120a0ecc005194e151c2a4896483a7024c65d8a5700020d3c5ef81fb01f611b465141cb81f60e7c5d94125947a32bc45f8c908127295c2a3854b147a32bc34c899c800303ec0028ca703b20004323919b18d1000607d8c5f0e36074c000834b03b232ec52b85470a9618ac2c787288003320c0ec8a5717be072c0e98277034e2d446578cbb196227bc0ee8a57039632c413b80e7177a0494657800123424b7439f809318951cfe0008177018622e2049c07306ea00a40fb8c4f01f21cfc3a8827918a60f4c0494b5183b2295c1298cbb14ae1a641944729a33a0b040098203063e26720ecc1d905b6320a0ecca5717be301a07dc729000a329c0ee85470a9a03ec16882cf16a207645fe847d0002307c036927118e92d466088b5116f907665da800081f71ca407d82d303b231ac6458cb1176e2ed45e1c3a7195d2ed634c8bad84a60ca20ecc1d914af295c6578729183e) (ReplayFast.packedGroup 6 0x46549e8802f23063fac7c48eef0ada0cea151c2a3142516de2db93c6a7db149485553eb8652171c7e0831d1c9d285e18b8a16a7d3349c6c583d31b014f9e1108908a7bb4f74545495d947a25728c5cce5077d137e26f936a8677039406e836f0cea462c9b3833b058a0cfc14351a58906121c5b684d123494cce76e862b258704240829333058128ce9618a310b6228ca9f2c4d508bd4f8e67283c4a76f35746f382d31ba135564ac8e3c9a5b34b46aa8e0098cb31941b24959a76e37ea185c317061625624c9d10321a1177e2ed85df0a920c8a385c70b13250a8e54b82a314a54f8639b869e914f229c49f53df8c56198a8bac02f1ec645d47f553dd862e259a64ccc99090d257632a895ca7b7198c9ecc77d125d33962ed8ce485770aec1834c1d983a30ec45f40cb8b9e032a9ebc1171ac54f567c8895ca43318ec92446478426257217bc57b05ee191a18ec31d1266486451453d39f863e2c9b152f7a5ee37f29e8cfc1005e3d8c3d752ad82024ab29e7c15d0f014f362f085dd19ad4ef69de8d60a7970c5c4b553c98a5e11fa550c36f0cea28f2466caa1119a109c54f44f38d2e13ca76cced91a75393e7278e58a74b17dc6414e4f8736393a593d291110d16de2db93a5164d4f1e9d28a26a78b1cdc6414fd187ca3f447f1504186de41029e1ceb527654ede9db8e04a7833f0c8ff53bfa46a0f0c1e086bd19ad4ef62338dfea7474e8c4f053bb9f3221a29dcc5391ec2120a9dbc3d31a594ed629381aea6c3099c9b053b183be0a444405399810e0a1a8daca27236a2c9a948c5710ad6170a7d9d3b5276126067d9929113012e165c29398a76b12cc25d8970995732ac50f53b39de6157c8634901893612540a18900930f261c2a453b1943e2af4188896a9e473c8c50e53ada75a381a9d7c58d0bea4d8e39b9362a75b11bc7004e198392069a6f2ce191bca1a146f353ab8ae6117a1fecbd907f94ea67c5829ca74f1c5c38c85aca74b16d42d88a28a74726c415189c2a6c308842be53379b0a406a5b7c57716dd44ce24384830a3a117a815c461266d25f6815897d168a12944c04efd90363bf489944f38d2228f431d44cf89e6133a005c2d10015424e35890929677142459d52b788ee4ada30ec4270c390bf62b582fc9e7f15dc79f51c78c664d825f7c60317dd09be059826e9fd3104c7f445a9840a16a23c0c1e30f01424e38b91c6969305945a4508f88c2424a7c2c2a71f093c1e1aa908e971314145c489f6857b05a415e4cb79e0e32da1eac3d51cad4e868bd8f60a73f120c243852508bd3dbe7b78a2e9e473c8c4b3418383c6060a8c5d18b25c54e469c88b24a73b25c454a831714494e6e80a90e4a7332cf4260897aa72f3ffc0078f62a72b3bbc1814eb7a3260d92599c035166511ae2358eb6a727307c07443d59ca60f5472d5391952a0d5c4ef538f961e0d5c4ec538d8a7614dc26a8482a717207c4ce53899e1e26729c3c21d20354e166c28304836b0d7c79981b4a7070c6c5865381873a393a1ebce5707ae34ea9bfc96509314df613a923692b7256c4c2537b84d20d329bccb89140a14344fb524d8b3e167492642bd857a0d2a9bbc10903bd4dd657a863d15ed3dbe7b78a34872b0e5472947878c421e1a9b9c62b265d268600e816d1341397e7248ddd047e33ea21ec0390b2a10f263fce5f18fe378261ec9df152a0d4456e4b898a1e144c5c449fd857e30f4160472d8dfa49a4299468d8e5a18f43464929925212bc4fe5291895e2d1215ec26b057a0d2244ac895150d2b8e9488ae2a6e33bc424c536f84ee3dcc997449d80c23ba4778872109394db60f58966a17b020c1394fbf9d7a3efc5d945058a9e42f42824baf89021c845d74987930e121a9b5c721141d141647c85030a0a27c2860c4c121814da63398fba94f729ec8df536781ca03740ef4b7196e20e029b2d17126454d8e8b891a10daa0e029b0c33d05814cc69988dfca6b302141e0534f879634329a6cc9f090d4d26497911ca6871c6437d4d4387b2350a682cd09073634121cac3951c9d16a660c85a8a67f310c99f5341954a431299fd1a921c20e2a324c649103d4cf615c8320835b06b40d7802d20b14cee0b784e2a67307340448eee9377141c4dd533788b621a299ac34b02d2308c1a352e386de3bbc01181df02120c1a679c16f26c13326664869c98b30e9c67945018dfe316227cc3c9169a2cf427c89ea879314041e449bb8a2626ea3d7d2e3072a1eba18ec801063a0c644ba431d863a2a6222ac67b0b590c7618e894a825f1154097533386da077a998c3951bf1280e55986f689db13b450143a59ca633f41d28e58a65b11b43908482a2cb459459f532ba4be008a993c3c31a8d1e1e1b98786a6334c646a1531b802e08926e2cc6b1b8a23d298cc3d31cdd4c4e934853aa62329ec40f4a51942a250c18d8a50930f40d4241414b8ce6052a4b1cab321a1256e4c389630372256a985d0eb1f494c0e4b38af509622bb297bc3a11c054bc654c894d09862a7a66cc15302aa3362669cd85060533466688cd28be707542f9829ca5bb2ac435052b99b0a0c1a957c67f1339478677783209e8719a47a1491da3c2247408e8944a53b161c36c89ee9e3b0d3435d8f1ca4eb057456d526d925e259424152638e763f92917c71f0e221a82907c6bb0d7e15e25e2cbc50a8d))) (q (q (ReplayFast.packedGroup 6 0xf261e484f509f12d869e98b60a5cb2a3c56b835113b145de92992e5172e0a9c8bb53059f3e3b3c4359305052d508601a91451999507e01a90728c631fac44a863108d550766c29418a83714bc90b5419a30e3df407e8306a82f08b418f8228a5733e4495c83248dd30a5c0e781d50dd12f8e0e781c7034d0aee5f182baa82b118c6ff4be997d2455a985c12702524c2aa09d2fb0699333614c886b052e1c7c38c8f45020233329e4cd1b25b33d1414d50b1a8162e1a715d11f02623bbc0808306857721ac14b81d505763d12571cf33235e4f2400349d5873a38aa0ccc19913aa0e9c68749d583323aaa494c2f305ea473c30d81de89e713cc858492597d622ba44ac89515c62752253c9290982129c4924225a352089496c804707fd225644a89d4a8233b7c7928480a81f28f49688380a81b2a2c4eb835115a5290615c8a40a4cb4b44506487d8e1e21f28bfd265085d3f367e6917e88ab0e1422a49518b5247fa250c4a1097625421d1d2c3093106661d183a11a29063e0cc818f03bd502e40f94051e1d447e008911ea81316745064b25a2f62c92a03c0891de14c268508eeb0c66415a8e7c1df06863aea865ceef060d3af635a91ce9ae335c47394eb1857e295c1608fbf07de1df2527c019188122768658a4e8a232274288850f146922764de850d1365226e44d889c9a434c24587485b90b62a5227cc3c91d6213e2318d17b227618c244ec89d1d7918c61a383450c62348227ac4f909ea143c5004b89940a13dc50048f9971223e2a02d13b22f63cca6cac10b1b29500e04680d09bc33784160877d14ad37861a59335039e1df46f052c38e2e1c7c3918b7091a74b0c16148cd853e1d847664503919a140c4694341810e0d04139540194a629cc18d8946a683345c1ed8cd49f7b3b047de8d889d33346474c839f1d8147368f784e89cdf2a3c55e830f1619384e1e58e6e83b7073c0ed93409c1726c404688c29bb714148e68b589b73376c7058db91c260b241bd47dd81861f726bed16b1d9535a66ee8cfb018634e2165c2cb05b20b346b442cb859635f2714c01922310b2e1658e28a6ef3d3437b4bb18002077c0ec80b5004501fe03f8bb08e271c4c9bb538f820227d25f8c38b071a15c45f84e6b99aa0e9c6a7425f84be1a9225cc4bb09722612733c671271d02e605c83909ccb399c73586cb1cc94ffe6fb8df50d8e37c29e1cce51e7101460a3805099d7339c1458ceaa407021c9e1501183424042028c0b900a1165690188b883ef16540fb48839cb2220c67e53fd85a6387a99cc30105fe36140ea85d726714fbe0ea93389acf0b4416d8d669cb74fbc72d53fb8e2e16b28b2c127031600040114b57942628641a98a2a896b45945ab84b7096a26129fccaf127ef130c4b353f58ca219642be53f3813e026480d53f19cb20e9c67e53ef9cae0f3c72849e993d202829f6ce5b1cae0f6c69d53eb86fa0c2a9bfc881061547ae05091c2966f47ac2be8b3726fd4f964b28456a7034e0467e529380fa09b42f2503d80663d8a222c12721150c46222848286170c2c1884ae1953212d425e8952942f396c9498e529423497450884c315c1284681e89769307006450b4311862228424bcc983115b22b420989789f0733647c153d1a2661df419353c789223c5a621cecf188537867df82c29a170e9c6854d3d89260ffa062c0c51a7a37829e0c6690af9310e8df838b1886169c182429f8c160a7a9c7c67307210a7e05d829ea6ef40dc2be468187022a9434052e9802e00649748000942f005c0b98bc88c97361418045e18bba178409a464588da3b2a2b1c64b0ac61912188ca1712650c2e185894b062229fa975c6950d1e151c49792cc99db016c676529f898228928f3c10906953aee7df82c491a30b0c7928e3087af0f5c7294503883e106c46844ed9132140c2764d4da53e2bda570c9e315c20d5459547eba71e2a3a311c7eb08e2188a632d0f118c92c964ec8b0f06aa2b5a42dcadd06a62c923abc85b0eae3aec1ec8d4c91ef101c20f88f6a08323642098ae89f6728f44434eb19d6227da58bcb1700453e2608e811b1241383e7078a8a9e3f4f042d193629c1f2bdc1ab89d69ae335c46a6817b1a4d35c60be81771b0d244e37086d520810e56305927e86773bcc7814313867601ac8f380e1008a01041ca836f0dfe0c4c98a912112d91bfe88583958676479c020806b0056244c1ca43138b8e0c4c1cb4395a7d60cec03580e1224201ac9f58f1f1c1e072c19d91e7008a010498a809d01be1bfc06c80e100563e24975937711020e547d993310b0e35c29bbc06b27d6383c0e5833b23ce0114020931501be1bfc975869905664cc624393e50905383e19d91e7008a383c0354f1f80d60cec8f3804501c24cc2707c0e10f5d35c61fe93a9274645d41518a17022e102c6b84def82de13a26ebc1691e3d36d68f784e4833737bc7088dd71b6a002c7074191833606440ef50a586de3efc852519b8e3e466a7ebc5691fad4b1e6af8df705a6374a8bac933258e25ca7dfc10526ed11d623681308677307c23a917508ea01ac19d83209767346c5e94475863a0ca47e08e4e88d73efc5d9847508d521b636a85a910d9281e39d87390cbd1ea639d8a068e2b0ca4190873b0cea1a72154c7a905511a7e39187150d3d460e0b393ec9fd7045c336433ba5d6) (ReplayFast.packedGroup 6 0x45c47dd4ac5861a2b12502d1e7231d280600e82bd04e513be27884ef163d26ee4dd925d1379024e59d809313d6281427d8a00981f0d145f68c0ea533141c28989caa52b37946ae8a98a4bb142452651e7824e152a861c8331c9935f60d08d7c883b17d462943fda4ba1074951408181020ff24eec9df09de277256cc9db06a22b62768c2b71da1415e9f7888092a3194436a86e112a13e060368630956f36bc1a9830d156d2d662fa86e7274910f6119843c83bb07440ee4009846a00221f8c99b07e12cee59d8b589b8b18249f346078e724a52097c16b025d115630384548683178c1a0413d8e6a04f2625c62b1895329e07190c2971301846534a7983ca3e02501c28126dd10f6309843c8d3f1a7c6e249fb8dca4a720eec1c303b9210e212884289db1cdc501441193f613b45c4440f94f210442074f599eb2415a213c1cd03aa501a0bdc17902fa05ec6924411884e10426b6c129024e008a69cc2c323ce0b020bccd6d1c8e05e469c433ba7de0c0a14fc33b053d337616182c102123e52570cae119b93d167a292819f160a6a928c2a511ad152e1028c190a953b1e38792c29cc73b1c73152398a124a62908c12b003a4e52763c6890d163b1a7a1cf590695357e9b88ef11e8535766af8d5ca38302344e142cb8596494217fc30105fe1c3c94b4de785860af41604dd19bba379c1688dd09acb08741824d5f9abe359416a8df69abf0b5c16c8d5ea08347046ba4d5d9bba379c16d8d5c9d9b3efc15f4b59a4722d625b9d04115e5245e90889d6915b4b8c94089e49113222445641db838e076a0b1c163011108963b08ecd044923f647e841f08122dca47ec917080e23f2971c4fd0a262c7a768ced100454a0627d89dc972f2e5c594526fa7120c92932c217287946f610b908a9be737cc1cd8dea84af095c1894c41802630342b98c40a313207c9135185912a328a8b2cb5d214d42fe00991bca08b0994774433d85ea0cf41c0503986da0afa0b7c16f2399401e132943e9e7b011479e4f438e1e0e8a487c35d1e65069e48781a68dff094437f43f1a2d60fc213fc27f0626094413f4d7184960c4a39fc0451b8109fe13f8df91ae209fc95944f39816401a13fc4f304fe4a0227cd427112909fe13f84f901221cfa27cc28504fe13e4349869b09e6161465f912b04a64b245e98a0d1fca49dc07791751e8612dc65541d383a62a526b8c25317d513e6279827f0b0a32fc2e385bf0b3e167427c80970136038c06d9045064913e692185850b7e16748958a0d09f21c4e39c8fe489f316142df859d21ca167c869427f85060a1413f84f3225640bc2c6827909f235c439d91070bf2499c51e87130ce6488c44a930b0943128425784bb1a422a9a250c96b1b5e12826b8c4f904f21634279902f0bf210ac81b80b11f4a511227cc58d09e644ac13f84f903e6332c0738d71207214b62968ed6a07301b478fcbe51dc135c62fa8f1e89f3163413f85f522e213cc13c8b61225610ac0588fa509f246242b082a324ee4e8c8ba8509022e35c49328ee089f313cc13f827916c213e42154b61815e3e7c8cf427f850609fa508c7ad227d09fe142832904fe2d8422884f3205e488c1928a111912489c98588950b1a40ae13c90389423488c279902f225609e42c69107142207cc21481d894231cf4817910708561c4c0588fa514212d8614284f310c640bca198b611422488a5b0d00d04c640a213fc27f09e60c94644926f1a66489a13fc283065209e42fa827f25a2488c04882850bea17dc27983251b0a244c5068d8521ca40bc7ca853d048a5074a1b8307281640ac972427f8bea17dc27980af260a09fc8cf8b61213137e6678839d1bf132fe126918089e70a0c27949258ab6071498a4749903e4cfa279c4f30e92094c492474989e632fc59384f3197e171c34984350e7616142e192c917d642fc2178091141a156c0e383ff28721d2265fc25309e52b3e23f8acf08bd13ce0cc84f3197e20fc9594cbf89e645948c292b325c632fc8748bd10976455a7cecf9d11d14616279842f256632fc27cc09109f24eba65fc4f31b3a4aca3d6cf9f230913ce0cc91650f5a32fc1b884f30e294c3e98780b701760e3265fc3710bee17d49e947ada2ca511ca21837116de10bc7cf90990c1602ec13f8263042a3e8c66787990f5a0c9439d8cbea88f4594a219447085d403e435900f287d511e7cf8263288b2254911544386e217dc2fa8739085e426430580bb04323e8c7a68c4f0df22dc428f87aca30b4c14767856923094b8e95985952445459621a8198a17f1ce45ef86b5039219a2822d0fd25c52e860ca916496b32d6427e8ba08c6f036c85f447988f218da819d32d21853d0e2439033208a3d0aa20c6d50dc227ba567cacf090d348e69190c6889b21ac226943f9e8a0a5aa1ec293211550ee98291a888af115c434539fa65a4e7aa1cc011040550de243847f1fcf040c7be4595a24e3f9c2ca54359852489a8d0c73b234150ce0f992da823f3e7c7f7829b085e071c08f44699bfe381c2348e00a86307c40d5542f9f3e3bcc76653d3a7a60ca2985d02f261640b2a16c2190526314a222c129088950ae04c9429813e008aa13c0310d4e001c07f834489e72dbc88384f30c8d5096353918f01fa03fc83b5423a7b219825b0c20518322d8227cc99308a113d64968f0f227d)) (q (ReplayFast.packedGroup 6 0x2e2c077800701d209fc00390e5205e2e2c0ee8245006a07fc33c806d20e607bc605810f064919e69858f7d230e1e3c33c9319198d19e614381032616480c21d90e5205e10ac1929099060e207c615867927f51e3e143918721ca0c94870941d0f1e09aca2241dd97160774036832506ba454488f8245166646220eec00721ca40bc5c581dd19d209148c38c5899d31d4493880ab1ad907760038b8b048a07fc0ee4cc7a8320c920eed02f21ca07cc0ef80ab015a35b48c38275286e14743ed8325012b466c18340079716027404a824503ba00c40038c59a7160c920eecfcb064a1c3ca0c4095971600c406d80e3284a07740ef809518b11e3e39c93768553463414582a90f1d316677783249717094c06b4b3f967e13144bd4b0183e602c421480ec956b4334580899c8e171c2c1b245a39fea168c7a441eb83d6252a520c2f111a517ae704839b18b10c463398bc0821f4c4491340d7821e0a1418880d71716043c04e82770bd641e45208895258129068bd834b0e1a121c7e585368bd74af413b907921c6091404e85ea8c23121c6348ef1273d0c46959810f01b6366413b8097013a184406b8b8b00660914520889522f62ad4243842901c6036c2a9932d1eba0c449928ef1064a114483b881f0cfe473c30d4ab5a2f602749534a419716488a308c10f012e035c5c58033148218445ed83249483043c13b80d717161bf429482451f2a1adc0b48c75202a0c94520933100a3014421546118dfa14bc29180e301b63bbc81940d79716043c55a8cc720f2035c37e82771f021842663cab51716043c663809d04ee14e48bd88950c2337a4308910f1af5331e5c58ab5021e0274838931319231cdc8664ab59716043c64886fd048a027413b86311bd202f455a4c91821e2e2c648809d04ee14e48bd944499232e2ca23810f01c6036c019824503fe025c66384290e721bdc9d2871725f61ac435b8c91064a3aec1834cc7821e09dc04e824517164c4c39b90b106492e2e140810f84fe043a4d1c6cb116e386a4c2ce150d92385a0fbce871d1636947448e7d03ee3a1219ec3490e2e4bec4d141f78c2607da087c10f090e043c19e930b048a07fc1438c9f130a474c5c58e0f244526161438985193f3264779498589064c2c4c2853708862e2c4c04985890603a4a238b8b15e234142158981038e0ffc22a848d097e13042a389849717510c477894a867b0a0c087902f067a07bc6978d0491df33540a893e88f630e6c67444f3851600f43d8433d821e43948178245067a07cc8e980e706ca02ac05681ff03fa09d401192ad198e375c9be84f3274d0cf60878483205e0cf418f92fb1e4a4df4991844d8ce625b219ec10f0906121c872902f048a0c944778b8b06ca07fc0fe8275212a11341a682f5067a114464f91671aa92e2e24390e517164abc7864b8b8e3e06d4183410f84fe043a385d4130649043e817810f205a42ac7d280e903fe07f413a90eb0e164bec8688b8b234214843ed85e4971707bc682470b848a5122087c27f021e512c074902f03fe1c2c0f98429234215c40ec8b8a8e174bec63a853b196e1fac911410f848a512c18f90d117a609fc86892fb01d2439481780bd03fe07f413a944d03e610a439d91a101ce45fc34e85710aee17948758673245a44343ed8869021e2f7c758832b23763b84587870b0bd23fcaa26d2fb21ca40bca26937d1e4a2ee4159544d978219cc159544ba19a07cc073824503fa43aca24d2271dfe0c92989d3130a652c9e2e392910b0a4b245939171141917162e2911ca88f1c4438c86f6a88721c489582db27d150f631e8b0c9a6b21c469a93e8a5f3184497c52cd8d6e1ce437b4e2d9c5a1a8a898d2cd0dae04d274bcf8b19ad383655283909b97207c87083929aa3311488e4c2b8abe30ac8e648ef8dd61cf22f5c0bd0c2e49cc55a43739b560dcc01d8d510bd6184c6a788ef1b91354601d83731aa2372c477c02511dd36ae74a91311d2d36661228277052d31fe63f8dab1c1a08dc6cc4b598dda2d627e9c6b718e932ee1c68fd307152e2e77092231d3232ec0bb82db138928ee5c58a3a8d031b543708680a80f1b8c36b861aa533013c011520ba47e482a71fc57f0b063b0207dc56901f5368e987942e9a6f38fca038d36956b39dc73a8d031b4610f46e14a9f8332446445749c7938e4a6455a49c79546271c54f54398aa61cf2a05c4d926b1501e1e98ea0a7f714dc56753d1a6464c663878717209e11f437b512ba63239da279d12b205e13ca7f9ccbb1dc200a43b68cbb019606ca7aed3d10905261e34c89869a0b34140744e7ba1e23fca55ac9cf0a122ad2704ccf7073a3822682d23301cd1e1e07b878693bb34141d3839d1cf5153e2a78f5d0a1227729f3d01501cd37667038db31baa002c7024db79be2385c70a8dd9001636da9e9c1a1231d39e673c8e2505a635ea69ac2d31a694ebe13b82989a87350c73b44dd89ba0f029d2c6f727f64dda9a7d34f1a2d4dbe0a287fea67f4cfc73a5293a52609b4143533f9d8238d46e4800b1d7d335668b8d0d07a6335281cc01d088e4dc27adcc891eb513c610a909889df13c428384ee984740e461144e396fa138a0c6c18d0255240e481829ca60b3cb43888444a5c73ddc1b24d57884e4c5268ecd1d1aae030c70852c39fda01b294ec031026149760e68f9a9677) (q (ReplayFast.packedGroup 6 0x6bc7dd83f708f6126471e43f7970e12641d2c03522250cbe059804303560d8c7f6852f065e3eec33983a512f90cbe08786e30a4e14bc05980431fda2e1c25a92ed2386427c1fc9066821f02cc02181ab06c63fb497f86fd1e6a006c9f08b8715c212d408783a5013e02640d093711e4a0b2c174cd6724aa35e2087c3f7170d02ce02181ab06c610147bf8737003e0d8c2028f7f0c9a194c43685710d66379c85d873700861bec275830b01664c047f68abf15821cd46a0853f0356208c1438be1122610042e0912b12b225fc164810f150e294c53f855106ce0cbc2ff82e9104925fe69b86131c6d244e6a385c0904713ac2b8808b013a027c04c8193033a190c2e0891325ee190c5608abf1efe0c2c3ed8c030ef209640298823182e2372489cc0108622f6443ec2770bc921b602184051efe194c1b19301035621b2059c64d0ca63e8c05983631f164c0439b8d410356122c3e6886d83623eea3e6c6b3203d10160218363080a14bc97f8659209e195418e89a90f9a08747a686fb10da027c04c91e7272a46e4011486d86c6010c297904f28363b6c09483031da22b8a3e6d3f31db60c122bdc67527e63b6c440440583563ff47f690cc87ff25ac9c18a8e874b470c5f08286872f1e543e6404383560d8c7f6827f074a0ffc021843503de027402f81ad0a5e2d648664043880a0ffc1d281ab0bea17dc0fe8f1104fe019401f804500864cdc13c905d248e190c1cb44059fda0ffc20283a5035609fc2fa8363013a058480e805f1f1e14f481680ab18c22d6445e8e631c411016200840b204e23c21ffc313074b0a147f683ff086a23c40d5827f0bee09e41d2857b18fe10147b392168af750ec61043a584f209fc2fa85f704b215ec1d292bd184243dc3d690411b4115ee39b886d278910167f681ab04fe14bc5ac8a4a87ff3fb40f7809d1a0907267c591ca835721f41ff83630356072437e857b03420274391801b288e4bfc7f6824904a609dc9f982991efe244c43f8d5d12fe10146bb91569227140c62d487d86c606ac0e486fd0af602747c9457b86c60ffc0d581c90af61c8e39b85bb0b7a4dda30dcc1f24e115ee1ff83630356072437e8fed0af63e4c2c482550b7e167c45745c5a1960c921b7c97f224d07262c381ab07fe0d8c7f681c90e6e16ec34c868f1a3a3d3437d836f013a06747c988f10492095417e93f30b8a19543268135220630c4457436f83921cdc0d583630b0e0ffc2dd8f4d0df634747f6857b1f2623c434c82870bc2099c1b785c598e6190c626457b83de1c8a0e4c5870b7e167c2ce83631fda07242bd8edb21a515ee2978d5083933fb404c809f0b0e49342df41ab87fe0d8c7f685f70bea171437686e10daa21f421a88f104fe34748b4924313de16742bd89130c3607241b68c1918e606ac8d78c4d18c60b9c6de4d1d8c9a15e243ec09d183e3b5c93845c59fda17140f7809d0e47307c68245c587fe07f47f6836311e210d42fb83ff04fe0a142e2824904aa09e47298e7105ae0b547088dcf1b5a34746c8828b199a23222e2c3630bee0ffc7f68435050a092412a82790b8a0a5c6668be28b8b449c965401b8e1e006a1ffd03d0b120ffc1b1852f0b8e195497f887d04fe43ba1ffcc1f1eca3d8c00885c525ea0ffa2e2c3630b8a074470c45c58b8a1a3c1b181af0dae1b8c37683810cd24b5c55943ff86c6171c39b83ff0e2e1c7c3918671083a1bda1ffc36317c64ed47f687370d4209fc885944727c60ffc21588ae9d0f1b8c36b892f2781115e8e88456971723645338af515e62e2c4b348cf81f6163c4674e858dfa1bec07d858f1e9936066c58d87079e3602033c32521fa0ca2015c02b01c2019a73ec6f51cfa1acc35885789cfb31ac37a4d3d83aa34f271fd3c703bd332671f800719920ca271fc36f22120c9270ac6a3219924a649488d2949f15b42b48a4f18191a1e35186869c133c9487890a89baf489c8fd881e829722fc0a54dab834219126d2c495238a35541c04d45a37633541ce8e9107a635126aac4d326d533a63398381166e29da2acc42f0ab131661d5875b0fce3fa2615c24f2131302e33a9088971702942ff82a510852cce02f8312922f0c4c07448ad83425092423cfed225d15be236818d0add20be180862b0af91ec69ee8a1c84c3173c1304599a7d60c72154d36d15e100f62cc803d05511e3e4b384af15d913ce2cc84f28e933ab474d83cf1d511c2e7718e568dd71c449a146798b0a314c8b4464391da449a296c51d088648742ad871723ad12861c082f514ad10361698fb886e749b4899433d870a126a15ed42f26360f120f5c8ad122d06060f2808d030106ce8d48748800f09fc5c580ef000d067e0cf9424800f001c0cc40f1a5f64c72003c0f103de02746828b8b01e2027481790e519d249c4003831f26ae06cc122852d081a0cf42509222836703c40038b8b0346439a078cb8b000e50940f580f1048a0a1c8c392031efa01b497d93d1191a50da078c1eb000e2e2ca12902f00da11845ae831f0d0609140ff8f7d230e09d40788e3325f650dc38586eb0d8a4d9470685cb13024acc0d98e6b1d321db471f80690c42190c42288470f2a20bc5c08dab06e61ec20f5c00717165094817806d063e07cc39d8ccb0d3a4bec338866f1dd607fc7be937d057a51120eec70f2121043e0f58a94800f) (ReplayFast.packedGroup 6 0x256099812701de094404a84ab2565025604a8133024e094412280ef03fe09dc14282811b323e7ca10829920b6071c80886eb0cbe4c342188198812b04cc093824503fe09dc1428281006206c42558d991f3e508415d886b0532416c20781cf08fa3b7c3278f37187602520d8c133024e09440c5c0ef2565049e8c7818b024e022c0598a8b1536294c54b88cb129607a479d418b816606c414080310e1602640ca818b03420fec04883d520a22e8438d8df887ab00c4142907307aa0b246ea41b18e1606c413b82811a9a0de42a58a028e170fec274c2811bd106c61fd8285050206c46ee8df51bee13a46e982cd231e068437e8df1116e2a6a366cc0f06f22d72274c13303fe09dc140803110e613a4080813300624284162886f0d97026421d41b1806206c483981b1050a0a042a592ff230d152e08081330062152c85082c5112a0264437454b826607fc13b8281006213a68c3818b01324c248f39037266d06c613b828103620de4a1341b185020a1413b83fb1bbe34dc0d8846109d222540d08db715361b343658e1a89d334dc98c92ff0dfa28247ed90ef222e36e20d8c28107f634dc54783fb036222540d093ac83630a141408d7d0df9049e1408277024e103c8c7412784ee3e7c14483fb026607fc117828100621c2c66682fd10d60a64a1f905b0c5206c42b9801901fe13a41e381271b6237b46cb881b0f2e1e348bc8deb26e249fa093c70b04ee04cc0ff803110d615cc807828505021f342a5889504ee00c409981ff199a049c0d0905b05fa3e7ca1f80ff10d615cc31484e9078e0a5c0e382990e220fec1428af722be30023e6c031199a0a6482d865f20221baa385c13307f6092412392b28a9702447a68cfb09da28dc27cc6050f9913a68f784e9146e13921fdc13304ee12ac8438f9f050a0a0401883fb231e06840c5809918c602cc57b8a9b081e444c1ea8b7d10ce2b146d7440f832a068401891e720a250fa1eac099032a062c0d080910062444c1ea847487f712ac1fd918f024f00c488a82771f3e0a140d0818b01322df42078e5b024e479c27c4127a87e049c27cc70b15d5103e0998277210e1b147bf840f1f5609548cc8298881f04cc13b90871efe06847cf840f04b21a543d6917f115d103e0998277210e3dfc0ca8031222a3e7c0488205208e08648f3854b08ea4cbc14a8a550e7638c42188ea50f5d0fee362813304ee12ac8438f9f03fe0a141408031199a092410b840f09f206840c580992612318c8f38d1d22262adc5be933b151a2a3c2e08a87152614341d583fa881f421c7cf918f03423474560819b885e4be2099cfdf04ee0a14140935f0ada04cc775918f0342318c37e8321061634745cb8dd1168e2a22099cfdf04ee0a1414080310336103c18e889b140a04cc8f391872421281604880310e2e006c17d8347231e06840c581950132479c68e8475222639041ea8d4d1545226e207831d033609dc44d871f053212ac6ef489ba7e65062207c19b1eca3f7c3514133806241cc09993948337066c502819b065219d413b8281006250640d0819520a2352ca1f84ab05ef10d44788dfc83370ca433a935f0ada15ac2b48fdf04ee0a141408091006241cc036929d222604cc8a88e2b0342062c0ca837901fa2b0c37e8f9f09c61b0c17b873b1136103c2188891033534de6e88d2b85920b5c71c44ab895634ac41f810104ee0a0404880311efa41cc04c930917420c7c7ad8d9e9a5712ac080912704ee0a141408f7d01660684984854b0af648c482086fd1a3a3e7267dd04f0dd6151a476c9e120fe22e2255c4ab231d02567be832501fa0252255c83f05020a149e984ab11da091404c8bd119f60c948738b431a5612dc8ab4d2ba1ce2d0c0ea809100622e8498a8d2a99f720fc40f8f0091db075404c818b224e00c40598f9d1a6e44546a088ed07ab396c1ea83e916f912ae13b828106f202640ca818b27a6449c1428091006211b40ef80230e36051402681470c862c5425580b31f3a350467d922506a6350c46b4cfb99f60e747214d438bd20a9492b8e4a9a8323648a38af289572f4403390e709562d0a69bcd1d11db23b409190409a3b39947268e470d8e392a684c26505261c7c0fe901a9987432c183809b21c932be2c5944098ff07cc6aa8fe498e73d6c22d4c6382ca4c241a24c5ba61e2e8a0c6c0ff031924a6003832883af0e8c0eb8b708e573efc162872b182240a2395c72b125131368cc9362987f040481890a0962f3efc61f8b171d7530fe7df82f9187e008a60bcc111f29300e6a18e7097c332bc03f4b878e1e0bd46114b5588861474878484da0ca213211ece5f047a08ec6844ae38e6e1cb2570d1cd039e0a7480b90bc94ff17cc87f4a4ba7de466c182473f81c21cfa50bc67527c125fe16a9124922724b47898a1090db09249cb482584a63d8a411c4d11de5149e1288006896b34641d38ec0888f26c41ab8a12880b2dc470643f78d5a0d547ba432fa7c600745074239848a0ca2087ccc3078902ce7f6832f013a10d40d583f726d20cbc04c809f021e02cc02183631fda101482783d521b24dc425a844716aa008c94c8e61008a08e2202cfed0a5e149c25a906f1e72285a1fbc04306c63fb41fb904f0a5e0aca1fcc3e51c9d0fde0d58fed1f762672197c10f0166010c0d583631fda0cbc82793ed1db6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cec7f284eb12ce2a2c8748a551c1e275c577811703c6057436887810c722ae418f90ec8af7024433485a904b1132e1f28bf0865b188444a42fba4a64a8c20f940c846b08bc18992b3046a08fc1198da8846b4acc68a823519cd0b9e1348022855b0914527820281f302442c38c610dda499c88385d5026a45a2065cdfd1346394c065827704ea3524738897f1a1e03a406180f91c5e0b2446540f99fbe00d42c7862b235a26fc76f40cb9fbe08bc6e380f905f639c414082831a923ab41738d0f1ebe030c3d382ad1b4e0a249798eab073e3a4c02785ab227e0cb431591ad11c60cac3ab80ca865b3c4c1c842e784aa2ea475587d91b4d03e66e38e531fbe08bc1968e7105020a0c6a48ead0c2e411c12a8da71a1e00e414580f905ca0b9c76f8e2e865b371c7298035069e132c717832d05921b3454344cb9fbe00d42c7862b1dbe04044718f450996005c4d4821b266e19d442e85f5209d132e47181011dbe18ac8d68fdf006a163c6088c17206e48c40bc857b230d0bee7ef80350b1e0d3c4d189950c5646b476f810111c63aa44df8dc71e8a45ec6628ea7012229c458d828b1b4e132c17d821d04363a6c2be8ed119c926fe830821b0f19268e0778cb10331265671789c11ca525fe6fe82791fbe095412886171ca625fc4e08e2e92ff2ea47ef8251006a163c31591ad0f1a3b7a483ce6d073a340a3cac1cb0f174ea441f40098f2a1e2c00449058afa09cc35d8a0091d7427c1f3851f085521360578263052e418c10a809b062640ba3cec0af04c60a6c38c85968f2f098c807478d84d609a499b474f86be4b32399caeb161e17a45854727920e24142f488ea8c43098c1a281cf1099165e131826f069605a40fe8611004505b6048816d112a0d3c2cb87110e3e3ecc143416d912a0d3c81e803301221c642cb834b02da05a40e183470e221c7c01186111bc2094c4d44611842e50fa2cbc26304d64b822a5c69924d513d6019882501b2036c0cc440da81a37a20d8cd3703610e5e4d19201123d03e607c8cc086f71a842df43758dae1b8c2d4435b8cd21a921acc27f0e6e006c391869c865f19845ad8cd686474414009919c856b4d7c143420d856a094468b820d074e3afa15ac20d1d7e0c4c130c3a71a2d08462c482530d320842106c2530b12307c10642119fb21c9c1918e86841b170c2cf91ba82271b24089408f8186023a0fcc3e51e8d0486129905e82270cb40894115833a01f4268913709ea1f6c2bb861082270d6c20640f782a233ba005c00b01ae3a8a07acdd91bd103ce268909f065d03266c9823f19c5030639a815b1fd5018e9118e9905b63b8201bc7331aa500ae2be8f4d147a1bea013c02704c100360068ea1079e3ae2006cea107a60f2c6a78eab001a22b46c4400d9d420f4c6a783cb1d560a0473a85e7006e09dc6e4800d1cb20b54015858f00c61b140608e3506f63acc31484770cc503062c780330c5648c41018f7b0a9646648b88e031a724224893406384ee3724031832b065a38d48ce916b01662a6a031ce3b072e0d62015cea107a6353c1e58eab050239d401b800d1cb20b547608e590d46445a013c32b1e650036048800d1a2a0944031928703260674015400d861209dc6e4807503f200cc6568ca906ea009c0a88113171e44146d4822f0072380c4ca828b0f3a1e5c3a7800d0f1a017407980f501ee084410680c1019207042cb90b2822739d413b8dc91d82035c71a8e0302423acc5e18f251b520b9401c8233132a0a2c07ccefb0419035e16d80f70c420ad201bc3d31a9e0f2c755828100660dd405e80e101b63454701802704ee025c04e8dc903f201d401b80d7171e44146d48297045e00e44ca828b0f3a1d3c006805d022604544df40d79cea25fc72c403781c2345401380db01c639d401985e71d821b2416d803701ae449472c40d78066036c07180910e42008c73a8ec105b6038468a811101ae11cc0a8933f040650145278b8712ae3c94991936e806f3b046e481f9022239d404885e71f7a3acc99f80f91e2a3efc42280370045048607c82db02423c52634ce311e35137e2a986e30a7507460e884de915b0244456436d86da456a561c01320711c7638e8ac28e4b02443924a378e7228da5c3c71f170d319e38f8d3c8cf70c7c189433d8cf60cf205ac0b52641312e0b6937a89bb021426e4631974a4ae20f6c34f0c6104f60f6813c9877161c9754c198b0e312a5d0c03117410dc61b8942c84bf45cc12f4bcb86da4cd226fc1c309bd2d1e1b893b0958718cc8e74ab781225092369cd4d15150d8635b852f06c21f42092c50b0e6a057435581250c2a1b4a544c655263929560f9851d261928267f68a08946f1ad487c4a0983de027405982511a0928160b0902e901f26a401143e1814e05741d581810ee61f9c3fe83e10e06203a040c3c501020efa4d1c1e303ca22aa4c2c007064122de13f922e82f7111c51541799da615f410e82c282ef05ec0bc8d3f02ee35ca44dc0af275121ce0578fa2892f126424b85a7071d1f36579872f15ed1c6e23093ba8e172f2c12c454b9ef646642f244f5a26e13442bb87db08ba319c39044ab87ca3f8a207c28909e90fee2c292430b7e5024883404b9b5e252a023c2051832266c023804b18d105be008807d02dd0f569ff89a3130906c66e98df7059a3772099c5e51d8d) (ReplayFast.packedGroup 6 0x236209fc247019104064b3856111b2031408089d7022e04fc63882951c1e2dd4a064295a14e35ea09fc0c90ac21c7c09f81fd0c8904fe2b0860b12ce04044eb811711b2031402981e90b822ba455c8545014e0da409c90b502b605745698c7915dd040609f80b311b203144b380c90ac217f4016865b18e20a540c2844501fa040415486211c3a048c56982b11571196e06485610e3e1c648ef8ad30c8a2ae48508b7a8c8b08548438265203517f609f88d9018a259c2b08d7b02362bac2fe87110c12182c3028b732046391464b82d90c763a0a2fec56118e20e645788f51052a10d472242958192158464b8c0b0b8104fe05987cd019215843698af304c63bdc310826f23be3e7c8438c6317c63c9438b86a90e322ba42e08ab9013e0a642fe9371040a04fc57640c5824e03242b08295231e03140938295231e09d409380c90ac21914131940d1ad2325c2e086751a124222322c0c90ac203167cf90870b8210bc062429592ce049c4eb81170192158414a86451af650342cbc6b70b2d191614a812713ae0d3c1af8ad304ea10de4b38117019215847cf908715d217045e68ab8852b259c09389d7022e03242b08e0f052a35ec643836503fa09d480742958192158410a85c1024e383c6bd88d919b6030c1408d24824f03242b0812703ba085454585c11ade259c08d8aeb086e15844318295085e185613a8f9e886f03242b081dd042a218c14a88d90b820a040624295852a158406481dd042e049c798839983e214ac7d79051285206ba14ac56110c603240ee82150b822a2c10c8217024e02cc874829503fa092482c8615073210dc218461591f610de05d88850d450e662b08e4510fe1b4c31d8263206d0a562b080c903ba08542e081dd0ac2218c0648249050209d41418f9f0862031473088f283bb032414a856104b2426443181dc852b158406480b3190e07f43cb86d310c62a2c17e9099024e005c00c8eb5266e061415f92a9287e1c6413b8275035e0b2c3148295055243242178e80852b158406480b3190e07f43cb86d305fa005c99b8019057e049c545943f04ea0b2c05b8885192e31dc4ad41278ac202cc43180c9024e426412c8c8705fa07f43cb86d3052a09d41cc801922a206143888609184e47da1ccd173085e0e62154cc9705510a562b09099052e02dc0eed1731e31049e2b080c9086e085c05981fd0492447c45e81270c421b4c9114127812215840648863086e0a540fe818501fa444c10b9059223e22f4093824903fe086405987290506068c13a80bb16fa07742f2821318d619120eec57d0c2a07746418645992e23644198d008c2b024432f8625125e1cec24c897c852b024410b80b310c6182c14a904303fe07f404a911f24ce008c3948286886f03242b08217236e11146b691e70c16410c0b1906d23ea07fc7c543f792b62532154c65f218509ee00e9006830f4dd45454185a37a4272064c187030a03243418561192602bc18992ef24e228cc2e3827b1c92503413187ad110509ee649856103e60c4c057828101cd061e9fc80c8830b032434183288193324c0648c1f0ac202bc13d8af524e2275c57b82a90116026c04b861509d60fdc7a581f316021cec4b381e3086e2e74569900d02da259c0f18187030a2a740ae8a5515dd10de04887730ffa12bc57686731de24dc424d843717ae270230acaf524c60fde0648c1f0ac202bc93889d712ce078c57982a9011609ec57b87cd05122bc427b861515a647e41fb461592ce1584806860b0816273454542a984f62bdc0648c1f0ac202bc93889d70f9a0a249c99433205e10041548af109ee154440a87b5143a2bcc4b383f7201a098c38c860b069a05b49ee8a8b055e49e21fbc551102620dc7a788110f86503456986ad02b61dd41fb87cb1dda2e747938f791df233043cd911089ef430457843558ce605fa13dc0c925aa024464980c915ea15847f78bd304ce16842c48c5281932bd44b18c93062609ec49a83550cb6259c036853b09ee27ac4f3850517ce032227bc53b153a032447c850524b10d560488963192609ec49a82350626158405781f316021854a198ecf0c8a025c1aa9235052613dc490897b1dc113de2b0828900b63b843b68d0d1dfa132429c8a9d13da27c44f385b509ee347a49ac31310c6158232dcc930626158468d8fef015e402ca06827524450d561aa85608c2b324c1898561015e07cc0738d1b06ab09dc7f7427b99260c4c2b080af146a49c44d9861528662c0432d8d1b17663fbc8058ecf04f6286c1aa89dc8c2b324c49a8a2f0c2a2d6c25b8a2c8c2b28d41898561015e49c44d98a2f0a1628c43978fef2016096c50d8f6f0c2a45725adcd1b0ac1258e4b18af5192615845ba8313015e49c4a068bd31fde28745c38b5b0c9a194c9b0832096b715847f78b75015e49c4a068b5b170f09d411e4b5b8e6e33224b1caf50ac21814304896296370ea480b4a0182ea01b44bd8833140125ee0ba8a9d12f63e244a64a9d822e046454e4a018cbe36322b0c561122127062668aee9347131457a497f8e6e19544bf4995896e2baa4bfc0910ce64c943508c1f000d15862b086cd8d9a2bc2471c013056e4e52366c4c112cd15866a08b9f1a82259c3c785611a661e9a2b0cd410ce6299c57480a90a8a259c2b087cd0d9a1e9e25d8aea8da302449ed46cd95ee)) (q (ReplayFast.packedGroup 6 0x24449742e1812223d216ec0910ea10b460488668859f024439042bf81221522157c0910a8d0a560488f54826b024409a427b812212a2127c091094507de048846c83bf02441c041dd8122077a0bfc17f08864b7a0dcc4c1128d066e2608932830f14d431187eb120d05a62088f0b11322e0c2858b7e82bf047431f8d8c825f00748378661025e0f1a09fc3511af504ee0f49024824f3e2c7f740c9819238e416d8d6a81930b3c1688d8c80ab259c02a8a1c818b024439d92dd186502de48880b70ac2032484c80c50276259c21784c11d022bc2064c0c5016e0324126824f024d04ee057861a818b02dc0648561018a05a409d88d9015e2d4c938413b819220d457a8169151604fc55c856105522b4c15881dd0da62bcc4b38309018a2bdc09d922b05d62bb41029099053a0a6457481d504b647643e487ed07c60dfc98a413b819220d457a8169151604fc55c856105522b4c15881dd15ee1ab43698af305121efc3dd87ed0f8a426c2228332818b02dc062827f02be04ec57a415f83ba2bdc2b080b70e32477c56986ad018a0c243e686050c121c442fd813f1572259c54586d30f822bb45428aeb096e190408d8af105c24a84577413b83ba4fdc578815f0ac2032405b80c502761c648ef860b15e61b4c0cd415f8ac2032405b868315ee1c648ef8ad30d5a2bcc388834f1516061c0dc8ab9042a060c75a89671ff612c45778aed02be3cb45b58aeb055e42e43a6833483bb02dc7f68af1018a09fc1b181dd15ea4c044ca896683bb02dc7f693f8830b0d8c97f4183802209ea0b4c0c5016d04ee057825124e102de0b4829502d22ae405b81f70276060c3e680c90ac213c410a8bd30bf606143e28af506ce2bdc5748aed0d5a15143338826830b02dc2b080c9042a41d412d818303ee275c19b81dc830704ec4b380b7019215840c1821520ea098c57384b115c9060e09d896702d22b342588ac68277259c0b481f7016e03242b0818502762b4c1319075042a274c5668a811402130c0c18acb16aa2b2209dc13b13ad077615f8aa28277259c0b48ab902762a2a0b4c96713ae078c0fb813905ca0b7405b80c90ac21704545811703ba40340b4871f0e22182430287bf0ee2268c0ab80530f4e02440578885130a07020eeca8b15ee275c569836503ba15d418a81eb14aa13da18ac97b00da35ea176c28703fe17e20b4c263201a41d438c8205042e0bac157834d150605a480a902e85bb02dc0648561069e1e74a064185830a275a0fbc1f713ad02de4eb80b703ef1b140c2c185151502de04882dd11b22ae47078a8b016e0c244eb8967064a045c09c81f70e1a1c64176836515a6295c1588c57017d0bb638c85610d82402c0f58aef014615049e742dd93ae02dc064856112ce2a2c7078117042a0bf40ff82a91b0a0d94a0c8d7a857f06144f841f7830a0d5c36280c90ac202dc4b3827f022e0afc16e83651af601b48c78287048a099c691825303fe3df48d08103191a2d7c04981f685bb02dc06482a90ac10afe0488967022e061436280b706ae03242b0869919ae346c0368d7b06ca0aa612281ff03fa1e5a0c2c0c90ac22bdc0c2835f0b2d06160c28ad28527194c3268872830b2bdc0c28293052b04fc55c429392ce04ec2628acc827703242b08215022e325c09d88d920ea2f4c12d82650e3e0a4c1a8815b06621f1c3da82dc827703242b084f115d2151410a811706a20cac05f813702762bb433f91fc85270abc6618061219506160c2896703bb0ac408b8139109207741768af4830b0ac40648185016e259c08b830d03ba2454576897f0f4d077615883510f761ecc16e418592ce024415882e506a20cac2b08117027206140ee82930db2194c3268e96852702442b081e30612056c149898500a635c40ab90750ed2096c91e42938656236402b80bf17562fd485f82be83bb428413f8091019201b432a843b0e6e158474f848b09f207742dd85bd0af21a4c5e28f4d08f107762b080c9087601b432a87371d3e122c27c81ff26c906160648d7b00da19541ac413f8192158418f80b70203421c10a8d0917a503160488561016e02bc06480c524e24014955806102c24d9c305818502862602062c0c50ac202dc08080af24e2401430d842918be17047274101819207bc2b080af210e0854104904503b903160488561016e02bc0648f3124e2401404e8ef700be01840b09367018a421c1328eee818b3fb41fb856109762cfc9828d2e816f2a2c4b38561020204fc38c860b0552170405b826306ba0e5c4eb811715e6236455c8ae9018a0da409c8545014e014c0ab90b50ed205640ae87e7069a2bbc7f48f251635070635285bd184d02de579896711b207a42b0813f052a02dc1498205055217043058101069e0a2455c8ad315d20da409c84370562151405389d705d602cc3df87bb15ee1fb40e087c51fd2057c77e91d8816f158418a8297016e032412a870a862b09d408042a98ac2040415480c8827f04040648561027e0aa613a9086827f236415480b315ee04fc2e08101069e259c2b0828915e62ae456982b1062a081417587bf0f761fb43e291d91e5e111612d8efd1f3e3fa457443158ac2040413a8298855304fc2e08101069e259c4eb836511b2024408b8ab915a604e41588315017e2bd45fd8c550e6e4e3a09fc56104c60a6409f8295818a) (ReplayFast.packedGroup 6 0x326a04fccb908ca32849a887f1108a1a1c6598f1519020a04081404799721a1c6598583020615040d081a5180a320423986c905b6011c65088650881011e65c8103034a32040d08c050d0e32cc16d817504ee30d40898c5d013e026404e8193033a326c08a810d192a008c2e8804700021f7c60d8c8f0faa27da081cbdd0053326c2378103197227c42c185410a8614fc64a802919420ddc30f93510ff21fcc3a2879f0faa04b421583e5191e27dc60d81d71de622845c68c3517fe173c6608567051216442c98227049232b20ebc46f192a04b465c89f10052328421583e5191e0fa408193510fea20244f78ca50fe61f542a1853f09b20ee4236852303ae2de2236c5430a7e11b45a28b950bd22e42236cc8f19424d443f987d503af2ffc9a289f7183611b40ee82c71de232b4017839f177504b665c89f1020600a465093510fea20244f78ca508de325434381d7146e04b20ebc103005211bc64a85450a82150c0eb8b7716c60f944c78705169d075e4f88103197200a4650935108de32543ed87f5101227bc6528555090614ac3a88f7c825b15142a1851d0a4204b426b842903ae1c9c04689f289af2da42f48b6683af135c2a983e707ca2fbc1dc81d7040230a2096c5450a862ce459683e50e0a2cfa014c46f192a040c4f886871972150c0148ca50d8e0f6c28a880b1062217c61a812d1de628dc5a08443169504b629f812d167900a62378c95005210ac26ec3e50923323c193c39b073a32b460f8bba805311bc64a8823186a01c44f885cf09a2427c3ed8cb90b06154c2aa82eb064e4d54602802909220f94647839b195a3d6c1058c5d0f0e306a248c4dd0d5212440ee446f93e20f4c0db412d8a82150c29f8b4508862d32081c46f194a11844f88cb908ca27ec081812d192a4d4c2bb911f193904b623085450b9a0f4c1d887d3105a04b42f88c8093f711cc60249f78a8a150c71149f587a63252237c46f197127c63438cb293df0f6c28a48438c26311a3eec7dd188d206e61a85d119291a1e1418cb904fe31bc64082d710361a1c656481b8b0a210c13f8cb9103627bc92185bf0b3a17e41fd81ab0c1231bc6528c810d1205f44f149ef9036161413f85f90e6e07ea40dcc470bae17649488c95186a17443f2879f10360a2c1248c1a90870a145ee446588ca328238ed35d19711c2639d87ee837f10ac21f8553095106ee38b871d060506de4b3853f15e2150c576854115de1c2457981b715ee1ce44f741b78a8a2ba429f8af10a862bb42a08aef036e06ec0df80b713ea23644f8860b12ce04ec421875d15ea3d3c39d8673254214b479589d715d6503477c49f58a8a2ba429f8af10852448448849f18a7e2bc42a18aed0a822bbc4b38b8b0e7627be29687a693db0c2c091831c93d7003475f45d3a45e174c559926687df3484547433386661f041f7842e8f430e341c582e102ca1e824f4c0b71bd1279e43883d308ca3a724eecd7f073636224e9cd45112127364e6839d073634524e6cd0b1d29224605b8df8871b00041c6449d9956127444849c18c7a045c6c649b3800245ca0a1c143202926561d48ff491ff264447f89f69307260c6b041a783de058407081a6930f1d34011498590a602da4c1c97b13cd253e8d3894e9303077c35a86a892ff1cbc86e402d88ea00b401880e692cb307c00385c692c729a424ec49d12d61314586449d92d612742608b08916f13044b5449da2422bac39d81f3015e25ac21484af22fe2c14339849d00da2f943b68da512c6181463088b68edb02bc76787ad17a630dc131876d2569258e33993150e0a050c0a38091202a4fa224ec67308521cec0f980af013a4a84938906d0626317c030849d04ca355a079d04f0b5a00aa048c09101e525760488984865f0244197435b81220d6a015c091005508460488210822b024408a472b81221caa4adc09118fd253604891d488eb024423a493581222f82497c091162d24a60488c4c924302444944915812233ea47ac091195d0fee04883fa91e702446d548cf812238fa03fc09100fd226604888ce90ff02446aa45278122149a431c09119d115be048856e880b024420240078122001a0cfc091033d19e60488678894302442504849812238321b9c09106e520de0489422906b0244593468181221a02419c0912261209e0488ecc902b02444c3441d812210723f6c09113d1069e04881a68f9702445d0418f8122063a3e4c091281d1f1e048938e8f8b024459b47c181224f923dfc09127851eee04893488f6b02445d847b3812230ea3cdc0911d751dd604889828edb024497445e1812217823b4c09127c51d46048932c8e9b02447df45df8122177a394c09127991c860488f16832302440c8470b8122339236ec09112b91aa6048918a8cd302449ec466781224efa32dc09126d519160488bae8c13024436e449d812212722fec09126cd165e0488b708a030244280457581223c322b0c09113f51526048926c8a8f0244862450b8122329a27bc09121a9130e04890768953024478244a38122335a245c091189d11e60488bd688db02445e4444581222d4221bc091176d0c9e048832683b302440ec400181220002208c09115610fde0488aa48703024451e43678122283a1acc09114190cd6048934a866702445054331812227d2195c09113dd0bae048896485cb))) (q (q (ReplayFast.packedGroup 6 0x11dc9c441ad99160c4a0cec4f5015a18ac0828287235606b435b826b0afa06d439b8699033906d6192832903fa41820d6c105050e02ac31581ad004a072481d90c709421b8c4298985081906b644d80af148106ae39c927c825f04347998c730b461172082c6f10db21bbc0d58a890ca60a0431586e5035a22fc5ec867506be0b140978013020a2614101928922fe4b2a0d5c1ab035b0d7c89141ab835606b432c9226835b18ac330835f235e06d20d5cf0f06be3cca0d3c623130504be37886e50c560b148ee801d078e30742b5812e80cf019c2d682710af906961f5838a8343214c4be400b80161e020cac00b20a902fe00580be82ff002c3bf417d80161e12096c00b0e8d043e37286d903bd010e09a87ba804b02cc09681ab008600947f6810f0a5e1b8c36b858f196205f4122817f032a06761fb89cc832b15f417e8be882ff05f40fe8245025a043c02186e30c4a19341728451030606520bec0430b1e043c36b827f025a0d8c0128f6726be0a1c5f1817f02fa0ca20bfc57306ea1e2a0bec72909d9043e021810f0b1e09148a2935f242d043e13f810f06c61bac14c829d04ee3b5a087c363025a09fc0bf8043004a163c0878287012a02dc0be87370caa24547a0836f0ae20f146c0417d804a010c1b1827f209e04b40bf883f03fa06542c7832502fa19820cac62b0c9a1712087c02504fe0d8c096883f03fa010c087817f81324e644c2417d808604b413f8363004a413c865810f050e157404a9260821f0d8c13b8985035e178c88a810e825b00947f6843503564bda090d06f1e71044e45e939481f31cdc73e4043808602ca04fcfc91205010e7f68025086a010c129806f84a20662021c363035602cc0218bdb065100c67998f8c804b02740f78fed1a0a00c403781a30a5e009418980dd034d01be0378fa5004a3fb4919406f83de0c4c02f8363035900c60f78fed1a0a0c4c030805f06c6031a012c09d1412245a005c327191e009464d800b0e7e2eea005c3a7195a0094623800b05023204018815100de30d43d6808f04161a6460d8c6f05160b544a2406f84ee0092018cc05006200940ca806e80630094365803100df326c55b80248063124401280310016151429f81a10f96445423a8ca1193632941f6846300de2d92047c58700f7167c2df4027804e30e403d4027a20e009a03dc8f50daa04d2013cc390b0e45a4013857c80e72f7c32f406f940e3f1403640478a5a1c3c04f403ba81610fc2aa8553000212a2012c00b004a32b42c38073194a326c5ee8047036e0f6c01d8cb2808f2f740398c47194a32541e880b6804b01cc6528c9b17ba002c03d80471966162c08987550f561f5c3f0806f192a311c1418279190230d40be8071004a2eec8d58c6f011e02f47d58c1b13ee03e4647408f8016162c5e38c1b12a244b2012c025011d044e40583a7177611846528c9b0a8214fc1cd8c8f01f232541e8851702fa0a0c64040f98bae0f9425584cb08560efc2d3852d013f1c340bf40478bce011a03dc00b074e2eec658839b191e0e9c5dd85af00e6326c5ee854518de1a2c03d8805100e1f4c3a1809f196615fc1d88c950bda12ac60d8591046e210c2dc409f99363cf40228ca50016162c04f86e10daa45fc42481df080a0f9424685cb192a4584650407b80f6011e5ee8073008e329203dc3a717760e6c64785af00e62f746528c9b0016150429f809f0d8a1bbc3708c8122fe05f41f2807b0a35027e005858b225a441c8ac8c95226a30cc1e88b8480e72f7400585450a82027c659858b0dda044c64a807316de318413f85cb18de0ed43f087fb01f232b434586630016150c29f846108fa131c0a98c04822b09447bd411380161bb42c5912c82070f9402281be813f2f742a2809f02062eec08a8c9513ea0ec42e687d3105a044a08acc9b087e10ac21785530626017c19384a9191d040e08183a71959040e64d8103192a502c21f842b0aaa154c1ce82d103b2323a089cc1f195a44a462341038a8a00943ee409f97ba027c4fa81b6813f137464d407b87a23252037c3d1075d011e65983db036d00ee2eb912d18c21b5437082d118da113c7e683e7091500a601a9114804f175409a400b9972002c9ae8027001600a43438cb90a8214fc5ee8cb3194a1b1c0378c9500fa00ec4028046807700a45ee8cb90d0e32cc0058ca500de325403e86c7004e150429f803b008f14640ba8033014100ee0148bdd004e2034425809519721d0464d86871966002c652806f192a1b1c02385450a8214fc602803b191e0f942438b6516c628dc5b4403b8a8a150c01d839f070632b42c8856510c21e2416c8683024231ba023c0270016326c01486871972150429f8bdd196632945dd86c7008e01bc64a807d1fa20fc464781750a3220143a089f71f56306a037c3cf0759011e005871c804f011c0138c9b0052014c5ee8c0501c6036c0189271049d009e088800b193632dc243802702a2011e64d802917ba03845dd40278a8a14fc4c884291311002e64d8cb90a82150c29f8103013e044c6028473001603845dd8151004e26444cf84431331009e2a285410852262c28e8988801732e40898c0508e6027c02386871966040c01982770502028461a8c8100de01f403d800b0fca31743cf802680f701f403d881a8227027c7ed8102813f040c04f8c05115a) (ReplayFast.packedGroup 6 0xba20e8c1cf03a118660838618895312a418945458d7e1512231c65508c500fe599803e8d0b04145d2468183c6259a33bc01d11c513e62fa84f88c9324bc46944578e6e218a0f3c46108ad04960f381248297052c0ef448b89161a021f0c4fd07c105be00b816e8c831c6443f4599861216622fbc833223910762fb841c84bf1cec12f462d8c5a233a30fc8a3046918662479003262d0a7e5d18761053d18360e281d50f3517c6283927a8bbb177449f44e189c224c22eec5b1128117464eb806d0ba1176e99e91b08ba7376c47c45d192f635ba2e6c0b7004a1bbc44b89d68b9702dc2e2c897035e275a01dc3e5007610aa2dcc5e912fd12a606f84a88b5b505470045a395e6109446c45938ed2214a216c42d23260f12219c43311f637f22c8d14b06f915fe8c0886a8acf178c15e4565925a27322aec717207e1f1c1814557a27e2732266ca93153613344e2454b9b1611cc761454584d60d1a2a1c06d0a830094109453f8ad215cc3388e2c8a5b16ec3d9451ba88e403218ac31513ad14663ab80b68883110444045178c9e2f6409a451584fe07ea27ad3fd1cb907de0fb87251dd2039a277ccd5074e27aa276cecf13991396189805f14c513862f4872f0c7a139442a86190e021382272c63d0e0e1c0c427868c89c320ec36744dd988a3f7226bd1991211131e2c385be88d318ac082866280f7162403d435988c224f47d3846883f70b4401286f30dce1bb42fa85f703f60fec263835908ba3dfc99484511bca2a640d891871ab9131e6c28f7e874301b45f28d6e85a31b9c36d82d10742161419543a187420b4472785f70bea1b9c36d84c708560fac2cb899c898f1b6c37986ed0dce0fdc4858529098e15547f686e70db60d643e483eb0eda10ba263c677244d0e8672983a11cb10b465ac86e70db60b442c286ed245e107225cc9f9152912a677480d90e99128616b82d51b19124604e8a050a7912364b58a8f061a2af223cc8e7098a222a237c027188a19345b7446da2324e02233c80326b20f049738dbb03b9011e28e804688cb15c42b585be88c71cdc74f445d863a285c185444fa27229342868a38888700940364441a4be05060a0939a881b1ce43768556880b25e4444898d081222d21f4c41f080e22ea1edcc4321f90f469569226877725542f489568773250c86d893e8763322478784792276192452c9310875f46947cc43a3874621c21d6c61300190e8e342800d1cd10e6e0c18eb4871319046c64383a25602da177d327016d0a3e97680b6840f081c147870705dd0dee348810f0c9a194c7c542bd9a8e02da112c2bd04490dde97e8f7e86eb47245154363951a25a41868aba867f1b5c37181de865f483c7bd427b9c0a1fdc6fd421784f23fba0d2ccdf08ce34420c3d2d504160cfc0b681870343180c21541878e321c44935858702da166c38f863b156615f431481a1005a061c41090c8805b01b40f7802c834302c4057827a830f166c60f926b0b0e05b40c380db24e2166c60f926b0b0e15f4314816d030e40842708ab30c7609dc0b481a11ee6225473941a1a4d6307c2cd858702da0a040c3c57d0c5218ac559863b0e221c6481790e5215613941d181a5030e0d946258f7704fa3e840d0416d83e610a4388816d065e027410b8ecf067e482c3b6855a867f166c388871f183e001c643837a842f0cbc04b809b01b605b40f984290e3e307c19f922f0b8e31148fb924121b2321c144821706ea07dc1b1433f865e036c214809d02da07cc60f800712ca072c905833f05120dd40fb86a686eb07cc1ba89630ea244ca1bac4610e4221a2197c16d03e610a4388871f183e4b6c9059241000e1a820b6c1f30852166c388871f183e161c2a5926b0ab6174c197837521de14ac613816d0bb6274c140890686eb307c935854b0e22166c21481f30ab60cbc2c385d306ea036c479809d17ca06421bac59b183e4b6c306877d0bba30941434363a02a039c0fe90ea867f4c540a1d0e5028e050a197c711071e0e2c95a801908ee11e46e643278e160eec39d842a807f266c020803e86471c1431491d085eb13bc42d42eb88fe0bac56742f388e2358215bc867016d09c612291a880a3013c022805083f31c2c0fc426184c23afa11bc5a707122b0c011421187ca0eec86c420f85fa4cda0ecc4b9167d075e4ea8cf88323337c1ce8d7e807f00fc0c841c99efe4e020dfd1c3016d06de329864d1f1640020dad13b256d06b650989b106a22862033c58f00cd03b62fe80dd01ca2a0c3cd406780ce18ac35b82c11e6603b40f98323063e4e22033c06701da07cc0e181050c5646ac074827726be33741a5831f1e6649ba033c0ed038e07140e1862b098617f40d681b500ce06dc19282f503be2f648cf41b7820a09fc0d681b500ce1bec10880ed038607142fe862b0caa1ca419789cc80cf1cdc388870f01da070c0e285fd03e6071c033873703fa0ca2033c32904a60c9415b8ed50c560b9c033826b0afa0e244ce41b5835a03b40f9862b1e660b14160820f003a006444d81c904e640042b881b51dfe0e420dacbff133906b607681c3038a130c13f8105050d03b613f80ec833b332c4ce40ed8c560414012819d26661d343cd8a4105ea0bcc35b81dd067e05c40d6902f01da1a9c9af9015063e19840d581b5280e014432241b58c560c7c33081050dd6)) (q (ReplayFast.packedGroup 6 0x3b2173c3010c9a0b9c36a827f0e6e0d6c8ff42e786260c0432a80dd01ca009421b80e1183e094411882e70de204141be85cd0ae2200c3c489850956393c311848c9007193432a93690e411e260708d2d01ba039421b862315d51736180831304a2194c60f8b3a85cf038406e80e5004a10dc1898061060208c4329864d1136143c02f82870b9a0b9c1348a8304d61a163a6923a8b9b03841808653050e1934118889b0caa03740728025086e431c5f28d7b27d25032287c6d70d6e1b643fc8d23050d0c0618982510b9a1e2432c8651062603740728025086e017c03080e11f461a141188301050e4ecc3fc86d70dc614a42158bd90a1e077a180c6f106021fcc3fdc0b71bbd0c067bf850506011a16342879b0e9a0b9c14345cd8f12194406e80e50dde0c4c030805f04f2305c3cd827f03f61964012843701c217343f9895126723dfa3c4c02501c241bc3fd827f0b16446c330862b04621e243f985d08ff703ec837831300be038407290cd244e10a45ef8c2f1eb64c440ec83bf1efe0c948e147f990a6172a3fbcd7b1c82054c4938e728feb297c9288ade8c37393c60f938087030a1c05b83d707f6393a06bcd3b07ae035c9768e2700764e0206bc3d705a2441c60383cd2702035c916919f085d035e1eb83fb05a2221c2ea9381180e0f341f680d70e7610d430d902f0a6e404c4b640d7a7020fb42c282d121ea36fc6038e51110e17542378e5d24ce2dbc1fd83811542319c1418bcb0582390470f889501ae063c6b743d787ae3b641fc87f30fe210ba3f9ced927da175c64283f907ae467c3f8c3e527010fe676c83d7183e0fe43f883d727da3b6460f842b1c9e12ac38991068fe34fb41eb8ed9183e0fe459a47e582360e223f1ca8f2796287a3efceaf08e6360a3eec0c91cf11f5e4e287d5923e0c344e847d3938a247c18d89e28fa32e947c887888843108455f47cb976a1f1a3e4c5c11a622baa2f0c5bb0d1e1a545da85e103810abe88182ae8233488408c811b13951f1e67e81511add1eee23286b302691ece3268f8b055d1eae2d68aea87fb0ff4a06479f90721f8a379c5870de616fa3c5c035049d1e263258f7e8f0f00942994785940e20da3c0c4491eae300a3a2c1e90e891dfe5ef91d08efb161c97a476d8976259a3b2cbe500da06422eec4310bb91d5e7d886a08eab21a44b14749a69e343a3a3c35f20991d160528e8c8e870234575450392b6077a0e9c1d304fe1a8c281843511e24bdc7318d750f5a1eba281ce1523062ad20e9c1d30a6e14c4141848304fe16341428be3220e2dbc39e82791eb200543518f330596186c21a850283a70a0c2988537090609fc883858d04f23d6479982cb22da1fbc0e944f189e208649878a850649086610c909884fb09f491b47419da646c239fd0e517711cc698683288e53121c65b8962803f1cdc391801e8e4f0d7c7cd47258826207238ec71d00b60164458471d918a015c49b46f99a0e0e9c73f42f385e63802355c58f26bd177647d85dc8d3f01b431145038a061afa227c2a5089d1a667928f33237e4e821fac00107ea0e4a33dd1ab0cf615a45304683962a12bc5e840ad83de073c05580ad1ada06a2304c3b10641087e0078017043e406a2eecdfd0e9202da280c59f1bf1108e2808423084a2692280c8b5084222ca1b6ca8306da1402107d08704ca083a2e9d1752746045c15145b98a3a2c041e045b198f631da1c5c933253e24cc5f58429098a28a4619873b07161a7c17086d5220d144e4b989e1022e2a5a288c59f22d1143e3878859164514362ce91688a0b1c3c42c899d0cfe3dfa156c2ad001e310227dc6f705a21be2174caa913922aac55786ab0e62133a165c2e90595138628293790ba512b60f2808d0b71113e48e8a68889339c47098e7682cf11240128167089e14345cb8943118e01ac270444f889212b422784eb126e439c39444e180ae33c2258c31b145112b625884e1095912c625684fb089243a45118047145224cc2588a20895b11247b590e9095a28a20b3c1671ed6059c270c5071449059e0b384e10a1e22742868a3a8a1f13ac22481ef26191386275844903de13849868a2889c3059c270850d143d13861ba86830b8e0ca472c4167889243a45148167095b13144a14167889243a451484eb09f6059c2ee84ad008e16c45214167a1d228a40b384c51275059e8748a2902ce143c262831d127e105c270450f869e14f2224c511089226ec28789bd09f618244dc450f8a22112428984fd0a1e2922288c4490a2226d42898a3e8a1f11244dd850f0c13246c26484af0e49143e22489bb0a26250c26484af0e3911263938449144912b62d88a46889326c42878a1f09d626c427e8a230c12011c49c8449095a28a2304c9b109d613f4511872908931ad432a84630fa21a6430484490ce247fa394c4c514511c9e28487268c13182496493228e4f130448d4725936e011c4dc471d9492011c52247039c66008a380c6d70a691bce7eb859d0b36043a2c0c87127d2470c2c089ea8dcf10ac4a6853a8dcb3e7c57e46dba6fe0c72367d3411a251b2e54c928d16551b1e9128a968d8b027404a46bfa24e37f2354cb6b06491a9e7b282348d3314a423f45678bb2159a345c6bf18591a1e1ab8764836b11dc0da4611801e18421adc67106b50f8620483e08c831c3432042e98942) (q (ReplayFast.packedGroup 6 0x2ed475780ef1b0640f46a4827f1d5a0b4c16d8e2f1ce20ab413a80711b8d00f60bc81bf01d2026c687803d1bfa067472988251d56185c11f8a26833b08ec513903d0c2d05e60df80e9050239c404e9079240e00f46fe81ff033a09141248e530c2e2b04829927323e2086c091867520fa19dc0bc419d837e03a413b8dc7240e343c01e8ead017a37f46d39075087a0a2c75582531ca650044a38a53110206720dfc03d1bfa0c4c1238c1f1b4e185c0df82771b8e41d41458a70837f00f46fe8c1f0c2e3aac18982471b4e07fc2728e531d5a352490287d91b8e159c9c28ac0807b02f46fe827f050a09e472980e9240a245c6e38247045e369c83a803d0516251c7498a5322aa06761868a5a80e3369c2e7807104b6022c6fe8917018608cc279828b1d261eb446041039fd2428c7b840ed881241aa072c8950f2e1652070cd5d112e0f544e740dd88422b02042c09b160207cc9f38ef1059e125a03fc0a5054a3da2030c313010a149c60f86a301da3dfc72781bf01c20c4c042807f0a4e01840fb80b707f20b4488380e501ba307c02f8103072230bc213844503a503b660f81bf04620a0c04283130a4e1a8c07291bf01da067491341f7852a021460f83130a4e37943518a9903ee3b9a14ac0850626149c6ef42698a2a44b20fbc085183e0c4c2938de50d462a640df80dd01ca08c41418d5d01da009421b41bf810a307c070831300fe149c3518061046207fc0df8de51532377c77391bf1496132c95d41bf81ca03741898061010a038403f8527183e1a8c1188297050e114405b81f71efe06fa0fbd1bf214a267491381f7286e11fc48782fe83ef154c295824f06e506fe0708313010a149c60f87f31c9e040c8e14163a76e0b641668d5a82c3277c08b8a9481db0c4c070807f00c20374072828705da09fc5b7858d0baa429499c8c8b0589020e4298aea80ff02141898c1f00fe149c351407f81da02dc0418279010a0c4c02f80e101ba039460f807f03ee10dc043826910a6068c128912b07461b2a03fc0ed016e020c13c80850626017c03080e101ba03940b0887127d211cc0df807f00460b3c3a88163052a489a03fc01d00fe0b9c2419317091e15cc899899c85cf2a3ca1e8b0e837f0214041831300be018406e80e5183e06fc134832704ea3eba0dfc023059e1d44a1a4161810a03847848c9f22c503b613c80850626017c07080dd01ca03b44ac8f09010e3bcc94781f719324332076cc97010a0c4c03080dd01ca03b42308475259d03b60428083062603740728aeb0ea23ba413486d304ea09446ee408381ba03940128313086e021402f806101060a241328023059e120c3aa408382c203740728025062609e421b8085218e06fc1678ee9010601fc07686190c5a0b9c3e787390a0503b68e984870a4603b43e782e784ea511a0dfc161218e0374072802501c209e421b808502c7120c4348aeb17ca4fa20b0c31300be018406e80e515061c9c134898681db4c5c24793aa818f02dc96740858462031c04280ed05ce0c4c07080dd01ca09442c7816109221f4421b93ed0b95058606e831300c209d402f82e7010a217431480c70b1e189412892311f22192c7eb80e101ca058424a84990956109a0b0c56f1725031e173808510ba189431380c7062648c42c7823104a20384076865f08fa1f440b181611a5e06fc4ce81031201058e1b28a8326f9031e17380850cbe11f47c880ed0626017c03080e101ca031c176824704a2163c91887d12406470c05b8300822b0b94997408586260374072811505ce2974042805f183e058c18f820923321ea4774808700fe05241c887ce82c70374072933305ce0454109831300c211d452e808501da017c0708c1f04a208c42c7932f04ea46645e986292766031c57085390ff104561898c1f0cae045439d816322e20944352416386260454874808505ce017c60f857104d630bc19341158c9e195c0428c1f0dfe466408a8fad02c618ea193c3652309058e189805f00c21f3c13687032269045660f86ff1ef646643278085062603b402f806101c203740728571022a058c10c8f210462135c13a8327126a09a43cd8590864f1a140114163983e45f41188908822b307c37f9199010a0c4c7198ee9010e04542d587ce822b307c1b64085822a0b9c04282130626018406e80e508ea29740768c1f04a207fc118932f233245c4417862905ca1f24698890d0e762b042f48996822b02141738a5d022a2bac076831301c2307c1288e4f0956470a08ac08505ce084c52e8313061207fc1189171105e1232042c313183e0cec71986731dd2058c04283270bfa18ec0a4811521d208c41b6c4550855045618980ed05ce038460f82870c9e0d9408a89a082c70c4c77480ed05ce018407080dd01ca2e240b18427150610dc24c836508ee1fe219dc33b12d906fe0df8dde86770c4c07682e701c203740728c1f21d20a1c12883651ef61ea41b640ed85ce0c4c02f80dd01ca307c2c58279225a0cec07693330bf2441c93386470baa0a0c1a385cd07221f3c65190e911291736173858b0bf2175406e80e5067603b49998279183e09fc189805f05060d1c323912d00c203846198e330ce6109c1aa8ee9088a12640b18477112a1fda19dc2e727a90c067078de881db0b9c2c5912d062609fc13c806101c219d49f7833b0c56) (ReplayFast.packedGroup 6 0x1c45f5806104fe4e02038c285005a09fc03090e500e2039c18e830b13da1b6c9598085230e041c77085d3042e3ed46e29218820f09e445140e780e209e413f80611106187c0734071800210ac0308085205e09e40838071028f0f944e6407184fe16341418259043a3d0c0fe807110de47fca22410780c209e45b0827f0aae0962073c27f00c20e2c441402d84fe039c0a3802d0d4614fc20e8646805b039c08385bb08de16bc0a380610bce00042008285083a4394817842b1a0a1b9c058894d03c200b42708729196e2c2c2ff88171611051e13f81872331041e13f800100c210ac0589271074200049ce84b30fc5039e00090cc81972f9c4b3408983de0004682408583de00040308d0480e32fcc044406f800210aa026c187249100f60f79271013a073c0d4400d8ce60c8a000c00103e610a4030919f205e02ac02689b3010a1cec986800d00de16e42908764801b07cc0428001007a0184214804d205e26cc448930d09d6035c39d800d080201c44e985770bea2a8413c85d505063edc69c890703ae22541648a8724ae0d8c66787e9152502160008061205e07cc214804d1366467c01e8465190a01c64e98071110d01362148061010a00f40264085810a0c2c07385c700c210a40f98001007a032c39d816d117e171c9868835087e274a073c085007a10a403089cd18860c2a042c08500c200f467e83a7007a018400080d71cb1021601e8061016e259c6768a1c80e307ec389403d80c200f40038bb5000207cc214808500e22732042c08500c200f40038429064a4c440339230810b018401e8007001a00040f984290e761a44986808503be039c23b92b50e09039e91f866918621dfc3684085800e1cec0f9930d0d222ed453b873f08ee134c8f686d0807b00340f98429065200f4042816d057e0c848d98c8903660d0c4d94085865207cc986803d0e764d5c8f284770c1100f60f98329261a0034030803d010a05b45da82bf0d26134c81a8f610032041c7ff830712b9021621481f306521cec986803d01ce0b841c6810b206900f6042803d01cf01844e64085800207cc214806100e340bc1c6406f887e502c1e0909f0fb6077400b801d029500f6194803d14aa10a494883f3077e09fc00080611a8a1e3a01ec1f306524c3439d827f000210a4030803d15d601bc0b682bf07e610fc6a2406f939a0b841c68a7709b61e8429c403d83e60004030803d0156039a01ec27f000210a401e8bb525220f0c3b6875913ce4afa01ec42900c232ec4e6400d800207cc03092da8003000404d809700de051c04e8ab7010a036c0f9800d00e2055401e873b26ae15243a8933082ab000404d910480e74d845e94071810a000403781f3085201840388329261a11dc95a89cc80e31c4438f80850d3a00f603780010651003604b806f03e610a401e857700e200341e0866700e501c60388001093a021403780db03e621a43909357065100f62148f4702aa00360388001093a021405b806f04fe036c0f98061001a0b3c6e684d50e61003648681a5007a00320aac08500021c540374147a3c2130a038c071010b01bc04d882480e30184959406f80de0004214806100e2032c042861a81970fcc3be8708810b05b404d809700de1cec06d81f3010a3bbc0dd88be810b000418540718e7630cc7bd82e1139901be00085c700de0c7472c406f800216da01ec23f0079000606d842900c2025c04d800104fe001c5da806f04ee36640ff80710cce018495980b704c2003430983a719d629c2038c1f3064a1e147778ccb0c6101be04d800100c22e3c003400188520184000804d89da0962000c20b02da018404d809701b610a4643828104ee0a14038801907b600048bd8f570d1601341f9925b039a0d141a5870d184501366af8ef10f8a1a6438683468003018421480db0502027413b807107b6006414281f30f16321c04b806f112a35ec4838e41000201341f98f7f17ca0d540b9406f83e600640b68bdf199601bc28585bb028e489a038c09b012e02740f99015010a486c3a68c0f120e2254665876480df16fc39d93770f762aca02ec209202900f63098a26807305e401c806f0b3e4b4a01cc06f0072094c729403980de0c24124817900de00e401e8dfd2132060c17e8c87033a07f43cb933700ba1eb44fe827704ea480c15e405d833a00e417e818302f201bc2cf8dfd1d4a09dc177403d9856433a01cc06f02f237f460f8d0f0072394c12980ef04e201c46c18da702a208cc498403980de307c687803d1bfa08ec01c8155114d00e66fe806f183e343c11d819d1d5a09246d38039037e032c7388155050209d46a48f5f1b8e030c5c0916f00b906fe01e86be833b01bc60f8d0f007a37f413f82850506394c6a48e710186032c465406f82f237f4037819d0c2e09e43d6419d837e01bc7558dfd033a074c13f82bd048a0e6a0e9c06f02f21eb413a8e531ce2032c54b41bf84ee05e43d6806e833b05e46fe8fc1144e08fc6874009855600243d2406f83a637f40df8617007a01bc73882811a92067468780c311c901be0e98dfd007a449c065806f1ca506fe01e8dfd04fe394c1418e71224e032e16b82d51d5e032c6c14179837e3a4c1ce817883a700f441f8dfc837f22bc12a87ae833b37f47e3828304aa0a0413a8da71d5a3aac6a487d91b8d05e61898d0e80e3))))) (q (q (q (ReplayFast.packedGroup 6 0x274071878b1af6026c04b806112ba3bbc2618159000231440458031005a10042898107258a15444098f4f177e275c4f285e9271a3a22026c0db013a038c3c580310002013429d84e11ce615ac2bb866303da09ac44a404d8ad64d7c018804d1f2215dc06d809d01c6018402e8bb5063e234c2a2944480bb00c40268f9100ba15dc06d809d01c6025c04d802d0002018480d825911a6178434a81870a8a1c2c44a806713d101362b5805d0ae20184039800704b216fc0308073000e013403840738ad64d7a038c57701b60174000809d01c61e2c04b809b006200b40308007203609dc469854505962254545934d00cf179443386bd0a6d017603885770ad615c406d809d01c61e2c04b809b006200b4000806126be09240038fa30ef2073402e873d00ce114494a40678e1615c40ef868b0d7a06ec3ba822c80bb036c2b5857726be3e8c03080070492038c924805d00cd01c62bb856b0136038c06d803100023e449af8b8f1f4601740d0806680bb086c02e40678aee15c404e80e301b6000489f88d3045a15143ba842b076e18da018c071029600c4012865500da019c037cbe51ac1019e0188071176a019c016800100c200940b087370caa1934348806d139a01bc0e681c503aa4394080872703f20a0439080b71126042c433406f80620584039864d0ca601ba085d27325ca0eb4486407380e205040188161176a01840398557004a195403686910e6e00b4251810f067e1ad435b850f0a161efc261810b016e219c34f92e4828301c40188161176a018403989cd0d22019c18f91a902820c1a039c03102c2193432980710526049c7c5807306410586038814b86520c94018806700c2052c0a09228829701c41928001255d01c6038814580022c8a060ca27035a4a2a037cbd900dd02ce4b389d7022e4bc2038c0b3006219541d080310c9a194c0608f8b00e200b4030830b028a04148818141056a410c36d414586161c7c90485a50b31030605980310caa01c4060867502870c2c1d040c1816600c432a806d0ca61cdc038802d0002043c0ef82b50d661ad435b870101822f4c20886a48183453486387f880e300c406080710e6e195435281870a59023e080849a80e30304018800100e2023c8698101133901c60608061006200b400082590b1e07f44ce810100e217b476783eb070e0e14604810f03be1b8c6ac84990b1e18a4662857d10fa1fe2080c061028501c6030849b00e24362060c03100c21c3c38b857b020205147bf867f098e03020a2c10100621c3c03087170af6189400084c7133a096433f858f10e644fc441410180c200c434786730183159412c403180de01840608101061205140a080310296141418290490ac9052e08080c1192e018418e8309028a0504012802d1e2646fc8c3821d043641240ff8f4d03fa052c1af8ed10ded052e78980b1005a2e6479983e51bde1604071874d0a15040606083090201051606083091efe040639b87ef01cf00044b6403181820c24016803101ce3dfc00f830a81cf00b4018802500022b8c016803100360304012806d0612018418e83ff02820c0c4348f3308b644ec0a2926880630304012806d061200b4030835f01ce3dfc1ff814100623ec490a846a806303040738f7f06120c74080806102820ffc1af802500da0004018867f134d00c62ba830308a200c2073c0e701820c24000804d089a15d2073c73701820c240168756818300b4000806100de0304012806d01ce0e844ae89210cea052c98e86b507922f946c3414b80da01842ba818707d63c7a073c025018200b40008c910e5903060168185005a0004060814b16450306073802d080205844b389d7281a030425f84eb0a9e4c7c57a416182c2039c016819d02da05e40b98ec2833b12fc073417982c2039c016816d09820004628802d080225d44b9891f12c2118c39a87b906a2056c4b788130d5e3d3c26783d3177d05ce0008c51005a1004260897512e6247c4b084630e6a1ee41a8815b12de204433686af1fc105b62a7850908c6278a0b0c9f901cd05164d48f1303fa3b42060ca8b15e6030456940e781ce00045784141828a0502073c0e7004a0004083c16112e1039e0738025005a01840838d6f08762adc8e193ed0a461fc41e0410781ce0094016800100c2257449086750e6e118c083814b187a05b40b9931d117e427c6b088ad12b105ce23187370dbe121c0cf843b0b2505b601686fd18ea35ec456843b0bde44aa0a5c35f1fa5041e01680e700c224842318007004a000493b810706be146a083c00124ee30f454a897115ba277c58c815b09fa42b43b987c30ffa402477a825b0dc9039e012802d000201b4584854b152a0004012802d00c2041c49087370e5a09d4012800101ce01840838007005a248439b872d06be052c584806d13be314456e866b0ee61f9c590860f24ee02bc4ae840105363e7c57e816d0752492c9f4416d87be0dfc64482b282970094000806d029505569678aea829700940738d60820f01b46b780e7823223fa042c03b139901c604b90e4805b01c40c380e7042e161413c827f00c20a14436828321ca304c01685f50cf216ec2cf8f7f0702377a016c071005a15c4443402d80e2018414290e5010a11bc016800122d250dc29b835512d9039e038858504fe01842e38beb2302039c220830a81cf) (ReplayFast.packedGroup 6 0x3c030804d205e4394018802d000e15a42b6805103fe1624038828706ca021c047924918d63fbc1a69187002e0f1470480730609005e00b908d134102d665b849c811f0184028895d009a40bc00780070ad207fc038802d050e00c41b2834f040215b40008b6108562fe41f3808f078a10b473d810d149e4caa047c061009a439400b843b016a08a406d8306810f00b40308921063a4fb43fd407180a200040389437219901c6003858900a24bec13a8ef3000e1624030803100e231e4a22407180c201348178275010e001c2c481ff001e00c4016923b00e2461c039d1a9011d01c611a80e280a3163c003c00f00c20134018802d00a215cc03880871de6001c03980e102023824185810706ca431c44a889b044637741638e5f0181041e030902f0062041a080c00f00c201348728cd3060a461c2d082210b56023a070c0310ae61974779808700c22ed434b832101c208d413a80e382f6488a070c5a504423cac13940738ae600c432e800f00c2013481790e510e6038c070400780e23bcc04380510ae6003c030804d205e4394018807310e6001c070c2731c12041a039c0711de6021c028800f009a0184817803101c2257403982f10442042a039c06100a201c40438ef301c224844ae8573001e0134872889b28320c1c139834100e643c2070c573001e0184026902f0062038470481011136042e13981078d824df42af4101861600c42d28fd5201a0d9444a8e4081c3003c030804d21ca00c40168cd3060a461c11082730672038415193a30ba605dc2508d7a811f018477085d3256501ce0868c0d1e5204bc65b8a1f057e08d2038c0510ae60134016828700620d940389193232e43c40868e090d82003c03090e500e6197404780e3863e3592047c0310cba198c030820300220f0c28b814680e743c42b98061000e080c00883c3067a0eba003c0071ac901c6028804d005a0a1c007803100020f14008843b040601c455a8061000e0d3c2b9902f006216ec06d8c6b26f901c600783c50876007401880510ae60004331848108be023c1c2842a80a3003c016804d00c240bc018857d00a218a46da8ef325c60a1a028c00f005a01342be8061205e00c40288f371de60a1c1b28f1d23d2461c2424051801e0134036802d0afa0ea4030902f00620004200805100e20a1c0f683651e3a47a444f846b02d20ba403980e31bc501c6016857d00a201b4030902f006209d40708101112a01c2080c06d0062000435d834923d2227c23587eb00e50146030902f006200b4003805104ea01c444a86bb267a0d22038c06d00bb2f946bd4051850e176c1b2400f80c2013401880010ae215ac2bb805100ba1c2c2f1873d0d2e1a6c09380071e52080c7b3800f196e505c11a8a1e80bb15dc2b58571005a018481780310002214c60a898502021224369805d24e202b4109807080bb0d9402e403d806200b4030803c820300b44c28061205e15ac2b88c1510a615dc0188001020246b401ec03d06ca1fe2080c9670aee41f41ae919713ae019e04993d7151501462bb8061009a40bc018802d0002019c83e848906ba465c02888531fea26144b3809319ea358c0a78de280a30144026806703fa0184817848902020ef48788e09021a203a080c04d0aee01440338061205e122483e834f06ba465c01881fd01b6084c24094111ec2084453d40db805a036c1ac848701ef34b457540e39c2e0b646b140db890e01ce0188001227611ac5858b09161e2f944ec8125160d019e2bb856b0ae200b40268061205e43940188067050e0d940f79271129a06a405580ad265e0e948408db508ce01c64c2835915d5019e2bb856b00a221cc030804d205e00c4016800104da178c81d885309ce261436982750a7a01760498df080a315ac7b3856b009a00c40168061007a080c02883650ff2178c14340518026003c2bb856b0ae20184026902f21ca09ac2448127211a0b0a026c28101b60274071878b006200b4000804d00ba019c707807300e214dc79c8d8100a2396c0a9924e80a302740188071112a026c882809b01ee304434b8bb500020274018853701b6038c3c580610f3a273402892d10c8a045207bc001013a00c429b80db01c61e2c04b809b09863bc43228a0280e702740188067000201cc038853680e70174018865f01b60274071878b0b1e487a033c0db013a038c3c580611af6019c05b80f712cd019e026802d00c201cc033886680e7027402e80010062025c04d853b08ee4dc407340679e8e0f94483405d809a036c04e80e30f1600c4016800100c201740338d7b00e604040838e41013601840a085b1021505061178f630479042e6bd80e301b600c4016894b05960b6413b874d1d1e45ec80a83b91352209a083cd7b006200b40308d5d19de37d46ee814f0775040605b896719de053c6ee40738a6e024c79c82b71be1019e02e80db013a038c3c58031005a000420093911c1e4b1403885371e72019c6c04071813a00c4941889480cf383c9c88c510a6e024c79c85511cb6204425087fd17ca478c266405d81b60274071878b012e026c018802d00020184003895d1dde130c02e8e0f112a05c429b8f3904f636042e9884d0c41017604d809700c2257477784c301b60274071878b006200b40008d7b17ca017427589c7012612140b88f331b2a0adc963405d81b6)) (q (ReplayFast.packedGroup 6 0x50a01ec1c7028606840cf849d023600f46b78035222a41cc03691510262009407e8a5d02461d8484c8bb9072500f624e819f034200f418b830b096e1ea451241c7807a0c4c4e641bb83a60d9491141438d4600f610582fd041e00f438f859b038e161c417863b028500f60d0820f033e082c14c829d04c6075444086db037628644d8812523b600f2107c20f038f082c84c922f05320a740e781c703aa2d1c185831313664e02107c0250416161c0e5820f0cc607548db86db06261f2c0d04291839615fa10cc287036e40ea0fbca2704f209d473a86131ced06ee18981a10d4e1f1a0dbc0111049044e01a908b003a044a01bc3190b6600dc383868c817b01f4016c033014100ae01582811fda14a40a5851f0e721d3ca238367066202f4140802d02963b2c434894f035702ac064c0c9244500ae7f6802d005606da05ecfed005a05cc39c80bd037600ac36b8bb5035506ee05e8281003602ac5e040bd9fda00b4294814b1d9605cc28f8739017a1c2422c86a10d4621a433a848d08d902f636b8fed005a14a40b9873906b602f41c78294817b193432986f1017a0abc2fb8e67139906de5da86e30dae3fb40b981ab909227320d3c11d1af505861488fa2826702dc1798aea80570a04015803304ee00940b98c16805700ac35540f397ca01be9728d7a805700940a5919d006609dc12281ff0142207c03e806f20f600940a5919d103e05840dd8bb5050209fc0158e55064a195434880af06ce0cfc13d81a680df00940b081bb050209fc38c80c1035601bc057c0af02f103060009213007100ae0158717026500ae172833f01e600ac1c280c082c30584012814b233a09fc35483210e6e1a44329864d0f663e8c7c585710432071c0ea845703ee26040604161804a052c8ce8149176a1aa45dc9093036d00fe01f8160852b037c457406781be019c01c42939422037c610428f9f3e037476787ae80cb05b40fd81d702f227040ac404f809e0192145c04f0d0502be02780ae84e3013c17b426d809e108a049c04f012509a602783fc84bf013c3fa40e5809e039211fc04f22c908f602785a28477013c2194233809e366a116c04f07d108a602784788447013c1994221809e101210bc04f0e39084e02782fa8423013c1cb420f809e1e52104c04f06dd07ee02788ec83f3013c5cb4095809e02520fbc04f0ab107d6027864283e7013c47e41ef809e42fa0f6c04f07e10786027904083bb013c3f641d7809e3e720e9c04f22ed06fe02785948377013c8c741b3809e382a0d6c04f11ed06a602788a4834b013c47341a1809e222a0cfc04f21e50676027883e830f013c6de4185809e455a0bcc04f224d05de02790f682e7013c4cd4171809e2c520b6c04f17a105a60278b4282c3013c6e04159809e35d20a5c04f22d5051602790de8143013c0504141809e07d2097c04f1195049e02788a8824b013c4614115809e235a085c04f1191041e02788da8203013c46e40ed809e2392075c04f123103a602788d481cf013c45c40e3809e22aa070c04f11bd037e027842e81bb013c21840db809e236206cc04f11d1032e02788e08183013c2ee40bda206511a058c0cb15d501ae6c78a7080cb35bc69884711f2e4c1c3148e5700260074290910d23d5010615389b120fe02f448f804113be12bc4ed806509762762032c73b1dca437c0e38fa3110a16f499240418982247a016c02d227900be020802d005e0194022806b04aa4aea020c02f005a0194022806b04aa1ebc0168231215e00b40178065008a010405893150d0502c60168d9c815f23b48ab87f5023a04fa044c3c50ff1017e022802d214d00060008434809f013c0168001259500b602784e51bbe1394000802d183e017c3d7402d805a013c06f80d9166613941189015214a377c2e084171581017e118831300be0004902802d22aa02247bf40ad863a0c2c7bd88be815700cc412409da0de226204dc2450559025e04680ec81274264219408f811a1f4a043d3390bb2192a039c0191c660e42038c6d306f2383a030c2c311a238a2027c061005a000402780af01d6484a027c061005a000404b809b00e242647cf8f031746316c02782671de233cc19a8f4b24250186000806101d21394039828f0002018490280e909ca08c49c987af22aa021c5604089811e0372039c02d00e60222047d28f04bd02260008061240a03a448b84e504624e4c3d7915503fe2b0405b80010fe609a41e64087805a01ce20b80b680c300b403880611602484a030c02d016e105c0308a2700e202c406f80970952017c01680b7082e026c04e84e5050208c413b8ee9214a303c560928480e300b405b8067882e100c57f4061845e0c4c01680b7082a100c20b927716022bfa028c263197a477a026c1fd03fe0854107403d822e0d4405f40319a3211cc66f402d8072000600081450ce6039a000c061009a022400040178ae616848c8400786ca22546bd4001809a0184000800721ca00c48b3896c801f23bc05b4007809a00c40168001000e214c4c2800f002e00d4036812b16be024c7004017805a214c4eb803112ce2614000803d1fea019a007c061205e07bc93881a9015a0e943d54007801e0134030902f21ca00c4000800703de49c44a681a90a7a0b7405580ad078e00d401183a50d7231948668031265e4bec2bc8f64800f) (ReplayFast.packedGroup 6 0x128c45f86f100fe194c32a80250392034c56c40f386a22b6c1f08ad481a70e843eb8351094a258204bc849194501fe079873700fe128c45f8655004a12341d0407f8caa193432980250e6e2f647c58b0b030a01fc27580d30202276457c896b0826025c3ad87e702120dfc25789251609025e080809715d5034e32a88b7161101fe32a864d0ca63e2c0c28b0b14d22f642fd80d31612040430e807f10322be41cf83e281a7076c0e386550c9a194c7c58185161629a45ec810115f20794052841303c6034c53c875b02b605743f38ad7160e3fa428f899483c71954080874303b7195401289d8838f195401281c713b1074e09e8550838f0d3c32a864d0ca63e2c0c28b0b14d22f640088025111a4b94447810115f2104c0e981c71611074e0808e5515d62c1c62c8096839322fc0ef8bcb04d645c20e3c13d1fe103ce35b86d90caa009403680f2812f079404b41c3839e0fd20ddc2a10e8905ee386817a8033006430841b784fe08320d2c00f034906c6228819c83571d8411241a18542081a00ec01d1209063e5da8c188313106c2f8417b8e3215720a1c1e30311031633980c480ab015406d411f9b0a20ba084ca690c022be2074c961123e0d444a5408782f2075c31e815880e3423c21281a8802b037c6fe4011816a009c13f80e9004200441058087050a161400a90ed0e761c24337867122e232d42eb886b02f20a0c8ff8545183e37e46f481db092601c444a80d71ff2063c66c804a81d309e40089049010e307c2c28c450a2221ac0bc8df8810f004460f82850b0a009c00a827f0506082c1658035010e03a428881c881d300442c2827f002a082c0138283059606c401a8279199a02d4384828a80230044013827f0d4603a454c81791bc903a6008802704fe005408d810904fe067413c80e8823700bc4e64109850606c2008c02f002103be06f87ae802309e40084027804e17d42c5827f08de24a405a840d01be005437686e10ab6071466980ef1efe393a077c6d50dc2162c1f585970915009e9ea8b6f004e09fc077810900a103be05a858b24ce43d4323811f0e761b742fc85d516de009c874912d220e03bc00a827f044e067411a817b0236070c0e2827d0db6377208dc27f028a319c36d8dde8213162c87a80ef14222dbc0138ba9139903be13f80b516de4f5401387a8802b02d413f810901de1ea408d92a50286005497e83d10589005608d8283220e16342fc8143021203bc13f87a9254a09e47ac907d230e073c94a801500c9050e5b7811b84fe042407787a91fda461c08d86351e1e3cfc913411b8e7209fc017810901de1ea42c6827f23fe0a0c13c867d02360b1435b8f950af616a40e687fe823719f4009801d270e080a084c10902360b0c160801300320a0c13c8c16823709fc317862b21da18cc08487391e4a0a0c30384fb1cde507c434410996de0a0c2c682c3058204248154113801e08a2077c27f01de19d423790ec81df09fc8b4850d08ca168418281c5110e0fec82540e99226014205acb2304fe03a4237922f04e203bc13c8299016903be10580e9805e030e0008198816b05a4260816c813f04bc071830d01d101460178258807b418c15c82012501003e0ce800f04ea00f42c48290807b003c13a803d013e434414c867b00231eb44e6400f801e00940fc8051007a02d40cf809f04fe004486880c3050e0ad414c86c5149e19ec0d540c3807a003c04f802503f2014405a801103ee488c33d8234802309fc077903d104a34a41438011093a099c5b6838280a3027c00791df00a2082c97d409f807a2ed4007802503f209fc658858f139a027c05a922304ea1eb205ac19f0d8e0d4c50c82a70229027e131835d0569003e01e809f0226003c5da8089196227343d68263176a32c40dd40898d222ed413f8fc306f6194c7c5828709460cfc13282670d6a0222007c0c3001e4bec86880b50e6e400413a822a816b003c86892fb018600f41b2827520160a640e7809b26f9003e04f803d0186046c05a800f03f2067c3f281a0816b09fc2ef86050d160d92007c03d013e02d424e84830236050c0db81c70226307c13f882500220f1c00781a0838f147406e41b78d36182c7cf82bf0a92099c1319140828700f434d8113013e09fc15e85df09a2050c3058f9f057e152413186c2828706dc1e3411b807a1a4c061809f016a044c13f85750c0a182c41280110236127488082ee823700f4089827f013e030c05a86930aea182c41280110c0a21a408d8fa90579046e089803d04fe030c1af809f10d23ccc23080b50d26067c34d80911a6a02da061c113013e00f413f828704ce046c34d88250b12004c061944718ea1ac42f987c50e36205424e40c3807a044c08d827f04ae027c143826303a6001c0618d02823700f413f8113050e098c97d8c75062606ea089c03d04fe044c1a7903d0d5609dc9af92fb21a231d414c8a4f0659044e140803d02262ed418992228227027c1408d29093a40f413b803302964f2205ac4870169027e7f3831302363f7c4e690d10286027c12e873702260a620a1d0d125f6273484c8f9f0ec2098c80081ba823703bc01e409f8d3a4bec8688673013d044e13181ba818705440d0403d828600f432786571f160c4c0d0819f02360c5c1858675043e0494089935f19a2030c0a98cde8237068418987c71fbe))) (q (q (ReplayFast.packedGroup 6 0x1b347968038806f2ae436680db143a00e40238aef12ce015479181e902720114020803700a6299c033875f0eb61ef403887c315ee2bbc4eb804f04b6098c19b8ad280cf019c3bb86cd0072011c5778967008a2bdc2628af521d2275c343802680e343a47968d2f15ea1c440e7914f1d91019e4b38a1d1e46036c55c81390f221b3401c804700aa07a4577805314ce02dc0338401103a035457480a30c162bcc2da90830539019e06d80b7053e2ba43928af280a70da405b80a500a60354200909713ae05740be817f0f461ef40d040379572259c09c8f23143a036c045803714ce06ec029c75f0eb61ef47a981a0806f022c0228af701b6259c0f480550d9a00e40238aef143a02dc029875f0eba1d8c4288f4f108200dc013405381b602dc06680d1014e100414f8ae8809f057455c836901b61ff40968ff7014e0ea44668ae8808304e4020404592ce036c00a89a28083036c0f4811102ae2bdc013877110ae1dbc41e876b1e9e1b340238aef016e00de34389d721d2425c5798af5080200da01cc76d15d5009e0978a97004e104c1ee803181be00e2013ca8d248a252c25c929b025e005454d8a9721d2271454585c9095a2a1c8428a52803f003c9594015802a259c20c801f000200e200fc01f04fe00540068737146e009c66590d70a5207147d886f50d3a1acc02082ea804f00940368013001a009c4b38281083235243ef808d1245009e012806d04fe003451b80130e6e25ac65b88690dbe00ac2aa822312ce4d5c3398257057e024403383eb1a89007e00a80250026003439b801100421fbc37a801f0a5209b400084a712ce02341408d48803f003439b86a10cde004401086f5245e1fbc012806d002a259c20c896b0037003439b88690e361f7c88687c102d640640004015804a004c006873700ae130400f80110502005401086a30d421bd460f8675003614a40009213157e33fa00dc06d19a200c43a14015802a004402b800d0e6e006c7d880270d39010639b85890f89006e00a801f04e20c2427585290036100402b8013069e12bc25d8aeb0082033c553401b80361e9a00fc0570026007c1408001004a275c008804500da08fc29486ce808b00440068001004a275c0228bc11f6200bc04288ee808b003460f91d300622762020c001001a4d5c013cc1f19e1007e01289d7003710646fe8015802a1304009834f001a0d7c00d817904be05a408b801f0e1212bc0b8401f801e0c2418f80bf0272061a00dc013002a003c2608057004a009c00f8141152a102c06e811700362afc020806d006a08fc095818d19fe38cc1c688250f5d01066b7825119c1007e008800d003e4d5c98780ee804f1854009401f801a28dc02040158982015c012800d002a07ec0088a37095e007c013804181be02dc60f906d0e91009e012800d062201044ff401f8022003451b800f21323e7c13383710b7a0c446d1401b801e003439b86752419005601289de8027003400a827f0036004c3918bc0802b004c0068011003d004e39b800d002231d400d94470d6e008497d8011104a02ac105801304320cc453f400d8e6e1954329807f002a0114013804f0dd61bec48a852d0d6a167c007800d1d7a16b2027c0450c9a194c347810f1f160054029404580e2005403f8737008a042401386eb0df63dec5c7804f275e0222022c655004a01b4329807104ea0a0436c86ef0406011400a807f0c9a025c0878f8b009d025e38f867322e21a4417985e504b214645ea89cc80e300d400a807f05e607f40074045802a011432686531f16014e03f8655004a01b4027c2f3097605b2022c04f008a128c012865500da005403f81ef2126188a027c6550a5a0c4a022c65526d2005403f802500da07bc7cb8622802b013c00a86d70de21cdc06f910303be04d4339809719460114911404f802a1b5c378807f0caa009439b804f03be04d40368d7b00e21be48a18ca2809f005437686f10c9a194c32a802517b201b46bd804f0a3e1e0418a404f80fe00942598118802b01fc25d80150ca6193402780531f161bc42758025024e21d443b895512a625147b8813d01d1014e00a894b00fe129428f80150ca619340278bd90caa00945f28a93038e2a344e283e1025d00563268653009e3e2c5ec85fb0e3e01fc0128211002a04741a880530a3e02b425281c701a6042c065810701c204541b5815d075602a40da8499026e03b4203878281a701fc08e86530c9a013c5ec871f0de203cc0e481b501a62bea0e3c04f0e3e1bc43268025281a071c57641c980fe0474329864d009e2f6438f86f107c203cc58881c7836a034e24c8c6924b902b64b480e312ce0f844b74053802a0d4401282110c9a194c0278f8b17b21bc4275840b015a014c4b940ad897601fa029c97101c6251c43c887b12c21cd40e94015804a01fc00a84bb1255005601289d70c9a194c0278f8b03f62f641168014809f1b5c39b86f1009e194c0e4404f81a61b5c39b81df0ce601fc0128a91009e127c61e404f8dae1cdc0ef867301a60094084865322e204d425188bf0dda1bc403f864d0caa147c983804f09464a4c698940d026a128c45f87d7015a027c04681fd014239aa027d40d0a3e1bb4275805324e6013c3eb80ad038e07d47d184f9017641b20e3c09f083e500c3ad87fd0871042632a844281a71b5c39b81df0ce6) (ReplayFast.packedGroup 6 0x5b40bc81fb04be045c09f4009800600c413b803325b243ec92540038502025402e803d016e000c11782770066019c00c81d700ea209412282511cea05b40db85e9001231f200cc05d007a02dc00181ff006209dc0198f9f003201dc0a5943f1e8a4b64124864f21a101de018803305020a1404c90e92856416406e80770f0101d6140805d007a05b403a81f51c8101d60018281007a09dc5fb81790cea02546bd811703f64fcc12385b080cf017401e800303fe09dc0198281012a019c03a804d02f2078472040759af6091412882bb1a0605440b64067864a019a004c0091b85019e02e82811efe390202ec05d013200f405b8003006209dc0198281050a025403380391f3e00641cc802320b2216c20580dd00ee0bd403c8075004d01e65818b2901b22c7c1d5810280ef149422584e280eb489428383530bd22b5408a8ec5020614941d58ada807305e401c81d680cf01740188281012a0594060852b2861017601e80330502028444a826f037d00f600582811bd20a14019805d008209ec1388033014201e403b8173007a000c0188277050202542aa8553112a07745f6826f06963db479f872b0e321a6419784f70905017600181ff00620254138852b21d2487a01ec03300ba00f4020405d9bfa0a14702828125620c0401ec031212e09c201cc35304bd000e001819d0d5600c413b8033050200e49af8569007a0254241403d821a3ccc792943f1f9e09bc01e403980061aac14080950fba067a001c6ab050202540018d5d207a1bfc703922305b63582001c0951ac21aac703803300ba0a1470286ab09d21b24045828104ee00c4001809900fa00cc70286c90116377c033809500ea2bdc29b8e051802154c9dc81530fde00e2001c0a102ea000a045c825013608d450a400388c2377c344856310961d9c001814f062633c203acdb31bf601d470285cf0d92160c264851d22f620ac60080dd07ba0ed43f088291e2a3ccc6ff4067812a121a02ec2850d5600c42308277050203d201cd1b50bd20dd44d7403184ee00cc1408095006200e402e8099220a00949b983790b1e1504997865f22e218a4033886f01161ba41249149051d022e0eb825f02f2061c1a982b11c49019e997862926e62e3c37481d704be08240bc83531af5017601c80310b1e09dc0198281050a0254050814b00ba019c009808f011619843128627012e0cfc0d88f9f287e085412382490525025e37d8665015d022e355803080cf4dcc5f6889480bb0a0404a805c80730a04018803900260094033858f0066198407d8629012e14cc0454097804a05bc050403980ce09dc140808b09d200e46fe80970a6a45ec1344097812e00c40458067013900e6018808b012e019c2c7827700660a1401c809d832614c42c7932f14ba18a48e6408b8116025417940978116019c04a82f30a6213449de40398a7614cc26f86d701ba052c0b98def00723e5c3148bd90b2d022e01980950115023e0099068811700bc0458f8312d5022e01788252565019e018828100ce4acc0188033050202544128f831aa2004c501804b1bd1019e2c786ff04620c4c6ef8255140e01c48cc8f7f20de03ec08f4031806202549678067004a0a1401887331c09019e04b8285050209dc0188067011e0a1414082770062025c0338539164a37a2033c033012a1bf4a23808b029601040b98aeb25b2305c5fe8d6114d225ac1b5809d0a3e084408080a5029a065403389d8813b13ac5858b09179e040204bc095259e00c613b803305020a1404a8031012e07fc04e80a701462f940548d7b000e006407282a918220924635834a8147029c04a828104ee00c404b8033046600640518be50e32001c60890b6814f0254142828104ee00c404b9447002608cc051c29917ca091410a8f7f1add027604e8013013a511c0c2829917ca0ffc1228d6e813b2f943f58d7a812f00c404a81a5093a067c31f8d8d023a26c44f082a701cd00c601280950062061410481d7071205e2018c09704ee3e7c0184097812e0a0404a80a3004a004c04e817903f6057c0ac40a3812e0a041428095014e028c054c179037e069c0fd40a7812e09dc04a80b7014e3e7c0eb81790fca05b2053c40108163a040f984bd0441028e2008033016e0284020826f0426112204ec27700660a041428025288e052c96c4097961609dc0c28f9f035a02da047c3d5161d022600785c680ff0034078407185ca0274009932e80cf056c93a405b816e055202ac12500b6038a029ccb701ed013e13a8eb6808b023c0bb404180fa028201cc6030bc900de00686a280171e3c366800b006e244418f91bf049230ca01bc9671346036c01b89d70d0208f450e805915e602dc0058c8906fe2cbc57480150f9a3e1453380bb0c1616d44b3829d040a00e409d81bd0f62090c3c987710286009a01cc5b50ebe1e4412040378016052436681f112221cec87490e71d022ee4950913b02460c7c1d8400b8d9a002c4b3891121d21e9a005c03901b6002c00a891080171b3402389d715de05740f580db006e299c052800a806f1b3401b873b122100de02780370082244411e8aef016e37f406f8045285d013e4b386cd008e1e9a005cab9004e383c0058966808b1b3406d801515ee182c33981df13ae1a0426484ff210a42647cf8ad30f32096c13380c51e0e32fc2788be48083)) (q (ReplayFast.packedGroup 6 0x7a451381670f72204c7a781a502ba48e40a88180806f04945138a1d126607a4514800521d228ac4d881b30e5e17a42238b9a806707c40a2402d804e2004258402b84c600c200dc3571735001601680050aaa211c0028739003600ac00686d7006500ae0208045006e35bc0158005005a004401f873910d21a84048804327d2325a021c0050022147c01f8fed02961d3c1bb8458808300dc0158045000a006c01680110a3e155401f87391fda1c5c38f804310d21f0432d83670e121f6c0a593e900ed00de01580050036147c01f8739176a21a401b871f0d261f0433f8324806f001428f803f005a006c0158bb510d2011400885550e72010401b80c680831bdca2386b10c8207440f383ed136500ae01680050022006c022803f15d600ac020832500a600dc33f922680a700ac00d8011008a00fc5da8fed259a01ba020c0130d2600de140857511d64fa2015c045007e35bc1ff848d001a1d2a00dc03f1fda006c002805d005a004401b802b01be014c887801109de0c4c125909900822562029c02d000a00bc042401b800a00b400880370056006c9f4803b13b9006e016800501be00fc2008aeb00a600344c993571f86006a029c03f03b100de0228d6f006e014c01f807507fd014e0228d6f006e47cc8294045807e3fb45f24005800a00fc39c801300223a12018c009050d0016008802d01be016c00280311ae23fb401f806d050201145da808900a5016e00280311ae23fb401f806d049a01e41408045805a00fc040813280630014022800d263a1acc358807f0af2095c0448030808b001401f83250e8e375a002c045010600fc39c8005001a1c2407c805b0fc500160228083007e1ce4038800500b60ffa002c083000a46fc7bf40718106001408282ff1efd001603e800501f2412403e800500e216ac08d4005800a020e01f8fed07410016002800d1efd01f6002807d001a1b642b087390a9a1d844e6407d8e721bd43598a37000a06ac03c40058e724a5c00240718e7201f2002c0710606041439c86f502f600fc51b913b01060014181810508d6085c3f18cfc810701c418181050e72087403ec1ff1891001651b803f0e724654002876908d6020a038c6750cfe00fc9134045a58600fe294808b001600fc00483d6807f01f429480110e8e26ac39c855b038a002c04586510cb200b406f8bd9001a3fb47bf804500e23c4c6698303125a1eec82789cd007e2c4a045c07d0cb246ac004852904fe2ed401680df001a00741928239010202dc2e28105103e4c0a040c14710a501f67f68529286d01e606f802c80b71bd475e846a805b2cc47f6802f002200b402d800900da01e43a9854b0fbe11cc1ec8d2680b700b45988fed00da016a016d347002200b40048d47001501e6585841700da01e458584171a92023449180571a1d01e60d48d8280ef3fb464b85d080eb12ec4ba407186fa192c17f87d10a5241ba033c159009a3dfa030c35f010d017629480b080973e7c11d4049804a012459584c5004a25da024c02512ee009487484bb161d010622781a8807b17a470240338b0e0caa016c041004a00b40f68033033100b600686ed0de21b8c36b802d0a464e6483784d90b1e01c4330862b007901060168523001a354201eca65247500b677986f10dda003401e906f0a5e00b4143403d807a010432c8786808300f401986d70dc61e1c32893f507ee0202016c07d005900f628f8529001a048428f86f10dda0eca019c025017a1bc4376828711d61b8c3788ef30a4601c2016c02d050d007604a86ff176a2734060801d005201b401a812b01fe11f421d827f006642040054033803a01b423e8033007a3f5c9ad86ff176a09fc1f28985256500f600e806d006a163c09580fd00662e3c039863080673f7c2c78035171e007413f800d0066194401e8fa300822f645ae843b230e04ac12780ff0e4e01247a68141064a1ce477f8848809315c42d38273021e0a1a020c01d16ba00cc01a801d00820e3c21d82368083003401a8b8f003a0e4c2d38cc6807b003401a8b8f003a0754024918702560c9477f90e10172372a019c06d003b0074094847b004a2ed437f8b8f0b1e030487481f11fae0c943188f0f039a151c4e6401d8d8a009413f911f0cbe1a5c348803d003a439c2908769034625646f480330da5007600e8197004a197c01e86910d2e29745da80350dfe4cbc025847505ca070c2f5401d808200f4012865f0d221a5c2a18a5d22a21b145da827f006a163c9b98071009604c45a48287003a0fbc1ca8df28083009432f86910082012e01a80291779010601e8041034600cc0d180251bd2216c25b804a8083454c2d6803d804a197c3488035222a2ef401e81a321ce0aca01ec03502624454012865f0d222ef400786970a8629748a886c5176a09fc0ff8287003a1bfc0388395139900ce012858f27be2d22010ce070032307c010803102c5008600c8c1f0062357413a858900224b3c9658f831bf2167c03d85c3004248bc0198f3f12d500ce2bc80610bca0f9462140318b12094c28085c2803300bc959400980120a040018025006209dc0198285012a01040b98c17003200f4294827b281900f600482708033004c0128d7b1bda00640598ded1c0a0f2c0008dfc803338142948df1079e002a004c003004a09dc0198281012a052c0b98c170012) (q (ReplayFast.packedGroup 6 0x311400480110062001401a8017137e3baa001c009002200c40ff8005006a0004001801d00523e4402880070235000e001802f02364acc25a800b00020034045806e801b0004043400b8002021c00f40038012009c0179223096a0b5c00140098012002c017820b1399002e0048005006a000401781ff04ea003403a800b001e2eb49c08001007d003e0178009139900360028001003a1bcc028400b805e37e4004c00100160024017807b04ea01f404384b480170014000801d0de6197c028847b081e09d403e4009800200bc03d92b2800f103c49680411abd0016009800f005e00340028bb5139a0664008800903fe00040058b92800b0014013802f0002001c03d938103220b544834007801e0044004802f04b206644e685ed000d003e0178001256601ec6fc4005801a07fc017800104ea1bcc0078199139a01f40338015018600145c940158de250e427b400f800200343798018801b003c1298015001a009c01780c900c6006c00fc24503fa07fc044808500e201bc7998d5e801f0054013800d005e0004007807b27021284483400f805e00440008037096a488c016800e801b0034129801504ea00bc4e6807d003712d40008013010d003600a800d04ea00bc0008259139a12d44968a1100fa018497e40158042009a009c0050181003e16d8d6e801b00040ff802700420924622827500a600341af835d00c900361248001188a07fc2df802708ca005c32580011efe13d46b74001801a0004007801303964a442c3857d0b3e307c6fc40138002007a006c001001e003400983130315004e006803500023d8c351400d804e0004007802080030004129811b0002003402f801d006a09fc0ff92b3228a002400a8013244600dc0728079009200aa00ac001001a017c0048e6b256609fc130801d25f600d4013831f04ea063461f807d069a01a404782b100350036000825302360004013831f04fe00bc9598199001207fc0fe8245002a0034011922301ca002c0d74023801a18e4184834f04ea01f402d806900f204e4011803306ba023c35682b1155a0b7a019c07900b60d3c1088083009e045c17187b70ef61dc4343815700ae032a011c6971dba11a48e383f700e500569598199008a121c005c03b000f13bc05b4003805e4fc2000c001005e002400180d70ff5000e01793f10003008c2dd85bd002a004c013801100620004005804322e2000c124804d00d600ac39d803303821f540368007023a1232015c011008e0242000c015004e0044018825b0026008c2d7824903fa00040158081013e2b0402c8425051a17fc01e402b802200c42de867506fa1e340c790ec802b008c2de8011005609d4140824903fa013403f8055013e00541b28033008e012a015c0270022008c2de85bb0002001413a8281049207f4015873b0cea415c385811f21d900ae0408ac100b238142f485c08003008c01782490002020413840018cea46fc4d480008047008c00881fd03fe00bc018802b0072024c0208077005627344968ef108a62ee201cc02303fa004c017802b00ba19d410d9223139a4acc35285911da200e2011c02f04ea008c03e89cc804700bc015802318661592011c02306ba00bc015805d25fa1592011c14103fa07fc1408275005e00ac02e80231ffa0d9202ec0812565008e33a8677043a086c0118c111e3a023417c86490f6a2fcc3d74059958a25da023c06b010a01c421582ee808b003c0fe81ff0012434402282750026011c5f280e51af5011e5f1804700ba016c3f28078808b4344022805d00b61f9425b8079000a0162015c0510049002e015800a807f0a2401f406185120182025c04b001500e614480388127058400540878512021a032c28900c90136026800a8123024c005408f8512097a046c2890e81022e354800a81130aa400540858306002a041c28903f5020614481f480ff403c005407d8f5a002a03cc28903ad01de932800a80eb3334005407185fa002a037d30f001501ae84c800a80d30a240c34067851206c202ec2890309016e144816c80b30a240b440559f3e002a029c86b0015011e14e800a808b0a64005404384ce002a020c265001500f67a9879e806f488c25a86c904c1006e03480b68017002c8d18a728017251c013803700160104002806b14e229d4397810b03d212ec53490e90a3a270c01e801b14d900de4a38037095e29aa01bc10b0082251c0f4873b001600140358a7114ea1cbc9ad90e70ab6037c4e1803d038a12b498a8a5f07ca3fd45368037173501060dc8a6e8003000454f403f83c2009a00bc59d0c1a005a016c027005e00b418c830f0636038c01f8a5112be26b402682a5129100fe013845d007e0782016c02d00ce1172016c027174e03ac4d782a5061a00b453e804d15a100fe1848f7f042a096201ed1c10215009601e802500b2015200fc313003d00f601e85c7062616dc0898cf6807b0c4c0078cf0806f0d5c01340259f0e049449981e9144e287401e8a25004a28ac01b8a190d5a2d5c0c4403d944e00945158125006e286450e84ad136228a4874803c804b00dc50c8a29024a289c0028013144a0d3c01287351362056c58e800a806f00dc499819b144a12bc25d8a21008e287a01bca23006e00f650f84bb126500de51481a5144e287401b80b5144a00fc4d88361007a28aa01fc1251266) (ReplayFast.packedGroup 1 0x940098001001200bc013800300f62eb426e8005270234ac4834005800207fc00185bf175a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32089 : (runProg 6 (evenMask 217) (s32089,get4 s32089 0) p32089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h34 h36 h44 h76 h82 h86 h88 h90 h96 h98 h100 h102 h108 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s32089 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 (R u82 Z909 82) 86),Z5183,(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨Z2030,Z6128,Z2030,Z2030⟩,⟨(R u63 Z2826 63),(R (R (R Z7527 u34 34) u88 88) u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4148 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z5512 u90 90) u102 102),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R (R Z2184 u98 98) u108 108),(R (R Z6495 u34 34) u98 98),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3068,Z7716,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z440 65),Z4883,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,(R (R Z5730 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2359,Z6828,Z2359,Z2359⟩,(R u63 Z3237 63)⟩,⟨⟨Z693,(R (R Z5025 u76 76) u102 102),Z693,Z693⟩,⟨(R u36 Z1770 36),Z5845,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2543 49),(R (R Z7129 u34 34) u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3767,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,(R (R Z5262 u32 32) u96 96),Z961,Z961⟩,⟨(R u36 Z2047 36),Z6280,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u49 Z2921 49),Z7571,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z295 u102 102),Z4693,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1188,(R (R (R Z5556 u90 90) u102 102) u120 120),Z1188,Z1188⟩,⟨(R u44 (R u36 Z2244 36) 44),(R (R Z6547 u34 34) u98 98),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R Z3120 u108 108),(R (R Z7745 u34 34) u98 98),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z483,(R (R Z4912 u76 76) u102 102),Z483,Z483⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z5747 u32 32) u96 96) u120 120),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2378,Z6881,Z2378,Z2378⟩,(R u127 Z3258 127)⟩,⟨⟨Z715,(R Z5049 u76 76),Z715,Z715⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5865,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u113 Z2624 113),Z7340,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3831,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z993 u18 18),Z5299,(R Z993 u18 18),(R Z993 u18 18)⟩,⟨Z2108,(R Z6358 u88 88),Z2108,Z2108⟩,⟨Z2984,(R (R Z7633 u34 34) u98 98),Z2984,Z2984⟩⟩,⟨⟨Z359,Z4769,Z359,Z359⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R (R Z5605 u32 32) u96 96) u120 120),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6588,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u127 Z3166 127),(R (R Z7767 u34 34) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4935 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1491,(R Z5801 u102 102),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6981,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3318⟩,⟨⟨(R u15 Z741 15),Z5090,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1919 u102 102),Z6000,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2695 u120 120),Z7431,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3579⟩⟩,⟨⟨⟨Z179,Z3875,Z179,Z179⟩,⟨(R Z1048 u22 22),Z5449,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2136,Z6416,Z2136,Z2136⟩,⟨(R Z3015 u90 90),Z7671,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z392,(R (R Z4854 u32 32) u96 96),Z392,Z392⟩,⟨Z1311,(R (R Z5661 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2342,Z6741,Z2342,Z2342⟩,Z3214⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1536,Z5817,Z1536,Z1536⟩,⟨(R u49 Z2510 49),(R (R (R Z7085 u34 34) u88 88) u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3395⟩,⟨⟨Z758,(R (R (R Z5145 u32 32) u96 96) u120 120),Z758,Z758⟩,⟨Z2001,Z6068,Z2001,Z2001⟩,⟨(R u113 Z2744 113),(R Z7505 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3745,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z934,(R (R Z5211 u32 32) u96 96),Z934,Z934⟩,⟨Z2034,Z6140,Z2034,Z2034⟩,⟨(R u127 Z2850 127),(R Z7536 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z244,(R (R (R Z4520 u32 32) u96 96) u102 102),Z244,Z244⟩,⟨Z1129,(R Z5531 u90 90),Z1129,Z1129⟩,⟨Z2189,Z6528,Z2189,Z2189⟩,⟨(R u44 Z3087 44),Z7728,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4891 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1394,(R (R Z5734 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2363,Z6836,Z2363,Z2363⟩,(R u63 Z3244 63)⟩,⟨⟨Z697,(R Z5029 u76 76),Z697,Z697⟩,⟨Z1811,Z5849,Z1811,Z1811⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7134 u34 34) u98 98),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u81 81),(R (R Z5266 u32 32) u96 96),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2065,(R Z6296 u88 88),Z2065,Z2065⟩,⟨(R u113 Z2946 113),Z7587,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4737 u76 76) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5567 u90 90),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u44 Z2248 44),(R (R Z6557 u34 34) u98 98),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3124,(R (R Z7750 u34 34) u98 98),Z3124,Z3124⟩⟩,⟨⟨Z503,(R Z4917 u76 76),Z503,Z503⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z5751 u32 32) u96 96) u120 120),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2386,(R Z6947 u88 88),Z2386,Z2386⟩,(R u127 Z3262 127)⟩,⟨⟨Z719,(R Z5053 u76 76),Z719,Z719⟩,⟨Z1871,Z5956,Z1871,Z1871⟩,⟨(R u113 Z2635 113),(R (R Z7359 u34 34) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z1000 82),Z5306,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2115,(R (R (R Z6364 u34 34) u88 88) u98 98),Z2115,Z2115⟩,⟨Z2990,Z7640,Z2990,Z2990⟩⟩,⟨⟨Z370,(R (R Z4802 u32 32) u96 96),Z370,Z370⟩,⟨Z1289,(R Z5620 u102 102),Z1289,Z1289⟩,⟨Z2295,Z6695,Z2295,Z2295⟩,⟨Z3195,Z7852,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z557 79),(R Z4965 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1496,(R Z5805 u102 102),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6994 u34 34) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3326⟩,⟨⟨(R u79 Z745 79),(R Z5108 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1926,Z6032,Z1926,Z1926⟩,⟨(R (R Z2699 u100 100) u120 120),(R (R Z7450 u34 34) u98 98),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3595⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3880,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1057 86),(R (R Z5457 u32 32) u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2142,Z6448,Z2142,Z2142⟩,⟨(R u63 Z3025 63),Z7685,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4858 u32 32) u96 96),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1345,(R (R (R Z5717 u32 32) u96 96) u102 102),Z1345,Z1345⟩,⟨Z2347,Z6776,Z2347,Z2347⟩,Z3218⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5822,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),Z7096,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3432⟩,⟨⟨(R u15 Z763 15),(R Z5160 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2007,Z6100,Z2007,Z2007⟩,⟨Z2767,(R (R (R Z7512 u34 34) u88 88) u98 98),Z2767,Z2767⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,(R Z5222 u90 90),Z940,Z940⟩,⟨Z2039,Z6168,Z2039,Z2039⟩,⟨Z2871,(R Z7551 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4528 u32 32) u96 96),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1167,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1167,Z1167⟩,⟨Z2231,(R (R Z6536 u34 34) u98 98),Z2231,Z2231⟩,⟨Z3101,(R (R Z7733 u34 34) u98 98),Z3101,Z3101⟩⟩,⟨⟨Z459,(R Z4895 u120 120),Z459,Z459⟩,⟨Z1402,(R (R Z5738 u32 32) u96 96),Z1402,Z1402⟩,⟨Z2367,(R (R Z6842 u34 34) u98 98),Z2367,Z2367⟩,(R u127 Z3250 127)⟩,⟨⟨Z705,(R Z5038 u76 76),Z705,Z705⟩,⟨(R Z1815 u100 100),(R Z5857 u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2594,Z7157,Z2594,Z2594⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3814,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z975,(R (R Z5282 u102 102) u120 120),Z975,Z975⟩,⟨(R (R Z2080 u102 102) u120 120),Z6308,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u113 Z2955 113),(R (R Z7591 u34 34) u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4744 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1236,(R Z5573 u90 90),Z1236,Z1236⟩,⟨(R u44 Z2252 44),(R (R Z6562 u34 34) u98 98),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3151 127),(R (R Z7755 u34 34) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4923 u76 76) u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1468,(R Z5791 u102 102),Z1468,Z1468⟩,⟨(R Z2395 u102 102),(R Z6953 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u63 Z3267 63)⟩,⟨⟨Z723,(R (R Z5062 u32 32) u96 96),Z723,Z723⟩,⟨Z1894,Z5972,Z1894,Z1894⟩,⟨(R u36 Z2664 36),(R Z7400 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3563⟩⟩,⟨⟨⟨Z139,Z3860,Z139,Z139⟩,⟨(R u82 Z1010 82),Z5312,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2122,(R Z6388 u88 88),Z2122,Z2122⟩,⟨Z2997,(R (R Z7644 u34 34) u98 98),Z2997,Z2997⟩⟩,⟨⟨Z376,(R Z4822 u90 90),Z376,Z376⟩,⟨Z1295,Z5652,Z1295,Z1295⟩,⟨Z2326,Z6713,Z2326,Z2326⟩,Z3200⟩,⟨⟨(R u44 Z580 44),(R (R Z4973 u76 76) u90 90),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1506,(R Z5809 u102 102),Z1506,Z1506⟩,⟨Z2478,(R (R Z6999 u34 34) u98 98),Z2478,Z2478⟩,Z3372⟩,⟨⟨(R u79 Z749 79),(R (R Z5116 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1933,(R Z6046 u88 88),Z1933,Z1933⟩,⟨(R u49 Z2719 49),(R Z7489 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4008 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1069,(R (R (R Z5461 u32 32) u96 96) u120 120),Z1069,Z1069⟩,⟨(R u44 Z2149 44),Z6460,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3049 127),(R (R Z7690 u34 34) u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z406,(R Z4872 u102 102),Z406,Z406⟩,⟨Z1369,(R (R (R Z5721 u32 32) u96 96) u102 102),Z1369,Z1369⟩,⟨Z2351,(R (R (R Z6796 u34 34) u88 88) u98 98),Z2351,Z2351⟩,Z3222⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5829 u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2530 113),Z7111,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3437⟩,⟨⟨(R u79 Z788 79),(R Z5164 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2015,(R Z6114 u88 88),Z2015,Z2015⟩,⟨(R Z2778 u22 22),(R Z7518 u88 88),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z950,(R (R Z5247 u32 32) u96 96),Z950,Z950⟩,⟨(R u36 Z2043 36),(R (R Z6254 u34 34) u98 98),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2880,(R Z7565 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u86 Z281 86),(R (R (R Z4544 u32 32) u96 96) u120 120),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1177 u88 88),(R (R (R Z5540 u32 32) u90 90) u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2238 u108 108),(R (R Z6542 u34 34) u98 98),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3112,(R (R Z7740 u34 34) u98 98),Z3112,Z3112⟩⟩,⟨⟨Z472,Z4903,Z472,Z472⟩,⟨Z1409,(R (R Z5743 u32 32) u96 96),Z1409,Z1409⟩,⟨Z2371,(R (R Z6847 u34 34) u98 98),Z2371,Z2371⟩,(R u127 Z3254 127)⟩,⟨⟨Z710,(R Z5043 u76 76),Z710,Z710⟩,⟨(R u36 Z1825 36),(R Z5861 u120 120),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2610 49),(R Z7313 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z980,Z5294,Z980,Z980⟩,⟨Z2084,Z6336,Z2084,Z2084⟩,⟨Z2965,(R (R Z7596 u34 34) u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4757 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1274,(R (R (R Z5599 u32 32) u96 96) u102 102),Z1274,Z1274⟩,⟨(R u44 (R u36 Z2256 36) 44),(R (R Z6567 u34 34) u98 98),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u127 Z3162 127),(R (R Z7763 u34 34) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4931 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1478,(R Z5796 u102 102),Z1478,Z1478⟩,⟨(R Z2399 u102 102),Z6971,(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z731 15),Z5068,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1912,(R (R Z5990 u34 34) u98 98),Z1912,Z1912⟩,⟨Z2669,(R Z7410 u88 88),Z2669,Z2669⟩,Z3572⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3866,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1021 u88 88),Z5431,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2131,Z6408,Z2131,Z2131⟩,⟨Z3008,(R (R Z7649 u34 34) u98 98),Z3008,Z3008⟩⟩,⟨⟨Z380,(R (R (R Z4850 u32 32) u96 96) u102 102),Z380,Z380⟩,⟨Z1304,(R (R Z5657 u32 32) u96 96),Z1304,Z1304⟩,⟨Z2330,(R Z6734 u88 88),Z2330,Z2330⟩,Z3210⟩,⟨⟨Z618,(R (R (R Z4980 u32 32) u76 76) u96 96),Z618,Z618⟩,⟨(R (R Z1522 u22 22) u32 32),(R Z5813 u102 102),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R Z2502 u108 108),Z7057,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3380⟩,⟨⟨(R u79 Z753 79),(R (R Z5141 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1940,Z6060,Z1940,Z1940⟩,⟨(R u113 Z2733 113),(R Z7497 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z4077 u32 32) u76 76) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z5503 u120 120),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2169,Z6480,Z2169,Z2169⟩,⟨(R u127 Z3057 127),(R (R Z7696 u34 34) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4877,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1381,(R (R Z5725 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2355,(R (R Z6808 u34 34) u98 98),Z2355,Z2355⟩,Z3226⟩,⟨⟨Z689,(R (R Z5021 u76 76) u102 102),Z689,Z689⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5839,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),Z7117,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3455⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5175 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2025,Z6122,Z2025,Z2025⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R (R Z7522 u34 34) u88 88) u98 98),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5186,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u36 Z2031 36),(R (R Z6130 u34 34) u98 98),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u127 Z2846 127),(R (R (R Z7528 u34 34) u88 88) u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4328 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z5518 u90 90) u120 120),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R (R Z2186 u98 98) u108 108),(R (R Z6496 u34 34) u98 98),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3071,Z7717,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z441 65),Z4885,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1390,(R (R Z5731 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2360,(R (R Z6829 u34 34) u98 98),Z2360,Z2360⟩,(R u63 Z3238 63)⟩,⟨⟨Z694,(R (R (R Z5026 u76 76) u102 102) u120 120),Z694,Z694⟩,⟨Z1791,Z5846,Z1791,Z1791⟩,⟨(R u49 Z2546 49),(R (R Z7130 u34 34) u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3463⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3769,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z962,(R (R Z5263 u32 32) u96 96),Z962,Z962⟩,⟨(R u36 Z2048 36),Z6284,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u49 Z2932 49),Z7577,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z300,(R Z4721 u120 120),Z300,Z300⟩,⟨Z1189,(R (R Z5558 u90 90) u102 102),Z1189,Z1189⟩,⟨(R u44 Z2245 44),(R (R Z6548 u34 34) u98 98),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3121 u108 108),(R (R Z7746 u34 34) u98 98),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z484,(R Z4914 u76 76),Z484,Z484⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5748 u32 32) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2380,(R Z6887 u88 88),Z2380,Z2380⟩,(R u127 Z3259 127)⟩,⟨⟨Z716,(R Z5050 u76 76),Z716,Z716⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z5869 u120 120),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u113 Z2632 113),(R (R Z7343 u34 34) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3832,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z995,(R Z5300 u120 120),Z995,Z995⟩,⟨Z2110,(R Z6360 u88 88),Z2110,Z2110⟩,⟨Z2986,Z7634,Z2986,Z2986⟩⟩,⟨⟨Z365,(R (R Z4773 u32 32) u96 96),Z365,Z365⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5606 u32 32) u96 96),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u44 Z2261 44),Z6600,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3175,(R (R Z7768 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z551 79),(R Z4936 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1492,(R Z5802 u102 102),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6982 u34 34) u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3320⟩,⟨⟨(R u79 Z742 79),(R (R Z5091 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1920 u102 102),Z6004,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2696 u100 100) u120 120),(R (R Z7434 u34 34) u98 98),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3589⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3877,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u86 Z1051 86),Z5450,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u44 Z2137 44),Z6422,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z3016 u90 90),Z7672,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z394,(R (R Z4855 u32 32) u96 96),Z394,Z394⟩,⟨(R Z1314 u18 18),(R (R Z5662 u32 32) u96 96),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2343,Z6744,Z2343,Z2343⟩,Z3215⟩,⟨⟨(R u79 Z646 79),(R (R Z4993 u76 76) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u86 Z1546 86),Z5818,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2511 49),(R Z7091 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3397⟩,⟨⟨(R u15 Z759 15),(R (R Z5146 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2002,Z6069,Z2002,Z2002⟩,⟨(R u113 Z2745 113),(R Z7508 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3746,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,Z5216,Z935,Z935⟩,⟨(R u36 Z2035 36),Z6156,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2852 127),(R Z7545 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z247,(R (R Z4524 u32 32) u96 96),Z247,Z247⟩,⟨Z1130,(R (R (R (R Z5533 u32 32) u90 90) u96 96) u102 102),Z1130,Z1130⟩,⟨(R u44 Z2191 44),Z6532,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u44 Z3091 44),Z7729,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z450 65),Z4892,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1396,(R (R (R Z5735 u32 32) u96 96) u120 120),Z1396,Z1396⟩,⟨Z2364,(R (R Z6839 u34 34) u98 98),Z2364,Z2364⟩,(R u63 Z3247 63)⟩,⟨⟨Z702,(R Z5031 u76 76),Z702,Z702⟩,⟨(R Z1812 u100 100),(R Z5850 u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2572 113),(R (R Z7135 u34 34) u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u81 81),(R (R Z5267 u32 32) u96 96),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z6300,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2947 113),(R (R Z7588 u34 34) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z5568 u90 90),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨(R u44 Z2249 44),(R (R Z6558 u34 34) u98 98),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3127 63),(R (R Z7751 u34 34) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4918 u76 76) u120 120),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1447,(R (R Z5752 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2387,(R Z6948 u88 88),Z2387,Z2387⟩,(R u127 Z3263 127)⟩,⟨⟨Z720,(R (R Z5054 u76 76) u120 120),Z720,Z720⟩,⟨Z1873,Z5959,Z1873,Z1873⟩,⟨(R u113 Z2636 113),Z7380,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1004,Z5308,Z1004,Z1004⟩,⟨Z2116,(R Z6372 u88 88),Z2116,Z2116⟩,⟨Z2991,Z7641,Z2991,Z2991⟩⟩,⟨⟨Z372,(R (R (R Z4815 u32 32) u90 90) u96 96),Z372,Z372⟩,⟨Z1291,(R Z5621 u102 102),Z1291,Z1291⟩,⟨Z2300,Z6696,Z2300,Z2300⟩,Z3196⟩,⟨⟨(R Z562 u76 76),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1497,(R Z5806 u102 102),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6995 u34 34) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3335⟩,⟨⟨(R u79 Z746 79),(R Z5111 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1927,Z6040,Z1927,Z1927⟩,⟨Z2700,(R (R Z7451 u34 34) u98 98),Z2700,Z2700⟩,Z3596⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3881,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 Z1058 86),(R (R Z5458 u32 32) u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2143,Z6452,Z2143,Z2143⟩,⟨(R u63 Z3031 63),Z7687,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4869 u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1362,(R (R (R Z5718 u32 32) u96 96) u102 102),Z1362,Z1362⟩,⟨Z2348,(R (R Z6783 u34 34) u98 98),Z2348,Z2348⟩,Z3219⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5825 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),(R (R Z7097 u34 34) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3433⟩,⟨⟨(R u15 Z765 15),(R Z5161 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2009,Z6108,Z2009,Z2009⟩,⟨(R Z2775 u22 22),(R Z7513 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,(R (R (R Z5224 u32 32) u90 90) u96 96),Z941,Z941⟩,⟨Z2040,Z6244,Z2040,Z2040⟩,⟨Z2872,(R Z7556 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4532 u32 32) u96 96),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1168,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1168,Z1168⟩,⟨Z2235,(R (R Z6538 u34 34) u98 98),Z2235,Z2235⟩,⟨Z3106,(R (R Z7734 u34 34) u98 98),Z3106,Z3106⟩⟩,⟨⟨Z460,(R Z4898 u120 120),Z460,Z460⟩,⟨Z1403,(R (R Z5739 u32 32) u96 96),Z1403,Z1403⟩,⟨Z2368,(R (R Z6844 u34 34) u98 98),Z2368,Z2368⟩,(R u127 Z3251 127)⟩,⟨⟨Z706,(R (R Z5039 u76 76) u120 120),Z706,Z706⟩,⟨Z1817,Z5858,Z1817,Z1817⟩,⟨(R u49 Z2597 49),Z7167,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3514⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3816,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z976,(R Z5283 u102 102),Z976,Z976⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z6310 u34 34) u98 98),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u113 Z2956 113),(R (R Z7593 u34 34) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4747 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1259,(R (R Z5581 u90 90) u120 120),Z1259,Z1259⟩,⟨(R u44 (R u36 Z2253 36) 44),(R (R Z6563 u34 34) u98 98),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3152 127),(R (R Z7756 u34 34) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z4926 u32 32) u76 76) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1469,(R Z5792 u102 102),Z1469,Z1469⟩,⟨(R Z2396 u102 102),(R Z6955 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z726 15),(R Z5064 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1896,Z5980,Z1896,Z1896⟩,⟨Z2665,(R (R (R Z7401 u34 34) u88 88) u98 98),Z2665,Z2665⟩,Z3564⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R u82 Z1011 82),(R (R (R Z5420 u32 32) u90 90) u96 96),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2125,(R Z6396 u88 88),Z2125,Z2125⟩,⟨Z3002,(R (R Z7645 u34 34) u98 98),Z3002,Z3002⟩⟩,⟨⟨Z377,(R (R Z4823 u90 90) u120 120),Z377,Z377⟩,⟨Z1298,(R (R (R Z5654 u32 32) u96 96) u102 102),Z1298,Z1298⟩,⟨Z2327,Z6719,Z2327,Z2327⟩,Z3201⟩,⟨⟨(R u44 Z581 44),(R (R Z4975 u76 76) u90 90),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1507,(R Z5810 u102 102),Z1507,Z1507⟩,⟨Z2494,(R (R Z7000 u34 34) u98 98),Z2494,Z2494⟩,Z3373⟩,⟨⟨(R u79 Z750 79),(R Z5118 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1934,(R Z6048 u88 88),Z1934,Z1934⟩,⟨(R u113 Z2727 113),(R Z7490 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4024,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1075 u81 81),(R (R Z5462 u32 32) u96 96),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u44 Z2152 44),Z6466,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3050 127),(R (R Z7693 u34 34) u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4873 u102 102) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,(R (R (R (R Z5722 u32 32) u96 96) u102 102) u120 120),Z1370,Z1370⟩,⟨Z2352,(R Z6797 u88 88),Z2352,Z2352⟩,Z3223⟩,⟨⟨Z669,(R (R (R (R Z5009 u32 32) u76 76) u96 96) u120 120),Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5835 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),Z7114,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3451⟩,⟨⟨(R u79 Z793 79),Z5172,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2016,(R Z6116 u88 88),Z2016,Z2016⟩,⟨(R Z2779 u22 22),(R Z7519 u88 88),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z951,(R Z5249 u102 102),Z951,Z951⟩,⟨Z2044,(R (R Z6255 u34 34) u98 98),Z2044,Z2044⟩,⟨Z2883,(R Z7566 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4548 u32 32) u96 96),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1179 u88 88),(R (R (R Z5541 u32 32) u90 90) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2240 u108 108),(R (R Z6543 u34 34) u98 98),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3115,(R (R Z7741 u34 34) u98 98),Z3115,Z3115⟩⟩,⟨⟨Z475,(R Z4904 u76 76),Z475,Z475⟩,⟨Z1410,(R (R (R Z5744 u32 32) u96 96) u120 120),Z1410,Z1410⟩,⟨Z2372,Z6854,Z2372,Z2372⟩,(R u127 Z3255 127)⟩,⟨⟨Z711,(R (R Z5044 u76 76) u120 120),Z711,Z711⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5862,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2621 113),(R (R Z7322 u34 34) u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3827,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z987,(R Z5295 u120 120),Z987,Z987⟩,⟨Z2089,Z6344,Z2089,Z2089⟩,⟨Z2977,Z7608,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z346 79),Z4760,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1277,(R (R Z5600 u32 32) u96 96),Z1277,Z1277⟩,⟨(R u44 (R u36 Z2257 36) 44),(R (R Z6568 u34 34) u98 98),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u127 Z3163 127),(R (R Z7764 u34 34) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4932 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1479,(R Z5797 u102 102),Z1479,Z1479⟩,⟨(R Z2400 u102 102),(R (R Z6972 u34 34) u98 98),(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z734 15),Z5069,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1913,(R (R Z5991 u34 34) u98 98),Z1913,Z1913⟩,⟨Z2682,(R (R Z7413 u34 34) u98 98),Z2682,Z2682⟩,Z3574⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3868,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1023,(R (R Z5432 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2133,(R (R Z6410 u34 34) u98 98),Z2133,Z2133⟩,⟨Z3012,(R (R Z7650 u34 34) u98 98),Z3012,Z3012⟩⟩,⟨⟨Z383,(R (R Z4851 u32 32) u96 96),Z383,Z383⟩,⟨Z1307,(R (R Z5658 u32 32) u96 96),Z1307,Z1307⟩,⟨Z2331,Z6736,Z2331,Z2331⟩,Z3211⟩,⟨⟨(R u15 Z621 15),(R (R Z4982 u76 76) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1525 u22 22),(R (R Z5814 u102 102) u120 120),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2503 u108 108),(R Z7082 u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3392⟩,⟨⟨(R u79 Z754 79),(R (R Z5142 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1944,(R (R Z6062 u34 34) u98 98),Z1944,Z1944⟩,⟨(R u113 Z2738 113),(R Z7500 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z4079 u32 32) u76 76) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1110 86),(R Z5507 u120 120),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2172,Z6488,Z2172,Z2172⟩,⟨(R u127 Z3061 127),Z7702,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4879,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1382,(R (R Z5726 u32 32) u96 96),Z1382,Z1382⟩,⟨Z2356,Z6818,Z2356,Z2356⟩,Z3227⟩,⟨⟨Z690,(R (R Z5022 u76 76) u102 102),Z690,Z690⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5840 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),(R (R Z7118 u34 34) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3456⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5177,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2027,Z6123,Z2027,Z2027⟩,⟨Z2806,(R (R (R Z7523 u34 34) u88 88) u98 98),Z2806,Z2806⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3742,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,Z5189,Z917,Z917⟩,⟨Z2032,(R (R Z6131 u34 34) u98 98),Z2032,Z2032⟩,⟨(R u127 Z2847 127),(R (R (R Z7529 u34 34) u88 88) u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4380 u32 32) u90 90) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z5520 u90 90),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R Z2187 u98 98),Z6519,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u44 Z3085 44),Z7719,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4886 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,(R (R Z5732 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2361,Z6830,Z2361,Z2361⟩,(R u63 Z3239 63)⟩,⟨⟨Z695,(R (R Z5027 u76 76) u102 102),Z695,Z695⟩,⟨Z1808,(R Z5847 u120 120),Z1808,Z1808⟩,⟨(R u113 Z2568 113),(R (R Z7131 u34 34) u98 98),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3771,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u81 81),(R (R Z5264 u32 32) u96 96),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u36 Z2049 36),Z6288,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2940 113),(R (R Z7578 u34 34) u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4733 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1192,(R Z5562 u90 90),Z1192,Z1192⟩,⟨(R u44 Z2246 44),(R (R Z6555 u34 34) u98 98),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3122 u108 108),(R (R Z7747 u34 34) u98 98),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z485,(R Z4915 u76 76),Z485,Z485⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5749 u32 32) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2381,Z6889,Z2381,Z2381⟩,(R u127 Z3260 127)⟩,⟨⟨Z717,(R (R Z5051 u76 76) u120 120),Z717,Z717⟩,⟨(R u36 Z1837 36),(R Z5870 u120 120),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2633 113),Z7349,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 Z998 82),Z5302,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2112,(R (R (R Z6362 u34 34) u88 88) u98 98),Z2112,Z2112⟩,⟨Z2988,Z7636,Z2988,Z2988⟩⟩,⟨⟨Z366,Z4777,Z366,Z366⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5607 u32 32) u96 96),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6608,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3177,Z7828,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4952 u76 76) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1494,(R Z5803 u102 102),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6992 u34 34) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3324⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1922 u102 102),Z6016,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2697 u100 100),(R (R Z7444 u34 34) u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3878,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 Z1052 86),(R Z5451 u120 120),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u44 Z2139 44),Z6436,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z3017 u90 90),Z7683,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z397,(R (R (R Z4856 u32 32) u96 96) u120 120),Z397,Z397⟩,⟨Z1341,(R Z5674 u102 102),Z1341,Z1341⟩,⟨Z2344,Z6768,Z2344,Z2344⟩,Z3216⟩,⟨⟨(R u79 Z647 79),(R (R Z4999 u76 76) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5819,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2515 49),(R Z7094 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3399⟩,⟨⟨(R u15 Z760 15),(R (R Z5147 u32 32) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2004,Z6088,Z2004,Z2004⟩,⟨Z2750,(R Z7509 u88 88),Z2750,Z2750⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3747,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z938,Z5218,Z938,Z938⟩,⟨(R u36 Z2036 36),Z6158,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2855 u120 120),(R Z7549 u88 88),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z262,(R (R Z4525 u32 32) u96 96),Z262,Z262⟩,⟨Z1153,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1153,Z1153⟩,⟨Z2229,(R (R Z6534 u34 34) u98 98),Z2229,Z2229⟩,⟨Z3093,Z7730,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z452 65),Z4893,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1397,(R (R Z5736 u32 32) u96 96),Z1397,Z1397⟩,⟨Z2365,(R (R Z6840 u34 34) u98 98),Z2365,Z2365⟩,(R u127 Z3248 127)⟩,⟨⟨Z703,(R (R Z5033 u76 76) u120 120),Z703,Z703⟩,⟨(R Z1813 u100 100),Z5853,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z7136 u34 34) u98 98),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z969 u81 81),(R Z5278 u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6304,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u113 Z2952 113),(R (R Z7589 u34 34) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4742 u76 76) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1205 u22 22),(R (R Z5569 u90 90) u120 120),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 (R u36 Z2250 36) 44),(R (R Z6559 u34 34) u98 98),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u63 Z3128 63),(R (R Z7752 u34 34) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4920 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1452,(R Z5789 u102 102),Z1452,Z1452⟩,⟨Z2390,(R (R (R Z6949 u34 34) u88 88) u98 98),Z2390,Z2390⟩,(R u63 Z3265 63)⟩,⟨⟨Z721,(R (R Z5055 u76 76) u120 120),Z721,Z721⟩,⟨Z1892,Z5960,Z1892,Z1892⟩,⟨Z2645,Z7382,Z2645,Z2645⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1005,Z5309,Z1005,Z1005⟩,⟨Z2119,(R Z6374 u88 88),Z2119,Z2119⟩,⟨Z2992,Z7642,Z2992,Z2992⟩⟩,⟨⟨Z374,(R (R Z4817 u90 90) u102 102),Z374,Z374⟩,⟨Z1292,(R Z5623 u102 102),Z1292,Z1292⟩,⟨Z2318,Z6700,Z2318,Z2318⟩,Z3197⟩,⟨⟨(R u44 Z569 44),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1499,(R Z5807 u102 102),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6997 u34 34) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3341⟩,⟨⟨(R u79 Z747 79),(R (R Z5112 u90 90) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1928,Z6042,Z1928,Z1928⟩,⟨(R u49 Z2706 49),Z7464,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3598⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3882,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u86 Z1059 86),(R (R Z5459 u32 32) u96 96),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2146,(R (R Z6454 u34 34) u98 98),Z2146,Z2146⟩,⟨(R u63 Z3037 63),(R (R Z7688 u34 34) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4870 u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1364,(R (R (R Z5719 u32 32) u96 96) u102 102),Z1364,Z1364⟩,⟨Z2349,(R Z6794 u88 88),Z2349,Z2349⟩,Z3220⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5826,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),Z7107,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3434⟩,⟨⟨(R u15 Z767 15),(R (R Z5162 u102 102) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2010,Z6110,Z2010,Z2010⟩,⟨(R Z2776 u22 22),(R Z7514 u88 88),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z948,(R Z5234 u90 90),Z948,Z948⟩,⟨(R u36 Z2041 36),Z6248,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2875,(R Z7562 u88 88),Z2875,Z2875⟩⟩,⟨⟨Z275,(R (R Z4536 u32 32) u96 96),Z275,Z275⟩,⟨Z1174,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1174,Z1174⟩,⟨(R Z2236 u108 108),(R (R Z6539 u34 34) u98 98),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3108,(R (R Z7738 u34 34) u98 98),Z3108,Z3108⟩⟩,⟨⟨Z462,Z4899,Z462,Z462⟩,⟨Z1404,(R (R (R Z5740 u32 32) u96 96) u120 120),Z1404,Z1404⟩,⟨Z2369,(R (R Z6845 u34 34) u98 98),Z2369,Z2369⟩,(R u127 Z3252 127)⟩,⟨⟨Z708,(R Z5040 u76 76),Z708,Z708⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5859,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2598 49),(R Z7308 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3817,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z977,(R Z5284 u102 102),Z977,Z977⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R Z6311 u34 34) u98 98),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2958 113),(R (R Z7594 u34 34) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4748 u76 76) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1260,(R Z5583 u90 90),Z1260,Z1260⟩,⟨(R u44 Z2254 44),(R (R Z6564 u34 34) u98 98),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3153 127),(R (R Z7757 u34 34) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4928 u76 76) u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1470,(R Z5794 u102 102),Z1470,Z1470⟩,⟨Z2397,(R (R Z6961 u34 34) u98 98),Z2397,Z2397⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z728 15),Z5066,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1897,Z5984,Z1897,Z1897⟩,⟨(R u36 Z2666 36),(R Z7404 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3566⟩⟩,⟨⟨⟨Z158,Z3862,Z158,Z158⟩,⟨(R u82 Z1012 82),(R (R Z5428 u90 90) u120 120),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2128,Z6403,Z2128,Z2128⟩,⟨Z3003,(R (R Z7646 u34 34) u98 98),Z3003,Z3003⟩⟩,⟨⟨Z378,(R (R Z4827 u32 32) u96 96),Z378,Z378⟩,⟨Z1300,(R (R Z5655 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2328,(R (R Z6721 u34 34) u98 98),Z2328,Z2328⟩,Z3208⟩,⟨⟨(R u44 Z585 44),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1510,(R (R Z5811 u102 102) u120 120),Z1510,Z1510⟩,⟨Z2495,Z7014,Z2495,Z2495⟩,Z3376⟩,⟨⟨(R u79 Z751 79),(R (R Z5127 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1938,Z6052,Z1938,Z1938⟩,⟨(R u113 Z2731 113),(R (R (R Z7491 u34 34) u88 88) u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4065 u76 76) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z5463 u32 32) u96 96),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2155,Z6468,Z2155,Z2155⟩,⟨(R u127 Z3051 127),(R (R Z7694 u34 34) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4874 u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1371,(R (R (R Z5723 u32 32) u96 96) u102 102),Z1371,Z1371⟩,⟨Z2353,(R Z6802 u88 88),Z2353,Z2353⟩,Z3224⟩,⟨⟨Z671,(R (R (R Z5010 u32 32) u76 76) u96 96),Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5836 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),Z7115,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3452⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5173,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2022,Z6119,Z2022,Z2022⟩,⟨(R u86 Z2788 86),(R Z7520 u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z952,(R (R (R Z5259 u32 32) u96 96) u102 102),Z952,Z952⟩,⟨Z2045,(R (R Z6256 u34 34) u98 98),Z2045,Z2045⟩,⟨Z2884,Z7567,Z2884,Z2884⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4552 u32 32) u96 96),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1180 u88 88),(R (R Z5552 u90 90) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2241,(R (R Z6544 u34 34) u98 98),Z2241,Z2241⟩,⟨(R Z3118 u108 108),(R (R Z7742 u34 34) u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z478,(R Z4906 u76 76),Z478,Z478⟩,⟨Z1414,(R (R Z5745 u32 32) u96 96),Z1414,Z1414⟩,⟨Z2375,Z6868,Z2375,Z2375⟩,(R u127 Z3256 127)⟩,⟨⟨Z712,(R Z5045 u76 76),Z712,Z712⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5863 u120 120),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2622 113),Z7332,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z988,Z5296,Z988,Z988⟩,⟨Z2095,(R Z6352 u88 88),Z2095,Z2095⟩,⟨Z2978,Z7617,Z2978,Z2978⟩⟩,⟨⟨Z353,Z4761,Z353,Z353⟩,⟨Z1280,(R (R Z5601 u32 32) u96 96),Z1280,Z1280⟩,⟨(R u44 Z2258 44),Z6572,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3164 127),(R (R Z7765 u34 34) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4933 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1480,(R Z5798 u102 102),Z1480,Z1480⟩,⟨Z2401,Z6975,Z2401,Z2401⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R u15 Z735 15),Z5072,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1917,(R (R Z5992 u34 34) u98 98),Z1917,Z1917⟩,⟨Z2688,Z7423,Z2688,Z2688⟩,Z3575⟩⟩,⟨⟨⟨Z162,Z3873,Z162,Z162⟩,⟨(R Z1044 u22 22),(R Z5440 u120 120),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2134,(R (R Z6411 u34 34) u98 98),Z2134,Z2134⟩,⟨(R Z3013 u90 90),(R (R Z7651 u34 34) u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z386,(R (R Z4852 u32 32) u96 96),Z386,Z386⟩,⟨(R Z1309 u18 18),(R (R Z5659 u32 32) u96 96),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2339,Z6737,Z2339,Z2339⟩,Z3212⟩,⟨⟨(R u15 Z622 15),(R (R Z4988 u76 76) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1534 86),(R (R Z5815 u102 102) u120 120),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2504,(R Z7083 u88 88),Z2504,Z2504⟩,Z3393⟩,⟨⟨(R u79 Z755 79),(R (R Z5143 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1977,(R (R Z6063 u34 34) u98 98),Z1977,Z1977⟩,⟨(R u113 Z2739 113),(R Z7501 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z4080 u32 32) u76 76) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1111 86),Z5508,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2181,Z6492,Z2181,Z2181⟩,⟨(R u127 Z3062 127),Z7708,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4881,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1387,(R (R Z5728 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2357,(R (R Z6819 u34 34) u98 98),Z2357,Z2357⟩,Z3228⟩,⟨⟨Z691,(R (R Z5023 u76 76) u102 102),Z691,Z691⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5841,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7127,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3458⟩,⟨⟨(R u86 (R u82 Z902 82) 86),Z5179,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2028,Z6124,Z2028,Z2028⟩,⟨(R u63 Z2814 63),(R (R (R Z7524 u34 34) u88 88) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3743,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z922,Z5210,Z922,Z922⟩,⟨Z2033,(R (R Z6132 u34 34) u98 98),Z2033,Z2033⟩,⟨(R u127 Z2849 127),(R (R (R Z7530 u34 34) u88 88) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4472 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R (R Z5521 u32 32) u90 90) u96 96),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R (R Z2188 u98 98) u108 108),Z6520,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3086,Z7727,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z447 65),Z4888,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,(R (R Z5733 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2362,Z6832,Z2362,Z2362⟩,(R u63 Z3241 63)⟩,⟨⟨Z696,(R (R Z5028 u76 76) u102 102),Z696,Z696⟩,⟨Z1809,Z5848,Z1809,Z1809⟩,⟨(R u113 Z2569 113),(R (R Z7133 u34 34) u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z965 u81 81),(R (R (R Z5265 u32 32) u96 96) u120 120),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2050,Z6292,Z2050,Z2050⟩,⟨(R u113 Z2943 113),Z7581,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4734 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1201,(R Z5566 u90 90),Z1201,Z1201⟩,⟨(R u44 (R u36 Z2247 36) 44),(R (R Z6556 u34 34) u98 98),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R Z3123 u108 108),(R (R Z7748 u34 34) u98 98),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z492,(R Z4916 u76 76),Z492,Z492⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z5750 u32 32) u96 96) u120 120),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2384,(R (R Z6891 u34 34) u98 98),Z2384,Z2384⟩,(R u127 Z3261 127)⟩,⟨⟨Z718,(R Z5052 u76 76),Z718,Z718⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5872 u120 120),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u113 Z2634 113),(R (R Z7355 u34 34) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3845,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z999 82),(R Z5304 u120 120),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2113,(R (R (R Z6363 u34 34) u88 88) u98 98),Z2113,Z2113⟩,⟨Z2989,Z7639,Z2989,Z2989⟩⟩,⟨⟨Z369,Z4783,Z369,Z369⟩,⟨(R Z1287 u81 81),(R Z5619 u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u44 Z2265 44),Z6667,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3194,Z7831,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4955 u32 32) u76 76) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1495,(R (R Z5804 u102 102) u120 120),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6993 u34 34) u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3325⟩,⟨⟨(R u79 Z744 79),(R (R Z5106 u90 90) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1923,Z6030,Z1923,Z1923⟩,⟨(R (R Z2698 u100 100) u120 120),(R (R Z7446 u34 34) u98 98),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3593⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3879,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u86 Z1053 86),(R (R (R Z5455 u32 32) u96 96) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u44 Z2140 44),Z6444,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3024 63),Z7684,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4857 u32 32) u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1343,(R Z5678 u102 102),Z1343,Z1343⟩,⟨Z2345,(R (R Z6769 u34 34) u98 98),Z2345,Z2345⟩,Z3217⟩,⟨⟨(R u79 Z648 79),(R (R (R (R Z5003 u32 32) u76 76) u96 96) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5820 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),Z7095,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3418⟩,⟨⟨(R u15 Z762 15),(R Z5158 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2006,Z6096,Z2006,Z2006⟩,⟨Z2753,(R Z7511 u88 88),Z2753,Z2753⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z939,Z5220,Z939,Z939⟩,⟨Z2038,Z6164,Z2038,Z2038⟩,⟨Z2863,(R Z7550 u88 88),Z2863,Z2863⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4527 u32 32) u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1154,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1154,Z1154⟩,⟨Z2230,(R (R Z6535 u34 34) u98 98),Z2230,Z2230⟩,⟨Z3099,Z7732,Z3099,Z3099⟩⟩,⟨⟨Z455,Z4894,Z455,Z455⟩,⟨Z1398,(R (R Z5737 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2366,(R (R Z6841 u34 34) u98 98),Z2366,Z2366⟩,(R u127 Z3249 127)⟩,⟨⟨Z704,(R Z5037 u76 76),Z704,Z704⟩,⟨(R Z1814 u100 100),Z5855,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7143,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3813,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z970,(R Z5281 u102 102),Z970,Z970⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6306,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2953 113),(R (R Z7590 u34 34) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4743 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1235,(R Z5571 u90 90),Z1235,Z1235⟩,⟨(R u44 (R u36 Z2251 36) 44),(R (R Z6560 u34 34) u98 98),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u63 Z3140 63),(R (R Z7753 u34 34) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4922 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1454,(R Z5790 u102 102),Z1454,Z1454⟩,⟨Z2393,(R Z6951 u88 88),Z2393,Z2393⟩,(R u63 Z3266 63)⟩,⟨⟨Z722,(R Z5056 u76 76),Z722,Z722⟩,⟨Z1893,Z5968,Z1893,Z1893⟩,⟨Z2647,(R Z7399 u88 88),Z2647,Z2647⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1006,(R Z5311 u120 120),Z1006,Z1006⟩,⟨Z2121,(R Z6380 u88 88),Z2121,Z2121⟩,⟨Z2994,(R (R Z7643 u34 34) u98 98),Z2994,Z2994⟩⟩,⟨⟨Z375,(R Z4819 u90 90),Z375,Z375⟩,⟨Z1294,(R Z5650 u120 120),Z1294,Z1294⟩,⟨Z2319,Z6712,Z2319,Z2319⟩,Z3199⟩,⟨⟨Z579,(R (R Z4972 u76 76) u90 90),Z579,Z579⟩,⟨Z1500,(R (R Z5808 u102 102) u120 120),Z1500,Z1500⟩,⟨Z2454,(R (R Z6998 u34 34) u98 98),Z2454,Z2454⟩,Z3357⟩,⟨⟨(R u79 Z748 79),(R Z5114 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1932,Z6044,Z1932,Z1932⟩,⟨(R u49 Z2707 49),Z7473,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3613⟩⟩,⟨⟨⟨Z194,Z3886,Z194,Z194⟩,⟨Z1063,(R (R Z5460 u32 32) u96 96),Z1063,Z1063⟩,⟨(R u44 Z2148 44),(R (R Z6455 u34 34) u98 98),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3045 127),(R (R Z7689 u34 34) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4871 u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1366,(R (R (R Z5720 u32 32) u96 96) u102 102),Z1366,Z1366⟩,⟨Z2350,(R Z6795 u88 88),Z2350,Z2350⟩,Z3221⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5827,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),(R (R Z7108 u34 34) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3436⟩,⟨⟨(R u79 Z786 79),(R Z5163 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2013,Z6112,Z2013,Z2013⟩,⟨(R Z2777 u22 22),(R Z7515 u88 88),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z949,(R (R Z5236 u32 32) u96 96),Z949,Z949⟩,⟨(R u36 Z2042 36),Z6252,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2878,(R Z7563 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4540 u32 32) u96 96),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1176 u88 88),(R (R (R (R Z5539 u32 32) u90 90) u96 96) u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2237 u108 108),(R (R Z6540 u34 34) u98 98),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3110,(R (R Z7739 u34 34) u98 98),Z3110,Z3110⟩⟩,⟨⟨Z471,(R Z4901 u120 120),Z471,Z471⟩,⟨Z1408,(R (R Z5741 u32 32) u96 96),Z1408,Z1408⟩,⟨Z2370,(R (R Z6846 u34 34) u98 98),Z2370,Z2370⟩,(R u127 Z3253 127)⟩,⟨⟨Z709,(R Z5041 u76 76),Z709,Z709⟩,⟨(R u36 Z1824 36),(R Z5860 u120 120),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2609 49),(R Z7309 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3519⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨Z979,Z5292,Z979,Z979⟩,⟨Z2083,(R (R Z6312 u34 34) u98 98),Z2083,Z2083⟩,⟨Z2961,(R (R Z7595 u34 34) u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z343 79),(R Z4754 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1273,(R (R Z5587 u32 32) u96 96),Z1273,Z1273⟩,⟨(R u44 Z2255 44),(R (R Z6566 u34 34) u98 98),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3154 127),(R (R Z7758 u34 34) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z512,(R Z4930 u76 76),Z512,Z512⟩,⟨Z1471,(R Z5795 u102 102),Z1471,Z1471⟩,⟨(R Z2398 u102 102),Z6968,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z730 15),Z5067,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1911,Z5988,Z1911,Z1911⟩,⟨(R u36 Z2667 36),(R Z7407 u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3569⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3863,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1016,(R Z5430 u90 90),Z1016,Z1016⟩,⟨Z2130,Z6407,Z2130,Z2130⟩,⟨Z3005,(R (R Z7648 u34 34) u98 98),Z3005,Z3005⟩⟩,⟨⟨Z379,(R (R Z4838 u32 32) u96 96),Z379,Z379⟩,⟨Z1301,(R (R Z5656 u32 32) u96 96),Z1301,Z1301⟩,⟨Z2329,Z6722,Z2329,Z2329⟩,Z3209⟩,⟨⟨Z586,(R (R Z4978 u76 76) u90 90),Z586,Z586⟩,⟨Z1519,(R Z5812 u102 102),Z1519,Z1519⟩,⟨(R Z2501 u108 108),Z7021,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3378⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5139 u32 32) u96 96) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1939,Z6056,Z1939,Z1939⟩,⟨(R u113 Z2732 113),(R Z7494 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4067 u76 76) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5500 u120 120),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2168,Z6472,Z2168,Z2168⟩,⟨(R u127 Z3056 127),(R (R Z7695 u34 34) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4876,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1375,(R (R (R Z5724 u32 32) u96 96) u102 102),Z1375,Z1375⟩,⟨Z2354,(R Z6803 u88 88),Z2354,Z2354⟩,Z3225⟩,⟨⟨Z688,(R (R (R Z5011 u32 32) u76 76) u96 96),Z688,Z688⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5838,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2534 113),Z7116,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3454⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5174,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2024,Z6120,Z2024,Z2024⟩,⟨(R u86 Z2797 86),(R Z7521 u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3765,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z960,(R (R Z5261 u32 32) u96 96),Z960,Z960⟩,⟨Z2046,Z6260,Z2046,Z2046⟩,⟨(R u49 Z2920 49),(R (R Z7568 u34 34) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4596 u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1181,(R (R Z5555 u90 90) u102 102),Z1181,Z1181⟩,⟨(R u44 Z2243 44),(R (R Z6546 u34 34) u98 98),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3119,(R (R Z7744 u34 34) u98 98),Z3119,Z3119⟩⟩,⟨⟨Z482,(R (R (R Z4910 u32 32) u76 76) u96 96),Z482,Z482⟩,⟨Z1429,(R (R Z5746 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2377,Z6878,Z2377,Z2377⟩,(R u127 Z3257 127)⟩,⟨⟨Z714,(R Z5047 u76 76),Z714,Z714⟩,⟨(R u36 Z1828 36),Z5864,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2623 113),Z7336,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,Z5297,Z989,Z989⟩,⟨Z2104,(R Z6356 u88 88),Z2104,Z2104⟩,⟨Z2981,Z7630,Z2981,Z2981⟩⟩,⟨⟨Z356,Z4762,Z356,Z356⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5604 u32 32) u96 96),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6576,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u127 Z3165 127),(R (R Z7766 u34 34) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4934 u76 76) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1490,(R Z5800 u102 102),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6978,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3317⟩,⟨⟨(R u15 Z739 15),(R Z5088 u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1918 u102 102),Z5996,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z7424 u34 34) u98 98),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3578⟩⟩,⟨⟨⟨Z173,Z3874,Z173,Z173⟩,⟨(R Z1046 u22 22),(R (R Z5443 u32 32) u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2135,(R (R Z6412 u34 34) u98 98),Z2135,Z2135⟩,⟨(R Z3014 u90 90),Z7670,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z390,(R (R Z4853 u32 32) u96 96),Z390,Z390⟩,⟨(R Z1310 u18 18),(R (R (R Z5660 u32 32) u96 96) u120 120),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2340,(R (R Z6738 u34 34) u98 98),Z2340,Z2340⟩,Z3213⟩,⟨⟨(R u15 Z634 15),(R Z4990 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u86 Z1535 86),(R Z5816 u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2505 u108 108),(R Z7084 u88 88),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3394⟩,⟨⟨(R u79 Z757 79),(R (R Z5144 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1998,(R (R Z6064 u34 34) u98 98),Z1998,Z1998⟩,⟨(R u113 Z2743 113),(R (R (R Z7502 u34 34) u88 88) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4112 u76 76) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1112 86),(R (R (R Z5510 u32 32) u90 90) u96 96),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R (R Z2183 u98 98) u108 108),(R (R Z6494 u34 34) u98 98),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u127 Z3063 127),Z7715,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4882,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1388,(R (R (R Z5729 u32 32) u96 96) u120 120),Z1388,Z1388⟩,⟨Z2358,Z6822,Z2358,Z2358⟩,Z3229⟩,⟨⟨Z692,(R (R Z5024 u76 76) u102 102),Z692,Z692⟩,⟨Z1765,Z5843,Z1765,Z1765⟩,⟨(R u49 Z2542 49),(R (R Z7128 u34 34) u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3460⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R Z5180 u120 120),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2029,Z6126,Z2029,Z2029⟩,⟨(R u63 Z2815 63),(R (R (R Z7525 u34 34) u88 88) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32089 ok32089)
