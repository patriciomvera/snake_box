import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s20108 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1004411577950584844) (lf 57349) (lf 57349)) (node (lf 102816619585683) (lf 6936642381429482881036) (lf 102816619585683) (lf 102816619585683)) (node (lf 16175194287) (lf 9002857882564526833714) (lf 16175194287) (lf 16175194287)) (lf 3383707)) (node (node (lf 9731956875) (lf 111063492804656) (lf 9731956875) (lf 9731956875)) (node (lf 532543) (lf 118756651892748) (lf 532543) (lf 532543)) (node (lf 1153058410180837560) (lf 945859282015502396) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 864776894657298456)) (node (node (lf 963870385950048390) (lf 122609505992784) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 131405532717255) (lf 81370840530964) (lf 131405532717255) (lf 131405532717255)) (lf 17249018049) (lf 9150566931048665137180)) (node (node (lf 6509830173) (lf 747672312182259720) (lf 6509830173) (lf 6509830173)) (node (lf 1826911) (lf 972891880130478122) (lf 1826911) (lf 1826911)) (lf 3547567) (lf 138555109113976))) (node (node (node (lf 1105927) (lf 1098955282677751820) (lf 1105927) (lf 1105927)) (node (lf 135802102669491) (lf 6789167508031340363788) (lf 135802102669491) (lf 135802102669491)) (node (lf 7718199347) (lf 846777891189915704) (lf 7718199347) (lf 7718199347)) (lf 1966115)) (node (node (lf 44533509398537) (lf 1098976173398417458) (lf 44533509398537) (lf 44533509398537)) (node (lf 1153027620231151800) (lf 765693307761541140) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2072701) (lf 909835983628353606) (lf 2072701) (lf 2072701)) (lf 13825064984)) (node (node (lf 12550627475) (lf 14497079400) (lf 12550627475) (lf 12550627475)) (node (lf 1728595) (lf 972878685722312742) (lf 1728595) (lf 1728595)) (lf 3293453) (lf 1080966176827719726)) (node (node (lf 10847144912193109418018) (lf 74774038839304) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 876647) (lf 936849882931986480) (lf 876647) (lf 876647)) (lf 3277139) (lf 1117024661869101120))) (node (node (node (lf 1677795333) (lf 122605479493652) (lf 1677795333) (lf 1677795333)) (node (lf 16711622839) (lf 6936804511016068513804) (lf 16711622839) (lf 16711622839)) (node (lf 16980582645) (lf 936849884811231288) (lf 16980582645) (lf 16980582645)) (lf 95667175669776)) (node (node (lf 5570207763) (lf 118760075132988) (lf 5570207763) (lf 5570207763)) (node (lf 126458200121478) (lf 7453313349478921994260) (lf 126458200121478) (lf 126458200121478)) (node (lf 140754468946108) (lf 111057654480970) (lf 140754468946108) (lf 140754468946108)) (lf 138554572242968)) (node (node (lf 85837127663781805736280076) (lf 14966161512) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728661) (lf 118758396723238) (lf 1728661) (lf 1728661)) (lf 3359007) (lf 136351656640566)) (node (node (lf 10994736881380117200906) (lf 7748479262460251439112) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7047274535) (lf 118760543928368) (lf 7047274535) (lf 7047274535)) (lf 3490145) (lf 860278797419986952))) (node (node (node (lf 1155085) (lf 122606687453222) (lf 1155085) (lf 1155085)) (node (lf 1548349) (lf 9002857861673805905932) (lf 1548349) (lf 1548349)) (node (lf 2039929) (lf 7453376421863937851452) (lf 2039929) (lf 2039929)) (lf 864770299735310352)) (node (node (lf 1243006692703223812) (lf 945866978798223434) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 15772246155) (lf 9002857866071852417044) (lf 15772246155) (lf 15772246155)) (node (lf 2023647) (lf 115455969525842) (lf 2023647) (lf 2023647)) (lf 138548935098396)) (node (node (lf 1564833) (lf 630578721870413832) (lf 1564833) (lf 1564833)) (node (lf 16644776150) (lf 972875387455815722) (lf 16644776150) (lf 16644776150)) (lf 3244337) (lf 138551351017536)) (node (node (lf 61026049810471) (lf 972892977360420872) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040943787) (lf 115454895603760) (lf 16040943787) (lf 16040943787)) (lf 3309933) (lf 105012488142856)))) (node (node (node (node (lf 90119) (lf 1004417075508805644) (lf 90119) (lf 90119)) (node (lf 102266796662930) (lf 666609717912698892) (lf 102266796662930) (lf 102266796662930)) (node (lf 16040911023) (lf 9002956961756329164850) (lf 16040911023) (lf 16040911023)) (lf 548888)) (node (node (lf 11745222795) (lf 12818546736) (lf 11745222795) (lf 11745222795)) (node (lf 1581247) (lf 76973062455308) (lf 1581247) (lf 1581247)) (node (lf 8389615675) (lf 118759873019964) (lf 8389615675) (lf 8389615675)) (lf 85768349646872)) (node (node (lf 10330428896601853558792) (lf 1098992666073096272) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8781650092566125265038) (lf 1098959680724336660) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3195139) (lf 1135039057962696732)) (node (node (lf 4362346513) (lf 972870987127537672) (lf 4362346513) (lf 4362346513)) (node (lf 778319) (lf 945849387484594218) (lf 778319) (lf 778319)) (lf 3260747) (lf 131953609932854))) (node (node (node (lf 9597689991) (lf 122605479002132) (lf 9597689991) (lf 9597689991)) (node (lf 7010591510958326464662) (lf 828739301008605196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443662515) (lf 972886383511781432) (lf 16443662515) (lf 16443662515)) (lf 1117012562409111587)) (node (node (lf 114908697059465) (lf 1004411580903374904) (lf 114908697059465) (lf 114908697059465)) (node (lf 581699) (lf 891794094777827348) (lf 581699) (lf 581699)) (node (lf 68727329366077) (lf 972892981521170502) (lf 68727329366077) (lf 68727329366077)) (lf 1966104)) (node (node (lf 14698373275) (lf 14496399455) (lf 14698373275) (lf 14698373275)) (node (lf 12470512453668770955282) (lf 846767996390572070) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 3457297) (lf 1080981569990737966)) (node (node (lf 11745419399) (lf 9002812823478508863496) (lf 11745419399) (lf 11745419399)) (node (lf 106994141370981130044981282) (lf 101162049536048) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424599) (lf 1117024662808625230))) (node (node (node (lf 1138699) (lf 105014500917286) (lf 1138699) (lf 1138699)) (node (lf 33539064487979) (lf 7748461250260765179916) (lf 33539064487979) (lf 33539064487979)) (node (lf 8121147447) (lf 945857083797553208) (lf 8121147447) (lf 8121147447)) (lf 102264245534736)) (node (node (lf 10403094675) (lf 1099000917242314812) (lf 10403094675) (lf 10403094675)) (node (lf 7047012361) (lf 828743701471100948) (lf 7047012361) (lf 7047012361)) (node (lf 974959) (lf 118761215295568) (lf 974959) (lf 974959)) (lf 7895990175650529263644)) (node (node (lf 720662262378037388) (lf 5460866824533992112136) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16443449493) (lf 91266713616422) (lf 16443449493) (lf 16443449493)) (lf 3211559) (lf 117660227125306)) (node (node (lf 12550758539) (lf 846751503984590856) (lf 12550758539) (lf 12550758539)) (node (lf 16577781959) (lf 945866977925742640) (lf 16577781959) (lf 16577781959)) (lf 3228003) (lf 860288693024784392))) (node (node (node (lf 1206980094170578948) (lf 1004406082405629994) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 68723839311901) (lf 891789698207891468) (lf 68723839311901) (lf 68723839311901)) (node (lf 13872528070710259417144) (lf 891816087560699964) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 963849491537641488)) (node (node (lf 1237015) (lf 111057050501194) (lf 1237015) (lf 1237015)) (node (lf 1663117) (lf 9002902902068126203924) (lf 1663117) (lf 1663117)) (node (lf 9445859000902036996286) (lf 134154915053660) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 1080963976596471836)) (node (node (lf 1564827) (lf 666607514862911496) (lf 1564827) (lf 1564827)) (node (lf 1126021967331868874) (lf 7748461266753439596586) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3424567) (lf 138552290541646)) (node (node (lf 131403384971431) (lf 118756383457288) (lf 131403384971431) (lf 131403384971431)) (node (lf 1126030764498567338) (lf 14496268336) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3178869) (lf 1004384090159480844)))) (node (node (node (node (lf 77978150488493595035746308) (lf 122610043158540) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1499191) (lf 6936723446222775697420) (lf 1499191) (lf 1499191)) (node (lf 17181843694) (lf 97863783383090) (lf 17181843694) (lf 17181843694)) (lf 11677319203)) (node (node (lf 13892968591) (lf 14966161456) (lf 13892968591) (lf 13892968591)) (node (lf 1581121) (lf 1098955282677858316) (lf 1581121) (lf 1581121)) (node (lf 16980599003) (lf 103361073086524) (lf 16980599003) (lf 16980599003)) (lf 11677319192)) (node (node (lf 3959660571) (lf 122609640112210) (lf 3959660571) (lf 3959660571)) (node (lf 5436465169) (lf 846767993437683750) (lf 5436465169) (lf 5436465169)) (lf 3285391) (lf 105564793733166)) (node (node (lf 12953329821) (lf 828737101985349640) (lf 12953329821) (lf 12953329821)) (node (lf 12987084341976450695248) (lf 1098997067743658026) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3440975) (lf 927847082797678656))) (node (node (node (lf 13355835527) (lf 936830092729516052) (lf 13355835527) (lf 13355835527)) (node (lf 9076653868811560468630) (lf 936825693676109836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224480056519836713138) (lf 972888582535069752) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 85771570872336)) (node (node (lf 720655664502898824) (lf 105015709237304) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 5839118407) (lf 118757188304916) (lf 5839118407) (lf 5839118407)) (node (lf 114852675792889672658419772) (lf 118760544239686) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 105559559241752)) (node (node (lf 33537051025421) (lf 134155385634932) (lf 33537051025421) (lf 33537051025421)) (node (lf 16309248211) (lf 909818390368567334) (lf 16309248211) (lf 16309248211)) (lf 3293461) (lf 1117024660661141550)) (node (node (lf 1035927981531652230) (lf 7674674271766769500168) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16242262246) (lf 945859281344233520) (lf 16242262246) (lf 16242262246)) (lf 3195229) (lf 9298276025712291807322))) (node (node (node (lf 5033517067) (lf 860290894061338662) (lf 5033517067) (lf 5033517067)) (node (lf 138001394393267) (lf 9002839847275296391180) (lf 138001394393267) (lf 138001394393267)) (node (lf 16712130791) (lf 118759604715576) (lf 16712130791) (lf 16712130791)) (lf 9664462864)) (node (node (lf 14161207443) (lf 122610043633734) (lf 14161207443) (lf 14161207443)) (node (lf 12175328519692063694914) (lf 7305757411287486660628) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2105583) (lf 114356457799760) (lf 2105583) (lf 2105583)) (lf 102265050841116)) (node (node (lf 846764701413179532) (lf 6789032397843495747592) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12618104422856248672278) (lf 909820588183650346) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3195179) (lf 136351925076026)) (node (node (lf 1548459) (lf 891787500258377736) (lf 1548459) (lf 1548459)) (node (lf 8121032805) (lf 111057922768944) (lf 8121032805) (lf 8121032805)) (lf 3211625) (lf 936853734980976648))) (node (node (node (lf 1155211) (lf 122610043404330) (lf 1155211) (lf 1155211)) (node (lf 139101174472891) (lf 909804097791148044) (lf 139101174472891) (lf 139101174472891)) (node (lf 141303956283609) (lf 909830486070214716) (lf 141303956283609) (lf 141303956283609)) (lf 131951059795984)) (node (node (lf 5838675991) (lf 111057922941002) (lf 5838675991) (lf 5838675991)) (node (lf 44535523139655) (lf 936830092528189460) (lf 44535523139655) (lf 44535523139655)) (node (lf 8658067521) (lf 7248609372) (lf 8658067521) (lf 8658067521)) (lf 9298023790048298139676)) (node (node (lf 1826967) (lf 666607517815701512) (lf 1826967) (lf 1826967)) (node (lf 9224371956382669815962) (lf 846770195682263082) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3506491) (lf 14630518874)) (node (node (lf 1071961176664227982) (lf 1098953083654471688) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1639378441399517284) (lf 6980075568) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3424633) (lf 1004396184787566604)))) (node (node (node (node (lf 9799024774) (lf 122604942589964) (lf 9799024774) (lf 9799024774)) (node (lf 93696104730989123407855638) (lf 747674510131773452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17181843664) (lf 7453331383668640809016) (lf 17181843664) (lf 17181843664)) (lf 12885426211)) (node (node (lf 44533509398543) (lf 118760075051058) (lf 44533509398543) (lf 44533509398543)) (node (lf 96718788228421268019740704) (lf 9002758786880050085908) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846250203) (lf 1098981670956892220) (lf 16846250203) (lf 16846250203)) (lf 1135002771930857496)) (node (node (lf 10537361555) (lf 1098993765584724050) (lf 10537361555) (lf 10537361555)) (node (lf 16174948559) (lf 91265639514150) (lf 16174948559) (lf 16174948559)) (lf 3178765) (lf 138550143057966)) (node (node (lf 352291) (lf 945830694041813000) (lf 352291) (lf 352291)) (node (lf 12987084341976450596896) (lf 1098976173398310960) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3260753) (lf 9298140903429819285568))) (node (node (node (lf 1122313) (lf 122610043224084) (lf 1122313) (lf 1122313)) (node (lf 66524279136281) (lf 76972793659404) (lf 66524279136281) (lf 66524279136281)) (node (lf 1675405039932162148) (lf 9002920936257845018680) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 702640713149677584)) (node (node (lf 936836693155233928) (lf 101162318291000) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 127008023044231) (lf 1098959680723877908) (lf 127008023044231) (lf 127008023044231)) (node (lf 141304224719037) (lf 936859780415881290) (lf 141304224719037) (lf 141304224719037)) (lf 1135026961187029016)) (node (node (lf 51129237020685) (lf 14966161500) (lf 51129237020685) (lf 51129237020685)) (node (lf 1089990970954113170) (lf 936839988132839462) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 3490073) (lf 113261912113206)) (node (node (lf 12349390984) (lf 828737105206640648) (lf 12349390984) (lf 12349390984)) (node (lf 1892455) (lf 103361341259824) (lf 1892455) (lf 1892455)) (lf 3375457) (lf 1135043461646352504))) (node (node (node (lf 11476787339) (lf 1004417077253636134) (lf 11476787339) (lf 11476787339)) (node (lf 9224227824150620029098) (lf 972880883000770572) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16577880247) (lf 1098979471933538360) (lf 16577880247) (lf 16577880247)) (lf 1080963975791165456)) (node (node (lf 7748434236364146507923) (lf 108864469827654) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14698537163) (lf 972880883537641492) (lf 14698537163) (lf 14698537163)) (node (lf 2056431) (lf 118761349513298) (lf 2056431) (lf 2056431)) (lf 119857237147676)) (node (node (lf 86441664369572614215221262) (lf 7748263089678137262088) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 9076798002144061571222) (lf 93464662769706) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3359023) (lf 119859653066816)) (node (node (lf 1433647) (lf 909801898767892488) (lf 1433647) (lf 1433647)) (node (lf 7315742795) (lf 114355383959600) (lf 7315742795) (lf 7315742795)) (lf 3178861) (lf 74773166784520))) (node (node (node (lf 1286285) (lf 105015708942384) (lf 1286285) (lf 1286285)) (node (lf 16980123837) (lf 945832893736435724) (lf 16980123837) (lf 16980123837)) (node (lf 1153058410315284696) (lf 936852082760745020) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 1135039057157390352)) (node (node (lf 14429642899) (lf 122610043715664) (lf 14429642899) (lf 14429642899)) (node (lf 114912858300615) (lf 118757188665364) (lf 114912858300615) (lf 114912858300615)) (lf 17249050873) (lf 9298086840443081441308)) (node (node (lf 1318945) (lf 747672308155727880) (lf 1318945) (lf 1318945)) (node (lf 68725987057693) (lf 972888581595545642) (lf 68725987057693) (lf 68725987057693)) (lf 3408193) (lf 16643981408)) (node (node (lf 167130062790672) (lf 6124985642184786214924) (lf 167130062790672) (lf 167130062790672)) (node (lf 7449731119) (lf 134148204068912) (lf 7449731119) (lf 7449731119)) (lf 3219847) (lf 860288693293219852))))) (node (node (node (node (node (lf 90117) (lf 909832137485139980) (lf 90117) (lf 90117)) (node (lf 133603213631667) (lf 7674512144379207122956) (lf 133603213631667) (lf 133603213631667)) (node (lf 16040943823) (lf 9002920932959310135346) (lf 16040943823) (lf 16040943823)) (lf 3441023)) (node (node (lf 9731956871) (lf 122609505796144) (lf 9731956871) (lf 9731956871)) (node (lf 516155) (lf 118756651925516) (lf 516155) (lf 516155)) (node (lf 2056315) (lf 945859282820808764) (lf 2056315) (lf 2056315)) (lf 927827290380009496)) (node (node (lf 31337759285257) (lf 114362027966544) (lf 31337759285257) (lf 31337759285257)) (node (lf 8781650092566125297862) (lf 81371108966420) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17248952513) (lf 131951865102364)) (node (node (lf 2214797329) (lf 765686706665242632) (lf 2214797329) (lf 2214797329)) (node (lf 794719) (lf 936842187156095018) (lf 794719) (lf 794719)) (lf 3457353) (lf 1080969475899523126))) (node (node (node (lf 2617319431) (lf 1099000914021089292) (lf 2617319431) (lf 2617319431)) (node (lf 100617327796375) (lf 765688908641288204) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577896691) (lf 846777891995222072) (lf 16577896691) (lf 16577896691)) (lf 1966147)) (node (node (lf 82209907356971112272592904) (lf 1098976173398679602) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9445602264933595545760) (lf 9002776801278559600660) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 68727732084829) (lf 9002920943954426413126) (lf 68727732084829) (lf 68727732084829)) (lf 14362001432)) (node (node (lf 14698111123) (lf 14496366687) (lf 14698111123) (lf 14698111123)) (node (lf 12470512453668972421186) (lf 828753597075750950) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 3326221) (lf 7600923345159537033262)) (node (node (lf 10847144907794593103878) (lf 1098953083654111240) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 942183) (lf 945857082320945200) (lf 942183) (lf 942183)) (lf 3293523) (lf 1135039060378615872))) (node (node (node (lf 1677860873) (lf 1098959680724262932) (lf 1677860873) (lf 1677860873)) (node (lf 16711688377) (lf 7305739392490930634764) (lf 16711688377) (lf 16711688377)) (node (lf 138555110105330) (lf 9002947957855609290808) (lf 138555110105330) (lf 138555110105330)) (lf 7084333429808762830864)) (node (node (lf 3422773267) (lf 122610043551804) (lf 3422773267) (lf 3422773267)) (node (lf 1035945575865442438) (lf 7674674278363839266836) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 139105000128700) (lf 1098989367538188362) (lf 139105000128700) (lf 139105000128700)) (lf 1135043453861691416)) (node (node (lf 85837127663781805736230924) (lf 134155384815720) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16443400341) (lf 118758396756006) (lf 16443400341) (lf 16443400341)) (lf 3490079) (lf 138550679928886)) (node (node (lf 12550791339) (lf 972880882732335112) (lf 12550791339) (lf 12550791339)) (node (lf 6912794663) (lf 108857825738800) (lf 6912794663) (lf 6912794663)) (lf 3514795) (lf 1004393985495842824))) (node (node (node (lf 9887580933094851559428) (lf 1099000915765919782) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35738222026781) (lf 7453376395475658784780) (lf 35738222026781) (lf 35738222026781)) (node (lf 66528306077753) (lf 972886383780216892) (lf 66528306077753) (lf 66528306077753)) (lf 9298023783451228373008)) (node (node (lf 1243008891726479364) (lf 118760813355082) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1053962173398212746) (lf 7453376399873705295892) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2023615) (lf 1098993765584797778) (lf 2023615) (lf 2023615)) (lf 7084369465202851627036)) (node (node (lf 1826977) (lf 9002641686692668473352) (lf 1826977) (lf 1826977)) (node (lf 1794139) (lf 9002812842170206535722) (lf 1794139) (lf 1794139)) (lf 3309873) (lf 13825212494)) (node (node (lf 91276186993368266130636814) (lf 945830695518486536) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16846250187) (lf 115455700910128) (lf 16846250187) (lf 16846250187)) (lf 3342701) (lf 74774039224328)))) (node (node (node (node (lf 155655) (lf 945832893937762316) (lf 155655) (lf 155655)) (node (lf 133053390700723) (lf 9002677717688710758412) (lf 133053390700723) (lf 133053390700723)) (node (lf 16040714415) (lf 118759201931314) (lf 16040714415) (lf 16040714415)) (lf 10469269532)) (node (node (lf 13892706443) (lf 14966030384) (lf 13892706443) (lf 13892706443)) (node (lf 1564859) (lf 1098955282677727244) (lf 1564859) (lf 1564859)) (node (lf 8255332411) (lf 118759873118268) (lf 8255332411) (lf 8255332411)) (lf 131951864545304)) (node (node (lf 10330428900450345598984) (lf 1099000918584492112) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8781650092016033906830) (lf 1098959680724369428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3219847) (lf 9298275991627431346204)) (node (node (lf 6509830161) (lf 765686709618032648) (lf 6509830161) (lf 6509830161)) (node (lf 1827035) (lf 118758665060394) (lf 1827035) (lf 1827035)) (lf 3293515) (lf 1135007169977778230))) (node (node (node (lf 10134560903) (lf 1004406080929234964) (lf 10134560903) (lf 10134560903)) (node (lf 9076653869361651925158) (lf 846753699786522636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577880243) (lf 891813887463702584) (lf 16577880243) (lf 16577880243)) (lf 9663873040)) (node (node (lf 114908697043081) (lf 1004417078461595704) (lf 114908697043081) (lf 114908697043081)) (node (lf 614467) (lf 909808493555744788) (lf 614467) (lf 614467)) (node (lf 68727329235005) (lf 945864780647383110) (lf 68727329235005) (lf 68727329235005)) (lf 16643981336)) (node (node (lf 8043618171440365453450) (lf 14967046252) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14698602707) (lf 846767996659007526) (lf 14698602707) (lf 14698602707)) (lf 3490065) (lf 1080983769014026286)) (node (node (lf 15503581351) (lf 6936804508817045258248) (lf 15503581351) (lf 15503581351)) (node (lf 1925351) (lf 101162317971504) (lf 1925351) (lf 1925351)) (lf 3473751) (lf 1117012562409160794))) (node (node (node (lf 2885787659) (lf 1004400584578973734) (lf 2885787659) (lf 2885787659)) (node (lf 94905178124558541550665754) (lf 972878683977482252) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7986798647) (lf 945857084065988664) (lf 7986798647) (lf 7986798647)) (lf 105562780467216)) (node (node (lf 12013707411) (lf 909835989198389318) (lf 12013707411) (lf 12013707411)) (node (lf 7047094281) (lf 828743702276407316) (lf 7047094281) (lf 7047094281)) (node (lf 115457138689183988937637950) (lf 118761215328336) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 1080959578549895196)) (node (node (lf 846764701413228692) (lf 6124949611188743929864) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 2007189) (lf 91266713714726) (lf 2007189) (lf 2007189)) (lf 3227943) (lf 119859250413626)) (node (node (lf 15772115115) (lf 9002857859474782650376) (lf 15772115115) (lf 15772115115)) (node (lf 15503777959) (lf 118760812396592) (lf 15503777959) (lf 15503777959)) (lf 3260771) (lf 891817738707189768))) (node (node (node (lf 1206980094371930116) (lf 891817740988891178) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1423172670715281436) (lf 891789699281633292) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 136905775554777) (lf 972888582803505212) (lf 136905775554777) (lf 136905775554777)) (lf 1080981567977472016)) (node (node (lf 1677910035) (lf 122609103241290) (lf 1677910035) (lf 1677910035)) (node (lf 1712269) (lf 972888580119150612) (lf 1712269) (lf 1712269)) (node (lf 2105473) (lf 14496399464) (lf 2105473) (lf 2105473)) (lf 7600923335263932383260)) (node (node (lf 1826971) (lf 6789068426640514777096) (lf 1826971) (lf 1826971)) (node (lf 999919527894007962) (lf 972878685990748202) (lf 999919527894007962) (lf 999919527894007962)) (lf 3506487) (lf 14362083414)) (node (node (lf 855780147877691534) (lf 118756383490056) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1639378441399517284) (lf 14496366640) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3277173) (lf 860278797688422412)))) (node (node (node (node (lf 1138823) (lf 76972190040076) (lf 1138823) (lf 1138823)) (node (lf 31339772796967) (lf 7305658327697637818380) (lf 31339772796967) (lf 31339772796967)) (node (lf 16175186128) (lf 1098976173398655026) (lf 16175186128) (lf 16175186128)) (lf 11677491246)) (node (node (lf 7600842263877932630150) (lf 134153237332016) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35738222010417) (lf 747678905225494548) (lf 35738222010417) (lf 35738222010417)) (node (lf 16980598971) (lf 103361341521980) (lf 16980598971) (lf 16980598971)) (lf 864786790262095896)) (node (node (lf 6107144219) (lf 115455701016658) (lf 6107144219) (lf 6107144219)) (node (lf 53331750412305) (lf 891803990382477350) (lf 53331750412305) (lf 53331750412305)) (lf 3293443) (lf 11677728814)) (node (node (lf 12953329809) (lf 846751500763267080) (lf 12953329809) (lf 12953329809)) (node (lf 12986944728738600452128) (lf 93465736871978) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3457359) (lf 963875879816708160))) (node (node (node (lf 13355901063) (lf 1004418175557320724) (lf 13355901063) (lf 13355901063)) (node (lf 1515577) (lf 945832893065068556) (lf 1515577) (lf 1515577)) (node (lf 2007157) (lf 909828285973217336) (lf 2007157) (lf 2007157)) (lf 7084252365015470014480)) (node (node (lf 7674566190327676371080) (lf 101161445851192) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 127008023109831) (lf 81370034864148) (lf 127008023109831) (lf 127008023109831)) (node (lf 114852675792889672658288700) (lf 108858899660870) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 131954280759320)) (node (node (lf 51129237069837) (lf 6980100188) (lf 51129237069837) (lf 51129237069837)) (node (lf 14698569875) (lf 909818391173873702) (lf 14698569875) (lf 14698569875)) (lf 3375385) (lf 1135039059170656302)) (node (node (lf 1515687) (lf 7748461248061741924360) (lf 1515687) (lf 1515687)) (node (lf 7315726437) (lf 118759872757808) (lf 7315726437) (lf 7315726437)) (lf 3244381) (lf 136355548954720))) (node (node (node (lf 9597722763) (lf 1004406082137194534) (lf 9597722763) (lf 9597722763)) (node (lf 102816351084699) (lf 7453331359479384997900) (lf 102816351084699) (lf 102816351084699)) (node (lf 16712130775) (lf 1098997068683182136) (lf 16712130775) (lf 16712130775)) (lf 16107307024)) (node (node (lf 12013756563) (lf 122608834805830) (lf 12013756563) (lf 12013756563)) (node (lf 12175256455500754599946) (lf 7453331363877431509012) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2105567) (lf 1098992666073071696) (lf 2105567) (lf 2105567)) (lf 105563585773596)) (node (node (lf 270359) (lf 6936606350433440595976) (lf 270359) (lf 270359)) (node (lf 12618104422856248573974) (lf 936842186350526506) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3244331) (lf 138550948364346)) (node (node (lf 1400973) (lf 972888579313844232) (lf 1400973) (lf 1400973)) (node (lf 1621361843598311524) (lf 1098989367538040880) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3228009) (lf 1004417075240370184))) (node (node (node (lf 10537279629) (lf 122606955757610) (lf 10537279629) (lf 10537279629)) (node (lf 12685107357) (lf 972891878117212172) (lf 12685107357) (lf 12685107357)) (node (lf 141303956283577) (lf 9002920938456868274236) (lf 141303956283577) (lf 141303956283577)) (lf 1116971880478933008)) (node (node (lf 5838659603) (lf 1098989367538212938) (lf 5838659603) (lf 5838659603)) (node (lf 100948774286038799349235726) (lf 936830093601931284) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8658034785) (lf 134148204068956) (lf 8658034785) (lf 8658034785)) (lf 7896134290838605381660)) (node (node (lf 1564815) (lf 666607518621007880) (lf 1564815) (lf 1564815)) (node (lf 68725987057755) (lf 7453376411968333201450) (lf 68725987057755) (lf 68725987057755)) (lf 3522875) (lf 16107913306)) (node (node (lf 35737416622097) (lf 74774039298056) (lf 35737416622097) (lf 35737416622097)) (node (lf 200119438647396) (lf 7248511024) (lf 200119438647396) (lf 200119438647396)) (lf 3449251) (lf 105012756086796)))) (node (node (node (node (lf 872488965) (lf 105012756578316) (lf 872488965) (lf 872488965)) (node (lf 93696104730989123407757334) (lf 747674511205515276) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990771) (lf 7674692312553558081592) (lf 1990771) (lf 1990771)) (lf 12885450816)) (node (node (lf 26939175837705) (lf 122610043469874) (lf 26939175837705) (lf 26939175837705)) (node (lf 106115557171361) (lf 6789167512429386874900) (lf 106115557171361) (lf 106115557171361)) (node (lf 16846250171) (lf 1098981670956924988) (lf 16846250171) (lf 16846250171)) (lf 12214255640)) (node (node (lf 10537361547) (lf 14497079388) (lf 10537361547) (lf 10537361547)) (node (lf 14027448465) (lf 91266713255974) (lf 14027448465) (lf 14027448465)) (lf 3195149) (lf 1080963977804431406)) (node (node (lf 417827) (lf 118756382998536) (lf 417827) (lf 417827)) (node (lf 843877) (lf 846777889042399280) (lf 843877) (lf 843877)) (lf 3293521) (lf 131954281021504))) (node (node (node (lf 13745036271623) (lf 122605479362580) (lf 13745036271623) (lf 13745036271623)) (node (lf 66524816023577) (lf 76973062094860) (lf 66524816023577) (lf 66524816023577)) (node (lf 1675407238955417700) (lf 972891881070002232) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 1080949682139791376)) (node (node (lf 936836693155217544) (lf 122607895412792) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 126458200178887) (lf 9002812830075578630164) (lf 126458200178887) (lf 126458200178887)) (node (lf 140754468946164) (lf 945866978596896842) (lf 140754468946164) (lf 140754468946164)) (lf 16106913816)) (node (node (lf 51131384569877) (lf 134148203995228) (lf 51131384569877) (lf 51131384569877)) (node (lf 1777875) (lf 936839989206581286) (lf 1777875) (lf 1777875)) (lf 3326235) (lf 117659958689846)) (node (node (lf 1400875) (lf 828737105475076104) (lf 1400875) (lf 1400875)) (node (lf 7449944167) (lf 1098981670956531760) (lf 7449944167) (lf 7449944167)) (lf 3408225) (lf 14967046207))) (node (node (node (lf 11476885643) (lf 1004418176765280294) (lf 11476885643) (lf 11476885643)) (node (lf 9224227824150620029082) (lf 846753701934104588) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577781975) (lf 101162318364728) (lf 16577781975) (lf 16577781975)) (lf 7896044212248988041232)) (node (node (lf 1220629) (lf 1099000917913403462) (lf 1220629) (lf 1220629)) (node (lf 15772278987) (lf 846758099980615700) (lf 15772278987) (lf 15772278987)) (node (lf 2056415) (lf 118761349546066) (lf 2056415) (lf 2056415)) (lf 10469769244)) (node (node (lf 1319067) (lf 972854494452875272) (lf 1319067) (lf 1319067)) (node (lf 9076798002144061472918) (lf 93465468076074) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3506479) (lf 12885688384)) (node (node (lf 26941189349415) (lf 9002920909869565952008) (lf 26941189349415) (lf 26941189349415)) (node (lf 7315742763) (lf 114356189265968) (lf 7315742763) (lf 7315742763)) (lf 3195245) (lf 122604674056200))) (node (node (node (lf 3154255887) (lf 105015977410608) (lf 3154255887) (lf 3154255887)) (node (lf 139101174472861) (lf 945832894541742092) (lf 139101174472861) (lf 139101174472861)) (node (lf 1153058410315284664) (lf 936852083566051388) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 9298275985030361579536)) (node (node (lf 12282159239) (lf 114355585384528) (lf 12282159239) (lf 12282159239)) (node (lf 131405666967755) (lf 118757188763668) (lf 131405666967755) (lf 131405666967755)) (lf 17249050865) (lf 8043744272225569259548)) (node (node (lf 2214830105) (lf 6789149491433807593480) (lf 2214830105) (lf 2214830105)) (node (lf 1567320846489067610) (lf 909820589391822890) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3440961) (lf 16912449632)) (node (node (lf 1466419) (lf 6272559594774731063308) (lf 1466419) (lf 1466419)) (node (lf 16175194347) (lf 134148204101680) (lf 16175194347) (lf 16175194347)) (lf 3391869) (lf 1004403881369075724))))) (node (node (node (node (node (lf 155653) (lf 909804096918732812) (lf 155653) (lf 155653)) (node (lf 133602945163411) (lf 972858892767887372) (lf 133602945163411) (lf 133602945163411)) (node (lf 16040943791) (lf 9002947954557074407474) (lf 16040943791) (lf 16040943791)) (lf 3506559)) (node (node (lf 11745239183) (lf 14497079344) (lf 11745239183) (lf 11745239183)) (node (lf 516151) (lf 1098997065730392076) (lf 516151) (lf 516151)) (node (lf 8389615723) (lf 945859283089244220) (lf 8389615723) (lf 8389615723)) (lf 963856087935844376)) (node (node (lf 10330320810210796666888) (lf 114356457824336) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8191291231262545068174) (lf 1098959680724238356) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1157563659344281792) (lf 1116978477548699676)) (node (node (lf 4362346521) (lf 6789167505832317108232) (lf 4362346521) (lf 4362346521)) (node (lf 778331) (lf 936842188229836842) (lf 778331) (lf 778331)) (lf 3162443) (lf 1080981570527608886))) (node (node (node (lf 4764803079) (lf 1004393986301149204) (lf 4764803079) (lf 4764803079)) (node (lf 135801968418983) (lf 765688909446594572) (lf 135801968418983) (lf 135801968418983)) (node (lf 16846332147) (lf 846777892263657528) (lf 16846332147) (lf 16846332147)) (lf 16643981347)) (node (node (lf 82209907429036952849072136) (lf 860290895269298232) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1153027620231151776) (lf 828743699055116308) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 70926889558109) (lf 972891882009526342) (lf 70926889558109) (lf 70926889558109)) (lf 14630469656)) (node (node (lf 12550627467) (lf 14967046248) (lf 12550627467) (lf 12550627467)) (node (lf 12470404365078690807826) (lf 972880884745601062) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3375377) (lf 864786792409727022)) (node (node (lf 10847144912192639614982) (lf 6789203534629336137736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 843843) (lf 118759604289584) (lf 843843) (lf 843843)) (lf 3342675) (lf 9298276011418640646208))) (node (node (node (lf 9731907719) (lf 1099000914557960212) (lf 9731907719) (lf 9731907719)) (node (lf 136352328261814) (lf 7453313345080875483148) (lf 136352328261814) (lf 136352328261814)) (node (lf 8121147507) (lf 972892980581646392) (lf 8121147507) (lf 8121147507)) (lf 1080959577744588816)) (node (node (lf 5570453523) (lf 122608163717180) (lf 5570453523) (lf 5570453523)) (node (lf 7047094343) (lf 7748461254658811691028) (lf 7047094343) (lf 7047094343)) (node (lf 140754468896956) (lf 111057923014730) (lf 140754468896956) (lf 140754468896956)) (lf 95667980976156)) (node (node (lf 103914386186389) (lf 134148204101727) (lf 103914386186389) (lf 103914386186389)) (node (lf 2007257) (lf 1098997067475222566) (lf 2007257) (lf 2007257)) (lf 3522847) (lf 105565599039546)) (node (node (lf 11745452171) (lf 846751502910849032) (lf 11745452171) (lf 11745452171)) (node (lf 16040911047) (lf 1098987168514752560) (lf 16040911047) (lf 16040911047)) (lf 3539297) (lf 74771018940424))) (node (node (node (lf 1206973497100812292) (lf 105014769352746) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 68723839311931) (lf 7748524300655548481548) (lf 68723839311931) (lf 68723839311931)) (node (lf 70926621024313) (lf 891816086486958140) (lf 70926621024313) (lf 70926621024313)) (lf 1080977169930895376)) (node (node (lf 10537312403) (lf 118760812568650) (lf 10537312403) (lf 10537312403)) (node (lf 1712331) (lf 891794096254402580) (lf 1712331) (lf 1712331)) (node (lf 1958111) (lf 14496366684) (lf 1958111) (lf 1958111)) (lf 8043600157037493141532)) (node (node (lf 1269911) (lf 6124985639985762959368) (lf 1269911) (lf 1269911)) (node (lf 51133398278219) (lf 6936804527508742930474) (lf 51133398278219) (lf 51133398278219)) (lf 3326257) (lf 16107814990)) (node (node (lf 91277957943850287122169870) (lf 945830695786921992) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16846250155) (lf 115455969345584) (lf 16846250155) (lf 16846250155)) (lf 3285391) (lf 1098983321566609416)))) (node (node (node (node (lf 155659) (lf 118760074739724) (lf 155659) (lf 155659)) (node (lf 133053122240658) (lf 6272640659568023879692) (lf 133053122240658) (lf 133053122240658)) (node (lf 8855513644349823500462) (lf 118759202062386) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 10469531676)) (node (node (lf 11745222791) (lf 12818645040) (lf 11745222791) (lf 11745222791)) (node (lf 1564855) (lf 76973062553612) (lf 1564855) (lf 1564855)) (node (lf 16980599027) (lf 118759873151036) (lf 16980599027) (lf 16980599027)) (lf 1116978477548142616)) (node (node (lf 10330428900450345582600) (lf 122610043732050) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1712209) (lf 765703199339659302) (lf 1712209) (lf 1712209)) (lf 3227907) (lf 100067235512366)) (node (node (lf 6510092321) (lf 765686710423339016) (lf 6510092321) (lf 6510092321)) (node (lf 1827031) (lf 118758665158698) (lf 1827031) (lf 1827031)) (lf 3342667) (lf 1117024661198012470))) (node (node (node (lf 11208302727) (lf 1004411578487455764) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361651925142) (lf 891789696731316236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16846315699) (lf 891813888537444408) (lf 16846315699) (lf 16846315699)) (lf 79171279847440)) (node (node (lf 114909770817677) (lf 118760075100216) (lf 114909770817677) (lf 114909770817677)) (node (lf 680003) (lf 936830091722620948) (lf 680003) (lf 680003)) (node (lf 68726792364093) (lf 118760544108614) (lf 68726792364093) (lf 68726792364093)) (lf 16912449560)) (node (node (lf 1286173) (lf 134154915668084) (lf 1286173) (lf 1286173)) (node (lf 16309215443) (lf 972886382303821862) (lf 16309215443) (lf 16309215443)) (lf 3178773) (lf 131953073061934)) (node (node (lf 12282290311) (lf 7305739390291907379208) (lf 12282290311) (lf 12282290311)) (node (lf 1990887) (lf 909830483788398640) (lf 1990887) (lf 1990887)) (lf 3359067) (lf 1117024663613931610))) (node (node (node (lf 5033271307) (lf 860288695038050342) (lf 5033271307) (lf 5033271307)) (node (lf 94905178124558541550600218) (lf 828739303424589836) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7986667575) (lf 118759604584504) (lf 7986667575) (lf 7986667575)) (lf 113259361976336)) (node (node (lf 14161191059) (lf 936857586962661446) (lf 14161191059) (lf 14161191059)) (node (lf 180325276237832) (lf 828743702544842772) (lf 180325276237832) (lf 180325276237832)) (node (lf 2105595) (lf 1098997070293794896) (lf 2105595) (lf 2105595)) (lf 9150368772665060474908)) (node (node (lf 846764701413228684) (lf 6272523563778688778248) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 134154915823764) (lf 1098969576329019430) (lf 134154915823764) (lf 134154915823764)) (lf 3309863) (lf 12483035194)) (node (node (lf 129205167022219) (lf 972886380290555912) (lf 129205167022219) (lf 129205167022219)) (node (lf 1108016365720617126) (lf 111056849027120) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3309923) (lf 1004411577682149384))) (node (node (node (lf 86321394720907) (lf 909832139498405930) (lf 86321394720907) (lf 86321394720907)) (node (lf 12953559227) (lf 9002902897670079692812) (lf 12953559227) (lf 12953559227)) (node (lf 136905775554745) (lf 909830484996472892) (lf 136905775554745) (lf 136905775554745)) (lf 981863890047156240)) (node (node (lf 1677910023) (lf 111063493050442) (lf 1677910023) (lf 1677910023)) (node (lf 13960298636) (lf 9002920916466635718676) (lf 13960298636) (lf 13960298636)) (node (lf 8658067577) (lf 134154915053672) (lf 8658067577) (lf 8658067577)) (lf 7896071240443822080028)) (node (node (lf 1237135) (lf 6936642379230459625480) (lf 1237135) (lf 1237135)) (node (lf 1126021967331868826) (lf 828755796099006506) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3522871) (lf 16107880534)) (node (node (lf 1071961176664260774) (lf 74773770764296) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 200118431989860) (lf 14496399408) (lf 200118431989860) (lf 200118431989860)) (lf 3309941) (lf 1004393985764278284)))) (node (node (node (node (lf 1204359) (lf 122604942491660) (lf 1204359) (lf 1204359)) (node (lf 31339772698647) (lf 7453232280287582666764) (lf 31339772698647) (lf 31339772698647)) (node (lf 140753663541456) (lf 1098976173398753330) (lf 140753663541456) (lf 140753663541456)) (lf 12214255651)) (node (node (lf 1187857) (lf 134148203995184) (lf 1187857) (lf 1187857)) (node (lf 96718788228421268288241696) (lf 6936723450620822208532) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846315739) (lf 1098981670956793916) (lf 16846315739) (lf 16846315739)) (lf 927837185984806936)) (node (node (lf 6107127819) (lf 122609640210514) (lf 6107127819) (lf 6107127819)) (node (lf 6510223377) (lf 909818389160394790) (lf 6510223377) (lf 6510223377)) (lf 3318163) (lf 16107552814)) (node (node (lf 105563922071696) (lf 909801896485978120) (lf 105563922071696) (lf 105563922071696)) (node (lf 12987084341976450695200) (lf 93465736970282) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3490127) (lf 1080981571198697536))) (node (node (node (lf 13356032135) (lf 118760074805268) (lf 13356032135) (lf 13356032135)) (node (lf 35737953558553) (lf 118756651433996) (lf 35737953558553) (lf 35737953558553)) (node (lf 68727597867109) (lf 909828286778523704) (lf 68727597867109) (lf 68727597867109)) (lf 7600761199080276983824)) (node (node (lf 936828446616682632) (lf 122607895281720) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 118211393151111) (lf 81370840170516) (lf 118211393151111) (lf 118211393151111)) (node (lf 114852675792889672121417788) (lf 108858899759174) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1135012667535654936)) (node (node (lf 33537319477261) (lf 14966128732) (lf 33537319477261) (lf 33537319477261)) (node (lf 16309182611) (lf 909818391442309158) (lf 16309182611) (lf 16309182611)) (lf 3424537) (lf 102266795671606)) (node (node (lf 1368201) (lf 972878683709046792) (lf 1368201) (lf 1368201)) (node (lf 7852597349) (lf 103360267518000) (lf 7852597349) (lf 7852597349)) (lf 3277149) (lf 138554572243040))) (node (node (node (lf 11476770955) (lf 1004411579695415334) (lf 11476770955) (lf 11476770955)) (node (lf 138001260109995) (lf 7674692288364302270476) (lf 138001260109995) (lf 138001260109995)) (node (lf 16712130743) (lf 101162049830968) (lf 16712130743) (lf 16712130743)) (lf 136349106503696)) (node (node (lf 14161240211) (lf 108864469794886) (lf 14161240211) (lf 14161240211)) (node (lf 12175328513094792527882) (lf 7674692292762348781588) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2105535) (lf 114356457898064) (lf 2105535) (lf 2105535)) (lf 113260167282716)) (node (node (lf 221207) (lf 7305541231908302716936) (lf 221207) (lf 221207)) (node (lf 119311441649815) (lf 945849385739485226) (lf 119311441649815) (lf 119311441649815)) (lf 3309867) (lf 113262583201856)) (node (node (lf 1548429) (lf 909801897694150664) (lf 1548429) (lf 1548429)) (node (lf 1925227) (lf 945870276460675120) (lf 1925227) (lf 1925227)) (lf 3260777) (lf 118760074706952))) (node (node (node (lf 10537279629) (lf 122606955855914) (lf 10537279629) (lf 10537279629)) (node (lf 16980091067) (lf 936825694481678348) (lf 16980091067) (lf 16980091067)) (node (lf 136905641107641) (lf 7748569363040101335100) (lf 136905641107641) (lf 136905641107641)) (lf 1134986279256850448)) (node (node (lf 5838921751) (lf 945870277333106768) (lf 5838921751) (lf 5838921751)) (node (lf 100949364644900102929465358) (lf 9002947938064399990804) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8658034753) (lf 134148204101736) (lf 8658034753) (lf 8658034753)) (lf 8043708243428550230044)) (node (node (lf 1826959) (lf 666607518889443336) (lf 1826959) (lf 1826959)) (node (lf 53332555816989) (lf 972886382572257322) (lf 53332555816989) (lf 53332555816989)) (lf 3178813) (lf 136354072559706)) (node (node (lf 167130062790702) (lf 1098953083654569992) (lf 167130062790702) (lf 167130062790702)) (node (lf 1957999) (lf 134148203970608) (lf 1957999) (lf 1957999)) (lf 3506553) (lf 122604942131212)))) (node (node (node (node (lf 1409359877) (lf 76973062479884) (lf 1409359877) (lf 1409359877)) (node (lf 101717107957927) (lf 9002758782482003574796) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852679251) (lf 7748479288848530505784) (lf 7852679251) (lf 7852679251)) (lf 13825064995)) (node (node (lf 44531361882121) (lf 122607492628530) (lf 44531361882121) (lf 44531361882121)) (node (lf 141300197728441) (lf 7453250299084138692628) (lf 141300197728441) (lf 141300197728441)) (node (lf 16846119099) (lf 972888583474593862) (lf 16846119099) (lf 16846119099)) (lf 12482723864)) (node (node (lf 12550643867) (lf 14496292956) (lf 12550643867) (lf 12550643867)) (node (lf 16174948497) (lf 9002812839971183280166) (lf 16174948497) (lf 16174948497)) (lf 3244301) (lf 8043618181331607306286)) (node (node (lf 1368103) (lf 74772965097480) (lf 1368103) (lf 1368103)) (node (lf 876645) (lf 891813885987192880) (lf 876645) (lf 876645)) (lf 3162451) (lf 1116998268757999680))) (node (node (node (lf 1677795335) (lf 122605479460884) (lf 1677795335) (lf 1677795335)) (node (lf 12953526455) (lf 1098955282677366796) (lf 12953526455) (lf 12953526455)) (node (lf 16712114419) (lf 936849883737489464) (lf 16712114419) (lf 16712114419)) (lf 9150287701274697891856)) (node (node (lf 1204243) (lf 1099000916973879352) (lf 1204243) (lf 1204243)) (node (lf 117661570228358) (lf 6936804515414115024916) (lf 117661570228358) (lf 117661570228358)) (node (lf 1153060609606975676) (lf 118760812642378) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 136347495694360)) (node (node (lf 51131384569869) (lf 134155384815708) (lf 51131384569869) (lf 51131384569869)) (node (lf 16443449555) (lf 945847188461338662) (lf 16443449555) (lf 16443449555)) (lf 3391773) (lf 12214599734)) (node (node (lf 10994520702000933650442) (lf 9002839845076273135624) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7986815079) (lf 909835981346619440) (lf 7986815079) (lf 7986815079)) (lf 3440993) (lf 860264503768612872))) (node (node (node (lf 13624500363) (lf 122610043371558) (lf 13624500363) (lf 13624500363)) (node (lf 9224227824150619963546) (lf 846753702739410956) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577781943) (lf 1098979471933636664) (lf 16577781943) (lf 16577781943)) (lf 7600923328666862616592)) (node (node (lf 15944596496389) (lf 936859785985917002) (lf 15944596496389) (lf 15944596496389)) (node (lf 13893197963) (lf 846758100785922068) (lf 13893197963) (lf 13893197963)) (node (lf 2056383) (lf 115455700992082) (lf 2056383) (lf 2056383)) (lf 16107405340)) (node (node (lf 1319063) (lf 630578720796672008) (lf 1319063) (lf 1319063)) (node (lf 9076798001593970114710) (lf 93465736511530) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178801) (lf 16107700288)) (node (node (lf 26941189316623) (lf 972891877848776712) (lf 26941189316623) (lf 26941189316623)) (node (lf 7181262891) (lf 114356457701424) (lf 7181262891) (lf 7181262891)) (lf 3244397) (lf 105012488110088))) (node (node (node (lf 5301739535) (lf 122608163455024) (lf 5301739535) (lf 5301739535)) (node (lf 16980091037) (lf 945832894810177548) (lf 16980091037) (lf 16980091037)) (node (lf 1121531563521802424) (lf 936852083834486844) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 783712100156669976)) (node (node (lf 14429642887) (lf 122609505894480) (lf 14429642887) (lf 14429642887)) (node (lf 131405666967751) (lf 118757188796436) (lf 131405666967751) (lf 131405666967751)) (lf 17249050817) (lf 9298122869240100470812)) (node (node (lf 2214830097) (lf 972868788104249352) (lf 2214830097) (lf 2214830097)) (node (lf 1567305453124927516) (lf 909820590197129258) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3506497) (lf 16644964472)) (node (node (lf 11289920813158002606098) (lf 666609713886167052) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16175194343) (lf 9002839868166017318962) (lf 16175194343) (lf 16175194343)) (lf 3416479) (lf 1004406080392364044))))) (node (node (node (node (node (lf 286725) (lf 936825694683004940) (lf 286725) (lf 286725)) (node (lf 133603213598867) (lf 666609717644263436) (lf 133603213598867) (lf 133603213598867)) (node (lf 16040911055) (lf 972892980178993202) (lf 16040911055) (lf 16040911055)) (lf 286744)) (node (node (lf 13892722831) (lf 14496292912) (lf 13892722831) (lf 13892722831)) (node (lf 516143) (lf 76972794019852) (lf 516143) (lf 516143)) (node (lf 8389615707) (lf 9002956967253887303740) (lf 8389615707) (lf 8389615707)) (lf 981870486713761816)) (node (node (lf 10330428900450345598996) (lf 122609506025552) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8781650092566125297806) (lf 81371109064724) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3162371) (lf 1117024659453181980)) (node (node (lf 6509830169) (lf 7453250292487068925960) (lf 6509830169) (lf 6509830169)) (node (lf 778327) (lf 972892979642122282) (lf 778327) (lf 778327)) (lf 3244363) (lf 981884780768084022))) (node (node (node (lf 4765048839) (lf 1004396185324437524) (lf 4765048839) (lf 4765048839)) (node (lf 135801968418967) (lf 765688909715030028) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443662547) (lf 9002857885863061717048) (lf 16443662547) (lf 16443662547)) (lf 16643981379)) (node (node (lf 114908697059469) (lf 1004406083345154104) (lf 114908697059469) (lf 114908697059469)) (node (lf 1153027620231119008) (lf 846758097833033748) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 68727329366109) (lf 936857581392625734) (lf 68727329366109) (lf 68727329366109)) (lf 786456)) (node (node (lf 14698111115) (lf 14497079404) (lf 14698111115) (lf 14698111115)) (node (lf 12470512451469747699730) (lf 846767995585265702) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 3440913) (lf 927837187193028654)) (node (node (lf 12282355879) (lf 801715507710803976) (lf 12282355879) (lf 12282355879)) (node (lf 942187) (lf 101161244229680) (lf 942187) (lf 942187)) (lf 3359063) (lf 131955220545614))) (node (node (node (lf 9664798854) (lf 1004396186532397094) (lf 9664798854) (lf 9664798854)) (node (lf 1531963) (lf 7674674273965792755724) (lf 1531963) (lf 1531963)) (node (lf 8121147479) (lf 945857082992246840) (lf 8121147479) (lf 8121147479)) (lf 100065222246416)) (node (node (lf 10134659219) (lf 122608163848252) (lf 10134659219) (lf 10134659219)) (node (lf 5436399625) (lf 972878684514353172) (lf 5436399625) (lf 5436399625)) (node (lf 1007727) (lf 945870278205522000) (lf 1007727) (lf 1007727)) (lf 7084333436405832597532)) (node (node (lf 6936696433977169445004) (lf 134155384815724) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1777813) (lf 91266445180966) (lf 1777813) (lf 1777813)) (lf 3162407) (lf 113262180548666)) (node (node (lf 15772016811) (lf 846751503716155400) (lf 15772016811) (lf 15772016811)) (node (lf 16040911015) (lf 936859778536783920) (lf 16040911015) (lf 16040911015)) (lf 3162467) (lf 105012487651336))) (node (node (node (lf 1206980094371930122) (lf 860288695306485802) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 68723570860061) (lf 972886380558991372) (lf 68723570860061) (lf 68723570860061)) (node (lf 13872528070710259515448) (lf 891816087292264508) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 9150512881256066826256)) (node (node (lf 10470203538) (lf 122610043666506) (lf 10470203538) (lf 10470203538)) (node (lf 14027415693) (lf 891794097328144404) (lf 14027415693) (lf 14027415693)) (node (lf 1958079) (lf 14496399452) (lf 1958079) (lf 1958079)) (lf 819740900531290140)) (node (node (lf 1269903) (lf 6272559592575707807752) (lf 1269903) (lf 1269903)) (node (lf 104576584825607806998102042) (lf 7453313361573549899818) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3162419) (lf 136353267253326)) (node (node (lf 96218744414351) (lf 118756383358984) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772246187) (lf 1098993765584617520) (lf 15772246187) (lf 15772246187)) (lf 3482023) (lf 666609717040283660)))) (node (node (node (node (lf 286739) (lf 118756651819020) (lf 286739) (lf 286739)) (node (lf 133053390676114) (lf 747674507178983436) (lf 133053390676114) (lf 133053390676114)) (node (lf 140753663541456) (lf 1098997068280528946) (lf 140753663541456) (lf 140753663541456)) (lf 981870486713819164)) (node (node (lf 13892706439) (lf 12818677808) (lf 13892706439) (lf 13892706439)) (node (lf 1564847) (lf 1098955282677825548) (lf 1564847) (lf 1564847)) (node (lf 16980599019) (lf 1098997068951617596) (lf 16980599019) (lf 16980599019)) (lf 1134992876326060056)) (node (node (lf 1269787) (lf 115455097012306) (lf 1269787) (lf 1269787)) (node (lf 6510223439) (lf 765703203366191142) (lf 6510223439) (lf 6510223439)) (lf 3260675) (lf 102266258800686)) (node (node (lf 10805813393) (lf 765686710691774472) (lf 10805813393) (lf 10805813393)) (node (lf 1827023) (lf 118758665191466) (lf 1827023) (lf 1827023)) (lf 3359055) (lf 1135039059707527222))) (node (node (node (lf 13355786375) (lf 1004413777510744084) (lf 13355786375) (lf 13355786375)) (node (lf 9076653869361651826838) (lf 909804095509233676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16309182643) (lf 7748542339243313807416) (lf 16309182643) (lf 16309182643)) (lf 131951059206160)) (node (node (lf 114909770817673) (lf 122610043519032) (lf 114909770817673) (lf 114909770817673)) (node (lf 1630279) (lf 945837291111579668) (lf 1630279) (lf 1630279)) (node (lf 114852675792889672658419804) (lf 118760544206918) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 927847081589604376)) (node (node (lf 33537051025429) (lf 134154915053663) (lf 33537051025429) (lf 33537051025429)) (node (lf 14430134419) (lf 9002902911963730853926) (lf 14430134419) (lf 14430134419)) (lf 3277077) (lf 1116988373153349678)) (node (node (lf 15503646887) (lf 7453313342881852227592) (lf 15503646887) (lf 15503646887)) (node (lf 1990891) (lf 936852081955274800) (lf 1990891) (lf 1990891)) (lf 3178845) (lf 1135039062123446362))) (node (node (node (lf 5033385995) (lf 1004403883113906214) (lf 5033385995) (lf 5033385995)) (node (lf 103916399648923) (lf 828739304498331660) (lf 103916399648923) (lf 103916399648923)) (node (lf 16712130803) (lf 118759604682808) (lf 16712130803) (lf 16712130803)) (lf 117657408552976)) (node (node (lf 12013723795) (lf 1004418178912763974) (lf 12013723795) (lf 12013723795)) (node (lf 1663051) (lf 9002839851673342902292) (lf 1663051) (lf 1663051)) (node (lf 2105591) (lf 114356189364304) (lf 2105591) (lf 2105591)) (lf 100066027552796)) (node (node (lf 846763051944411276) (lf 630578717843881992) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1761367) (lf 828755793683021866) (lf 1761367) (lf 1761367)) (lf 3162411) (lf 16107651130)) (node (node (lf 1053944579064422538) (lf 891787499184635912) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8121032807) (lf 111057654333488) (lf 8121032807) (lf 8121032807)) (lf 3342691) (lf 909832137216704520))) (node (node (node (lf 9731940491) (lf 118760074985514) (lf 9731940491) (lf 9731940491)) (node (lf 106115557187741) (lf 909804096717406220) (lf 106115557187741) (lf 106115557187741)) (node (lf 136905775325369) (lf 909830485801779260) (lf 136905775325369) (lf 136905775325369)) (lf 9298140877041540218896)) (node (node (lf 3691192343) (lf 122609103339594) (lf 3691192343) (lf 3691192343)) (node (lf 1695823) (lf 972891878654083092) (lf 1695823) (lf 1695823)) (node (lf 8658067553) (lf 134154915053676) (lf 8658067553) (lf 8658067553)) (lf 8043645193033766928412)) (node (node (lf 1564823) (lf 972858892499451912) (lf 1564823) (lf 1564823)) (node (lf 1126021967331803290) (lf 846770195413827626) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3359035) (lf 138552827412566)) (node (node (lf 1071961176664260750) (lf 74774039199752) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 200119438647402) (lf 134154915053616) (lf 200119438647402) (lf 200119438647402)) (lf 3252619) (lf 860280996711710732)))) (node (node (node (node (lf 1204363) (lf 105012756545548) (lf 1204363) (lf 1204363)) (node (lf 65424767508519) (lf 7748380185467472363532) (lf 65424767508519) (lf 65424767508519)) (node (lf 140753663541456) (lf 1098976173398786098) (lf 140753663541456) (lf 140753663541456)) (lf 12214362166)) (node (node (lf 26939175854089) (lf 1004411580500721714) (lf 26939175854089) (lf 26939175854089)) (node (lf 96718788228421268288176160) (lf 747678909252026388) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16846315707) (lf 103361341620284) (lf 16846315707) (lf 16846315707)) (lf 131953072652312)) (node (node (lf 85232590957988797898440714) (lf 115455969452114) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1513262256791076880) (lf 118758396264486) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3326211) (lf 136351119769646)) (node (node (lf 319523) (lf 936823494652854280) (lf 319523) (lf 319523)) (node (lf 106390194929471084095471648) (lf 1098971775352274986) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3211601) (lf 9298122889031309770816))) (node (node (node (lf 7305658333200028598407) (lf 118757188689940) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 66524816023607) (lf 76971988353036) (lf 66524816023607) (lf 66524816023607)) (node (lf 13724936103172250681444) (lf 909828287046959160) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 8043483056850111528976)) (node (node (lf 936836693155233932) (lf 105015709368376) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 127007486173319) (lf 81371108605972) (lf 127007486173319) (lf 127007486173319)) (node (lf 139105067245757) (lf 1098987168515063878) (lf 139105067245757) (lf 139105067245757)) (lf 119853210615832)) (node (node (lf 33537050976269) (lf 7248535644) (lf 33537050976269) (lf 33537050976269)) (node (lf 133605092909203) (lf 972891879862042662) (lf 133605092909203) (lf 133605092909203)) (lf 3473689) (lf 105565330604086)) (node (node (lf 1515657) (lf 828737104401334280) (lf 1515657) (lf 1515657)) (node (lf 7852630117) (lf 103361072824368) (lf 7852630117) (lf 7852630117)) (lf 3318163) (lf 1135043453861691488))) (node (node (node (lf 13624254603) (lf 1004413778718703654) (lf 13624254603) (lf 13624254603)) (node (lf 7010609527555859234970) (lf 7748479264659274694668) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16577880279) (lf 101162318266424) (lf 16577880279) (lf 16577880279)) (lf 138548129792016)) (node (node (lf 14161436819) (lf 122608834904134) (lf 14161436819) (lf 14161436819)) (node (lf 12175328519691862294538) (lf 7748479269057321205780) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2056439) (lf 1098992666073202768) (lf 2056439) (lf 2056439)) (lf 117658213859356)) (node (node (lf 188431) (lf 7453115184498247565320) (lf 188431) (lf 188431)) (node (lf 8191327264458147414166) (lf 118758664699946) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326251) (lf 117660629778496)) (node (node (lf 12617859212) (lf 909801898499457032) (lf 12617859212) (lf 12617859212)) (node (lf 8255283307) (lf 118761215098928) (lf 8255283307) (lf 8255283307)) (lf 3342697) (lf 122610043125768))) (node (node (node (lf 1187981) (lf 122606955888682) (lf 1187981) (lf 1187981)) (node (lf 12953559197) (lf 936825695555420172) (lf 12953559197) (lf 12953559197)) (node (lf 141303956054201) (lf 972891881338437692) (lf 141303956054201) (lf 141303956054201)) (lf 1117024658647875600)) (node (node (lf 12282159251) (lf 118761215221840) (lf 12282159251) (lf 12282159251)) (node (lf 100949364644900102929432590) (lf 9002956945263654748180) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8657838145) (lf 9150512887853136592924)) (node (node (lf 8191210140627507527822) (lf 9002677715489687502856) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 68725718605853) (lf 7674755355251759988778) (lf 68725718605853) (lf 68725718605853)) (lf 3350935) (lf 1966176)) (node (node (lf 167129056133136) (lf 1098953083654602760) (lf 167129056133136) (lf 167129056133136)) (node (lf 7449927727) (lf 7248609328) (lf 7449927727) (lf 7449927727)) (lf 3187075) (lf 1004400582834143244)))) (node (node (node (node (lf 1409392645) (lf 122604942622732) (lf 1409392645) (lf 1409392645)) (node (lf 101717107957911) (lf 765688905688498188) (lf 101717107957911) (lf 101717107957911)) (node (lf 7852679219) (lf 972880885953560632) (lf 7852679219) (lf 7852679219)) (lf 13825065027)) (node (node (lf 44533509398541) (lf 122607492759602) (lf 44533509398541) (lf 44533509398541)) (node (lf 869299194305118368) (lf 7748398204264028389396) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9298289549712696230074) (lf 909835982554611782) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 12885426200)) (node (node (lf 14698127515) (lf 14967046236) (lf 14698127515) (lf 14698127515)) (node (lf 131955422773392) (lf 7748461264554416341030) (lf 131955422773392) (lf 131955422773392)) (lf 3260685) (lf 837765194645454894)) (node (node (lf 10846928735012479320070) (lf 74773770403848) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 942181) (lf 909828284765110320) (lf 942181) (lf 942181)) (lf 3227987) (lf 1135012667535917120))) (node (node (node (lf 13745036271621) (lf 81371108990996) (lf 13745036271621) (lf 13745036271621)) (node (lf 136902151184567) (lf 9002812825677532119052) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980549875) (lf 936849884542795832) (lf 16980549875) (lf 16980549875)) (lf 9297861653864642740240)) (node (node (lf 3422724115) (lf 1004411581171810364) (lf 3422724115) (lf 3422724115)) (node (lf 126457663250566) (lf 7305739396888977145876) (lf 126457663250566) (lf 126457663250566)) (node (lf 1153060609606975676) (lf 118760812675146) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 138546787385368)) (node (node (lf 85837127663781805736280084) (lf 7248609375) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2007251) (lf 118758396624934) (lf 2007251) (lf 2007251)) (lf 3490077) (lf 16107618358)) (node (node (lf 10994736874783047434250) (lf 7453331357280361742344) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7047274567) (lf 945864778902454320) (lf 7047274567) (lf 7047274567)) (lf 3473761) (lf 1004379691844468744))) (node (node (node (lf 7453250302387237781643) (lf 122606687322150) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9224227823600260169882) (lf 846753703007846412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577650871) (lf 1098979471933669432) (lf 16577650871) (lf 16577650871)) (lf 8043645186436697161744)) (node (node (lf 10182728842672787832836) (lf 936859779543466058) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 15772377291) (lf 846758101054357524) (lf 15772377291) (lf 15772377291)) (node (lf 2023663) (lf 115455969427538) (lf 2023663) (lf 2023663)) (lf 136349911810076)) (node (node (lf 1319055) (lf 630578721601978376) (lf 1319055) (lf 1319055)) (node (lf 16711885015) (lf 1098971775351783466) (lf 16711885015) (lf 16711885015)) (lf 3211569) (lf 136352327729216)) (node (node (lf 61026184060967) (lf 936823496532164616) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040943819) (lf 1098992666072973360) (lf 16040943819) (lf 16040943819)) (lf 3260781) (lf 122604674154504))) (node (node (node (lf 5301985295) (lf 108864469516336) (lf 5301985295) (lf 5301985295)) (node (lf 1135012671898730652) (lf 118756651794444) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1153058410315055288) (lf 9002947960054632546364) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 10469212184)) (node (node (lf 14429905047) (lf 114362027933776) (lf 14429905047) (lf 14429905047)) (node (lf 131405666967695) (lf 1098997066267262996) (lf 131405666967695) (lf 131405666967695)) (lf 17249018097) (lf 1080983767806066716)) (node (node (lf 4362346525) (lf 747672311913824264) (lf 4362346525) (lf 4362346525)) (node (lf 1567320846287716380) (lf 909820590465564714) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3522881) (lf 16913399932)) (node (node (lf 11289920815357025861650) (lf 6789068428839538032652) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16175194319) (lf 972880885550907442) (lf 16175194319) (lf 16175194319)) (lf 3359103) (lf 891817738975625228))))))
set_option maxRecDepth 524288 in
private def p20108 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36b624b8121040e097a6d5c1c303dd36a618a86549b4f0b641b74da583061aaa6d1c129093a0dba6d0c077016d367e04281ee852f13dc14b4d9d82722ad26becd53028134861898d209aeb13dc14b8d4d072d357669f8d5588261df269fc31d0ef934863be8d210ecd14e629c857c9a73102c0f74415872e0c34187877d082a1d9a692c5cf0b75348e68680a49a3f145c2dc4d1983220a9a67bc029005605da302c5130a81180e0ac84ca8c0313bc2ffc3791b3517f620081ec8ae715cc2e245fb81ae10bc10745f989660edc25a45578332155a2fbc28d1aa917ce1c18d248bdf0a3c6ba439589e60e522f5c01f1a45179e1db8d388bcb0edc69f45c380a234622dbc28f1af90a061408d5c8acf0f742b3459582c2347a14cc2810531079614381e4838306640e041bf833206fa1cbc383072d086e142821a834b065c0d241a1832e06820d1c1970345067e0cb819e83c70a1c0f142d585560b520ffc19b03fd16061408cf6852b0a0414a4327855a0c9a191c2ad06450c96156832485eb0e2417a453b8b0214ea2bfc5810afd15ce2c085728adb16042b641598b86056229fc5c30a7d15de2e185948a57170c29545398b8614e208bc577022d00462bb80108acb15dc2b245238aee148a289c5b70a25166e2db859a8a4316dc29045a38b6e168a2c9c5e70b25160e2f385828b5317cc2d445cf8bfa17ea2e4c6010b91145e30085168b5b18042d645a78c02169a2c7c6010b1d15be300856e8b9b17942f545b58bca16d22d9c5ef0b65161e2f785868ac317bc2b0451d8bde14722cbc5f90b2d157e2fc855e8a8b17dc2a245078bee141a2cec5f70b39132e30284ca8b97180c26545c98bfe132a1d4c5cb0751171e2e483a88a8b171c1d445438b9e0ea22a0c5cd075105662a181588a7715140ac45178a82056208bc53b022d004628b80108a27144c008450f8a1e0042286c50d0021142628480108a0f141c008424b8506092a126c28304990d9e1c2836686a30e1c1a84353870e0d4a179c38905e50bde1c482f685a70aac16942d785560b5a168c2ab05a10ca615683289b370e0c1ca439187060e421c9c3830725362e0c68d8a9b0f0a2c6c343f387160fca6b2c3dd1ac935662178d589aa30e2c6a844c5851e13120f6c28f03d90c2e1c7830a86d30e2c1b44305871e0c12181c38f06050c261c7830884570a34115422f851a08ba118c28d0461097e145825e84b30a2c12c42578516095a1aec38d06b90d6e1c6835a86b30e341ac4229851a08a2116c28d04590d5e1c6835685430a2415042a385120a8a14fc289053d0dc61c5837086db0e2c1b6436b87160daa1b7c38b06dd349e1c68d269a5b0a346964d99820e365e2de85358be614d26cac3ad088515a62f985689b2710042084d918a6217b26c7c03507960b0a6c6c08d011200626c5c38309ee0e526c4cab3176a04dc51b4d87892609621ccc383073136164e1895b026e25ba6c1c3fd07f60ec26c0c5bd0be317cc2f849499b02360c09d813d1291360e4b8813712b936064b68953027227126bfc4cf09ae12ea12dc28b04b5155e1ed804b075206fc2e785770aad35f60e1825883fb066c0fe425d851609726bdc28b092609726bcc11d029907c614781f09aef0a240c8829e9adf35bc6b841bd8332012c0de4d7583da35ce2048405076135c60cc804b038135be2e885189adb35b44c8809d145135b604f80a112a135ae6b58d6d0e6e08ec3a04d6d846a08e43af4d6b8d561a6c11b869e9ad3135c266847e9a330aac1ee8d191ac9359e1458425085209626b2c19900a20702298c5b70a61358e1d583ad093d358627e84c09abf13f41524d5d89e20a522d0c3b70b41356e24684f909d1159e02881be817717dc2b340b58176057c05a4d5981ae0ce210cc2850431355e01880910585355600c8d09040a08b22acc6010ab1354e2dd853d8bfa14f2246c48f091a0ec2153c289054d0c1e1c78091060d354624a833106d9353e13e84c29a9b15f42e0c5c30b81352e13c84bc9a9310bc06b820c9a8f02140a8c1930161053e0a7815b02a134ee1d48d3b07e1351602d83ab039e1206090801888fb1204267847c9a8713ec25d4d418b4e18042994d3f894e0fc269ec3a91a7717642fb85c69a73129c21d4d3787b20fb269ac3db07d934ce25483ee9a63151c2ec45dd8bde1772697c4a9087534b622f80ff045934ae00980469a5303040714d2788be03fc1ac4d25830205641ca85410c0216e2297c5e50a5d348e09c806a8beb14e42e185f49a430c6420ac3ff0829347e0af815d03e2137c11744c5880207c21f9c49106d90fbe1f9839d07dd106626280e68827104c26884189a3b0f641f844c58192031c0bb430788160c1a0f7c28f03dd130e26184cd098934461c783068a9f34442a745858bee1612003c00700020f040d145d18bee153a2d0c4a907e1144628885a08a17142c2e84d1b8b0e17bc2cf4d1985aa345e28a85549a2b0fc4689c5851a2317dc2ec458b85d62eba2a4c5f90a9107ae14781ea8a2b14542c54d0f8a9217e42a845478bee151a2a9c5ef0aa534362df85298bce14a2685c0f901fa0062684c0fb01ee0062152c28905490a5e14082969a0f011400c4d058196340e214820c9a0305740b2814c99ff057c0b3814c99fb08741224cfb875a080c0d84cf98196006267bc18d0529) (ReplayFast.packedGroup 6 0x387a3e4c3b30f911f563e081b3036a38a42f085db0a42142c2d587ff1c760ecc3ea87c9877e1f241e947d58f8238a43e5886b013638cc032804d11951f2616487c9068a1f523ffc5e10a4217642e887c1036a38a402581bf00ca1ffc71dc87f05921f1a3ffc28903e61d722d5c7bd05921ffa2c9c5930b551f9606285068f931f9423187c89c73118c0994e37875e110a71ac04b00c938ce145828f1c630f9c02e81ce9c5f0f6c2a24e2d87ba0b5229ec53d0ad538ae1c4807f02b138a6146828f1c4f0f2c01a81b09c4b00bc1604e2380a20f7416b4851809a01a2424c0e11b2210e23e0c28b09ce13541448e2310a21f0420888490eba1d3c03982630db9212642484e709aa0a3c14484111c19388e0ea87c0909b1d740f987148f831f0442684e709aa0a3414484110fd71cfc3ae82350d511f063f5884909ce05cc26a8161036e1f0405884111c43026c3294e1f87660fb270ec4290415386e13187529c33179470bc17f00d13856208877e9c27012c0344d7187b635c2708c28d051211d41224e0f85120912706c75d0e2a07cc3294e0b8da61b4413286e09c131a9c35283730d59381e14184890b9138161d682bf066f0cdc1ae442d89fe1042215c42d0855380e0f781f1038e06ac1d8477980fe1de2700c4cf09be10426eac18b00fa37541cc4dff80ea37f60c7814c9bf704a424e836c896713bc2594df98102020c00c4df7822212241254df584ea35ea6f9c45d046137c613b82a49bdf062c18a83989bdb064c6f4c2431bd137ae1bc814086a303c422383509bd31404153456d8ada17126bec18102260dd46be8d9a81ab08e406a410f821e0dba10dc23901de112410d4de7827604f45024de581fe0d72347c3730d1d378e223846681ab03bc6f040d181aa03440bb4de189e636de0c38db69bbf047412e4ddd808635e26edc11900311ea618787a89b9b1ecc33b83130f51199e07a8dcc87ef0c541878666814b062c1fb80a49a3f0e0c0788d1f0731376601181a49b9f102c6e74dd781ee08a26eac2f51ba7164c2df4119823203940a44d25819608223b3c0ff06b512ce6cd8d250965169e2c785a70ece0bda6e8cd8d03e1373e04881f09b9b113410c4dbd802a039a2c8cdbd0b21372e2fb83b09b93059c6884dc7847a0a9c6e2c4cf09a23712690cd210145370e0d381ed03d6137c6e14dc5834e07c46e1c16d045d37061e5803505810a5e13682969a73024469c4dbf807236d60ce81b88efb126c0e5825c8e830a2c3a041338efa04cc6d4c30d082515e60e48da882671df40998412852f0a5c0e182a502b6057c2bc4dab89b236aa6d8c15f054934fe2d385b9073104ce69f81329b53080400c411b8232046c683424d822209326d2c11902360062126c267049935e6077810a9abf064c6af4cff823e05323b3c4c906a51d7e08c80e502951c5e1cc8d970219195626784d7098114ae1f8817f8a46178a099c52b0caa04cc0bf877d0ece1d7c0f9871702fe01e40eb81c519fd35d627d841099ff05fc0a78cff098a06a46aec0e5003114ae09980790a551e0622b84e88ef30fe417a4741892e096c215c42b09d114ae3bc817f02661df43b3875f09ee19546d2852b0e2e1d043c0877589f6364a3b3c1911aa914ae0bf81d70376195418c876700fa36943ba852b0ab5355628182a48eeb0fe40f24751832235e214cc5f905311d060bf8cff0e821d441328db08e8304746aa46df8a2a1502313c02f008d0f961f281ce8c4b126c12e417d82fa14dc09fc267027d04ce09986de8a6f0de427783968727140c6c9429783861334268825d02ce36aa099c7790caa04cc3af84f702fa05fc1c987810efa13ec29b8397052e1d4424984c08a6f05fc1ba84c109221dd214bc26307261e0427d817d0b8a15fc6da8296872713dc0be817f0c4e189413483791aea0e5c3be81f3027e1c5c3a88401038636ac0b3825d099a364a099c38302fa05fc3558d5d0f0213f41508233047a1d0414280ef0efa0c643b3804300fa042c29985370a6a145c29485bd014604cc1c94d5d8d5605f40bf837909de0e5c2de85350efa140c1508043046608f46ae810a9aab070c2bccdab09b20972126c489049905fe6aa877d063a1de46d4817e84f7173c2bc417f8caa1de413d817f0ebe07cc38b818b0efa1d7c27b8261073217142bf8581046636ee6b58db39b66133c6c94db3834e08bc0b684c484f705fc3af84f7031636ca0bfc77d02fe09ec2818191054e1e04119823d0d5613bc6dd45cb8b9636f62d483528a571aac29580430149369e08f8da69b771d040778db98316010c6dbc3991b2e042a6aec0ef0e81348629a852687ef34341cc417f82fe357432a417f8ef20fdc3be84fb1a420fdc3be84fb04f21d7c0bf8db583e6364c38b417f87ee09e43af84f70dbe05fc6d9c2611b6317e414b4539852a14e40854daf9a1208ba2fcc57d0a7b17041cc44b580fe0bda1fbc77d07ee112e18e8412882b01bc00c43f78efa1b7c3c0877906f2060432a83f704fe1d7c2778261062a0e5c6ba85c503e615fc38b82810802070c6d781ec87ef1df41bc84ef0302098431386250a0609b43a88415027f1224088828306f213bc0c083830b7216ec2b7853d0b9e0934125813f028212d425985f900960f6c20f80bf07da17642e880bb0a8a06fc0fe844b07ee17226d7c1a71ad5)) (q (ReplayFast.packedGroup 6 0x200416487be8e3b0f040ed821303411a9625180f309ca136c0ba84d302d60e2c35287bb0ffa07540e9841103de097439987e90c1e06cc395893910c222444638877113e076c124871d06e61c7a395c16b09b609740ba84e503de1cac445889d118a21cc42f87218492076c390472b82ea13940f7838b095a21f4429872b10d11ff6272817509a60e2c40a881f095a1ff40e881b303de1fc420887f50fda1cae0ed872b06e61cb23f4c947127a12b446447bb89a6058c3dd82a7104e1fa43fd88bb116a075425688a6904f134c270834908fd1fa60b884e1088610a471547bb8e66208c4a3893d095a075446447338e66129c255881f03aa231a399c815127212a40ea88c48d4b13942698e148c5318a438444a39076210407987e909ca136c0ba84d302c607540e980771056130441481ef08220a9425683bd8f461ccc0f9867881e7128c41c80f31c7a209c352803d10760ef41d987bb068a21123ddc3db0332129c19d8833055a1eea251c6a5094603ca412c4a7086d1f7e1e083bf10e91eee20e8d3a89470d2c1a38931068e38f4438834b068e0d04030803d0f76128c48647bb89c20d2c269834708f2136c25d84e508220b940ba8163071e02dc6e688fd094e1ee2251c41d055a0f6c0cc83b30946247c0d984a710ba1ebe1e08d3a8d6f076c2b046a590820d1c49546298f5e0dd43da45cb825a01a21c0c3c10046068a079c6a501e620ec1c0882e877b0e341c783c1077e20946c7882c8703211401e8839076a0cec419841d077a20b41df8380877b0e341c782bb07720e0600783d9108103ce35287df077a1adc1a38341007a134c270847907020e2c3dd8931121a0d9431485cb01e51ade3ef86a5077a0d0401e834712620ed4486841d007a0f3c00785cb87b224aa252c2c511f1128e4988463115d0ef61a388e687770c4c03e80a4801f0d9415587bd0b1214542888541001e0ca2079c365083a0ed415587bd0b1214542e685110a8210dc191832907760ef41df84a3094a03cc2e540c585561adc062850e90eb0e341c7885d1b1e234241ec38d071e218c6c788da90330e341b048038fb638fc46947df868e247a37ac85f1b1e234a352c34b107620bc35288408d6f0d9440146a58d4a0cfc41946a587b200f43de85850bb218d61ec8e1e8c1f10a4207c0cb041d00f601e8345124902ce20e86b71a5100f64a184e509b6134c1c5803d124a24d419d891505d60ba447789410976103c1b284a70f5d00f64a1803d124a38fc46b8819071a058c0b5838b071e0cec1a38935122a20f40a48139016623bc2f3c3650dea0ac437d40b38676245449a8e3d10ea25041ed85e6807b00f447789250fbe24d440c817502c605ac1c78347107a052409c82e5120202cc04e8635061e18e201ec8190fbe006c4a186a502c605ac1c582ab009a24d4492833b068e245441e8149083a0d9406081390c1e0ca401e850f8a22143a720c3d906ca0b4271fc38d071e1a3a71ec38b071e38ee02e83e705c512c6214820e84f709ec2584e33871a0e2c6ac4e09871a0e2c1c782bb057a0eac00982e29bcb136c0b884d309c2039c25d80cb088209e46c8c1b30d7f08c412246b989b6134c26046b79b2210ea352c6a50d6e37944a146b7926a0e2c70446878d0e1afc35b83790d711afe1ba83770d7d1a9649a838d07161a9c35283730d5a11041b089249c5708b46b54e2984fa1302710c47b06c1379626d84d3086612ea697c0b1063d32c628e850c8bab17342ea49038196039a47fc8011b1e1fb2347c02f05791a261a982c908d11a1e343868f0d1123b627f847e91bb0e9c194452f81c614bc28f48d9818204e41b28e130652167428c45e78bca177c2e6841d0bcd235626f840e919b013403242d5809a0f6416a47cb8f9604dc2f685311a51232e1648cb091030f046ec487f8a921422435c45f1bc9206e02683d91a2a0b5240bc1c9024a095a2b0c1a303ee15842a54803818a108419447ff9c56132a0ffc00d03fd1f861ed83f08fbb34f41f647d58b9a177a2bac1ff017615d23e8c36506511f3e283852c8f97107469741f583b607d23e4c46308711f061ed85e48f7b01341b282d6867b0cf423f45ab809a0b52178c7c10faa0bc42d58817036a006c3ee45ab8f8206d43ea82f10f8238a43de801b0b551ef63e082f10f7a06cc71487cb0fc2139c0b984d502c202c420887c70f92174c2ee8e1f07b221aa178c7ff0f9e05cc0b082eb01720bc444647cf8ffe1f843e08e2902e605843e882eb01721f3c43f47d18ffe0b2416282eb0fa11ffe0da87c08fc31f543e081b51006206c00d87e08fab1f543ff8803911e1f040da84e702e613540b082eb081e240c05c87e10142194a3ffc7c11c521ffc0da8e3b11191ffe3ea87c102e605840da87cf0fdf0bac05c47cf89ce135420887c1036a0bc43f7865307b20bac17488dd01421f3a178c2f105d223b23f7c7c1036606d427384d5082238a41d9865307da176c28582eb0f92233405087ca85e3139c3e08e2902e60b3c18584d5082223543ee82eb11fe0bc405086648fab1f04273817309aa05840da80b108221f543ee888d1c42205a3eac4e709aa1f04208817302c206d405887ff0faa0f6c1ec87ef10d6219471988808fdf1fbc719880290d71f040da86530136027c3e882e50f9d1ffe3e08e2911b20b243f047d58faa) (ReplayFast.packedGroup 6 0x9844804cad995a339416489e698c7322c63182c9138517de07d85f69cef35ac6e5c0fb1b9539d61e08b2c9ce71d5c34f8dc789e6371a72ec4df10760aec01a8359037239741224e718eaa12d43884e6f86c239b626f8e6b9bc6360a734c0770169399e0eb825b039d0c7603b831c828706040a140f58e2a1d9403f80f49ccb1c6425a87689cc71b74131874e9cc3097c13f40f58eca1db407a873e9cbf00c415f43c7878e06e272ec42f0461396e0c38e529c9705747254e599a5a17ec1ae4e5786ea044c2f94e5584721c326cdc3791b3621826f1c32d06b9355e0778d569b8f061c6f885bd0be2136426f83511b8e378a729c30f05620e646e984b49ca3062c18983989c9f0eb41d7840c8d1303c4223818509ea09a414085390af616a42f886889c9b10fc3f4411980ea02dc08c8df89c9705b405b4e4589b2137c1018e4504610c7618e80b49b8f0c846e34dbf89e636fa724c4d909a21302723c2bf10d539160b2825e9c87063c0438075063602da71ec33105b20da2717c23d0a391fb620387ec9c57365c0824dc7886610c2217c42f0761165611e8dc7034e16526dfc21b1b7e0352710cd0b06b518ce0c08632919f05941ae444d80fe03d607a844c8b2308ec467444d856211342c84e059c0a0d8270ac0ef1c1313bc6db4e05865621aa658ccb100d1380e0c38df10b7a17c42798233047a191c06a82c900cd37de2248e069be313cc1cc4deb8ece379619d835c9bbb03fc1184d9b9aa6366a6eac04d10fd37363bb80d50e7d36e601783049b43134426f824308f5366629480a28b23164417b4d8f81de34fa6a0c0f106a635040854d8b86f209a42c04d8181de36da1a9c0f106a535f607782189aaf07ec10c4d4d89e6086a1a9c2b1088e0d4a10dc187043514f60778106843714f410d4d3f89ee36da69dc0d302ed347e25684a918b13436195836099430b2465045f589e6042c2fa846699ab076c59d4ca781fe08ba634c53510b929ae5468961059229aa4a3c9df19aa0b24653494383160e6468680a2849f034c127415393920b24634410d95ce0b245834109821a054c084414386f214dc6a981429283363c6ab81ea926b0484683492b89ea14e2492c1330c5608e4323491582661cfc11c86a88a73061429c408980560d7202ac08900a924063ae88c70eed1e1607880ef0f09093e127820e91ff1d743bb86a90eca061418785f891df13cc46ec1870731155e0ed855691af0bf401a82be919f06142fc405580aa07aa464cd990731231e0c685f8918b05b405845819b1635342c045f989ee17e42c0451d83260a9a234c521119901ae001851d0a95019e2248468800701ac0018066917f36041cc48b5831e01d405848a7810a07aa44fc75d0266225e11d86a88f9f1f3c071489182b6059c058488b831e051a43ec02f057d21de069820c90eb0bf441d4873831e02c2062c19b018921c66b98e028e2f061c38b4869830e347a3e4c3b50f9120961db88248f970edc3e5486386263752430c1811bd521760c18ddc90b70c546dc439587060e52417c503054d03ee07d882e866f115c19b485984ce37da29bc1810a6d159e0cc85668b0313dc2c0485781b60faa42ac15b02ce02da429c04b07b606fa3b3c45f0ecd213e0c88df08433112410c484b872e374c17b4847997a33941b28cd8908b047c1b6484180660af241ec16502ba05223d3c01501f23812332c665107a0c443d3483d8cca19c2171c3df05c5199618a830f0cc920ee1e282be906700c40bb482f835a08ba179c07d06260bca416c18f010605da415c3c1034520a6215820e90030e3c04381768ffb16cc2cf47f584c61b5a3f8c2791abd1fb620183b08fd3134426c84ba8fbf13e423c47d18636021c0c98da08547064415145e789e6378a1a8c4f3030e34fc1a840f381be058c0b58345067e1f44408890d01e6036c0a480f3123e04e41c6838b071e129417285e711cd1f461a280df055e1c76175871c8f8703043e847bf8852110a399c4f31af91cae1b288dd0f791aae355885b10ba1eec1a2886310be0ed420e872b05d61fb4172885710c20f64007472b81be0b1442c46ab8676217206fc0df076a1f0c41e40df8fd21efc1f5801d071a0e3c3e1883d100221d419d87f101be040c39987fd1b1e217c70487f710ae1fd40ea872b03a2236442340df90ea0cec3f887c3107a20043f487bf07d6007426984e101be06cc399847b08c61aaa06fc7df10aa217c06f8e090a5a215c2ce87d08f870d1443a40df8fbe037c09d81390f861fd240fc47510311f7e06080bf103e1fc421787de8feb0e341c787f48fd338fc3f44827861e1dda40fc38d071602f406083390fe120061c6838b083a107c3f88d590fbd1fa60da88548fbf0e341c787e88f770f041df87df07721eec3fec1b310a91fde09d84ab01651fd645f8d8f10a51fa644b8d8f10951f7e3f487de8fe30e341c7885b1b1e233a3f4c4d3071a13843e6c3451c411f0e0ea872a8f7f0e341c787cd1b1e1f0a3ddc38d071e0aea399c38d071e22a46c7884e8e570e341c788fe8e3f06640ed85668e3b23e416288d08d4b08741054439887217562ea83d2894706641d98e2e87d703cc01e84db09a60e340b5838f09461a9425084bb098207440ea8df504fa1fc440f87f50c1e0f6c1d987f707d617642a38de50ff61c743f68d8f036a))) (q (q (ReplayFast.packedGroup 6 0x1cba020c0790b9e0ffc2018da90afe062c09984f300c20e642df85290c2600e40dc879d0ce201c434f8e7f0f1e0102338c72d0ce1184e0c580a30fba01f403d872304761a52308c7371bee1d120bec6c50c2618440be870e8ddf0dcc377467183e61b146c587188aff01e42bf45f9831607cc2fc870f04ca1c622bfc233080604cc03084d909a20754260857f0ce21a7a2bfc18b09e60e642e2857f0ce21a223eec18b01461f7403e807b0d29100e2e78da900f2100a3cdc18d0bf2195c1328648880703d426c84d10e3e1e6c201864b0d2e17e22e7c4d10f06173c3ca47dd89e60e646f085bf02ae36622e7c7830f4208cc11e86a903161344427813309e603d426c85cf01420264087c3830e2a1cfc33286dd050e03bc0858e570a661dcc28b82d9021d173e0c58df10b7a15a42dc83830e2a1cfc36e828700f603bc6be851703aa074c0fd811104b21d3a257c5cf095d1e0e42687a08cef19dc3c147a181ea194a3cec4d909a21e6e0ea84c08f2b0754150473189e61dfc3a78ce50db91cbe27986310c92339432b472d847607cc34847298eb61c443ab875509e6062c729471f8266192c11d862a8e37060c021871310ba01ec690470789de212a359c2791ac11a5e32b82690c611a260f9818909ea19f413486988cef07cc38d42b5856a00da338c4f300860c5442d8157128519ae26c84d11a95196e32d866a8bef17dc338465b8e5207cc3ca46338e5e07cc3ce45f78f3607cc39645578cee1e840f987308807063431942ff8d6618bc0f986968083196c57780f505fe0ffc2098e8306c213441fa84df05ca010438381d11b06106c72687ff054e056c0af805f0bee249402189eb13d227344c483db077e0ecc15481990fb9010620982e508060a440e881b31b06106c020804313d6256c4f489cd131225f41df83b30552155a020c1f90aba158c2b285d10a42178c38f804113d627a44c4867387b6387a020c04105922a044668cbc880707440d984031b05196e17f83ff1d060d8426883f51b0639ec32d82a10ffe1c1a32dc36105fe0ffc741841301ea32b45778d831cf6318c0eb830d07f606cc32d82911aaa056c0ae815f006e1a24024801701ce19cc0fc85630a42299c4ad85eb12dd299e02080650feb299c1648a808d13075c26c8e850d12399a32dc23306c2139c2728195048a329400b80590392016c0738177043e196c339c04313d63614334c4ad0dc1196e33986691ce6371c3fa865a994b091426f8e851a12080c6c84aef8f0a0bfa4eec2a702ba08ba3dcc9dd15de30ea38fcb2d193a1c7c5ba44039c9a100a344c207003119a633a86690c721a24330478585d6104a201c27f1c8a091217fc2ff01ea0d84329804313ba0f4618a877685ff0bac1e880f5063e0bec17f8403080e134426f8785046607443f68e4d0f720a9c0ad805f0bee24523dcc2331cee329413f478586c203d418f82fd195a0bac1e882ff061a1c1c3dc829b047a3a2409987850ca6010c4ad8de112de04e438147b9848a07440d987ed1c8a393413f4707936a30a41648c4e87a30bac07a831f05fa0bec177836109b213442608c63195a1c1c329804313d6256c4f489d3095a0f4440d47078f661ee41bc8706926b04f431f46738ce619ec1bc863c8fff04cc11d87610eaa1d6c388875709da396a07ac44b01e91e3e6858e6c8ac3009c2b040f581ea13443c781b70a391ea636d87130ef61d8c39e87ff0e991e3e35480f50f1e227c01c84df126a390c72e8d3f0f51363e26c84d11c5134fe3bb87650e7e0c3c06a47a98f661e843d48d8f0f1924d607a8077113e00e40748e4b061a24d46f08776926b1ecc69f87a09257072402f48ff824a24d23c7c0f509be04cc44f878f1256136426884bb087e1fb447f492b89be03d4099878f09b2134413084c08f1f227c743875d0f1e38bc35d478f8eba00e449580e901de1e3c72ec1b7036a08ba3ffc17b050e0444244844907121ffa2fac1870be913d627a82949c5f1a2c6c586c08f1f1e0c3c786e91b161e226edce630eb9366e041803699cb04446cd4ca5824a017a207c90304e6103a46bc01b003a2812340c32f06b10f1e65283c705960b144e643c793d20b1c65740f581ea39a218ec18d0302061c34040f580ee2314448831d061a39e427384d107ea137c1e381931c5e02c4400808310760d6c07a47ad9686076c5c743c786362314448831d0f5a39e427384d909ca0b941b783c7031e22d441683e18102376a1e3ce4f0886136426f88d706b639741e3840d07c2075c13f8ce504bd39766c88ce5920635641a648d7861a0f1446b8ce51cb92cfe5c581db167d3a2627384e508313a1e36e875d04d21dfa742c3e1039d1d2e08981110e951eb63d68e68994b277466482c919492bbe0818aee8f5b0c6c18687f11cf20c7426c84d109be130425d826104fa01dc44888c5067e0d641b68e83120232b43ae88970e0e1ecc1ba87ac9d070f1415d48c582ba2312740c013035a342401b4e7980ee39e273fc035107539ee26c84d1087e12f26f1c4df1bc539e61b08e7f1cf602c40c98e789cf7020c040883b1cf539fe05a84df010e0bf4058815d1bc7378c3f64e7986c2137c73c8e7b010202c40ae8de49cfb08cc48047998de20dd43cc4e7b86c2137c6858de49cf30c7405a830d078a20ec01a840d19cb06e41f0823303ae) (ReplayFast.packedGroup 6 0x4e409e8aa68ae7367451c456f89de1e8a2b5c01f0f95158611c8d7c8a570fe425a445788ae1e9a292c45f194d0cde07c8336811300bc0444487805e00ac1ae8360890b0ecc1434447830e38aa21ac05b04a6034c0954431876a0a1a1fbc3d907b62d9a1fac3c505fa10321b8c0511c590c3e013860485ef173420e843a852b2f044cd82c917d50a1e1ed804b0a560192125cde506c1086e51c8463147905f6197836082b3033421841178a6e15cc12640f58786158204cc25d10ee096203fc4f3117e179a027c4670892173a020c04f1b1e013c268884f0082045c020804f09a2213c2938041062a04cc02081831be216e42c784f3070603d404c804f09a2213c1ff83f509be01fc3b087290c2239c407f82af1cd503d6020804f09a2213c2938041062a04cc020807f02b1010607a862b01ea1344027884f0c9603d40998651013236a40c280f509a2013c427871f09b237c43cd85bd023a09cc12d856903f635f40204159847617e203fc04f04e61344427807e8083013c13984d1109e03d4020864680ff149c03f804107ee36fc0f9870c822f1a440f9869e809f0264061804e822707cc36240c387fa0fec72683b0808302641fe83fb0082137c0eb807f0392372a03fc09907fa0fec02081d7039232941d84067948e026c4d8404f809e1a9c027809907fe019c03f83110ec501fe02786db01320a54027806707fe14943bd8133030613441fa84df00fe08cc11c82a1054e1d8c389873d04c209b40ae8389050e030a03fc099052a013c033877b07fe149409981830ec60e2427684d107ea137c389828700fe08f415082a704c209b40ae80c38e9a08b4088848903f617ec12585710aee056417b80f1055e21ac3b5407f8e260a1c1c484d909a20fd439e80ef0f5209b4152815b04b607ec6a48d7d0ad615dc0ac82f502260b3c1b8877080cf1cbc027c2950132013c03386ad062a0ffc33f85370b7a15a41bc84ef0316134426c83f509be1a843038609027e01f4425869d055e09b415082a5046608f40ad815d0d36096c0fd8d490cce0d74351406781ea18aa027c29500fe04cc187831501320ffc0be81871be216e42c784f307060fd436286d5050e01ec43182f7055e019c3678239009d019e26883f509be08f415082a704da0574368822d1c0e17ec223886b0dad013e306860b030e37c42de85f10ad216e427983830d9e15fc22480ef043635f403382470b92119c28b83c1083e030c2438485086a013c08b854282fb061c6f885b90b1e15bc27984d101320ffc26c83f509be1644119823905420a9c136815b02ba05f4143807b0e46218c17b82cf05560abc2d485c1045916a630a813f0e6916460c38df10b72163c2b784f309a2026426c83f509be164403e886305ee0b3c15785a9047a0a84153826d02b605740be822d050e17060fd85fb10b221ac1b887490e9621a22d4c4f3030e137c2d480431a82216c39d80e91cd516a663485bc8b2316f42b484d107fe136430e861f027e1d1c13682a1054a08f40ad87391aae096a187c07f062a1b84099807f052a02640c38df10b72163c27984d107fe0fd426f8e650ed21c64157807d050e0c3c119823905420a9c3a1826d02ba1d4c11681110bf621a4435876e861f0ffc3b481871be216f429a84f3030e134426f86130086350442d823d0ede03a41508d2d06ba09b42fd407f852a03d409986570c62026407a83ff0c821934187807f030e0de41fa8707055e13cc0c384d107ea137c7018e5305420a9c6df864f04da057472c8646862717ec435429581ea02641ff82950a4e03d404c83ff052a04cc2c885a906261a7a2bec02703490c4e39681f30d1219f434a857d0626170429b459181ea02641ff8295026619c436983f501ea02641ff829502660c74338876106f213cc388807b0eaa0c4c42582af07ee0ffc1fa87290ece03fc73743f7848a36fc39b42958ca21c7c18e862b0c961a5c27b82950afa17041fb8da90b210fde31e867b07ee14da04cc4d10132213c3c1409989a202643c1823d05420a9c136827902f21b74099877f0eee1d3c3108623027e043e27685fe813303d404c878304da09e432981330d521cfc07782850dba1c543a7877f00f60444276877706f217ca04cc4d1013208cc1508d6a81331ddc35487a1031604cc07a84d90f0602640c58df10b7a17c42b485b909a20a940ad84f30706136439f86dd0e2a0a1422480ef01aa35f403d84671192026c0fd85170866096c097866b0e61026604c80a109e6043a2e7c6770cb116a634c81f30d69149e3ee875a8a4b01f403d87268083149402086a68a4b14942e78413061a1344020806101ea1e54119823d0ca21c6c39e45258b9e0ffc020806107ea137c3c7807108260c3431987ff0d621e44392818300fa010c05185270a4a16a42c78353096a1e4c1578d0b0f391ffe020878f0fbb07cc389479d9cde38823c7c0410e5f03d432845cf80821dda201cc3b199a118c66440418b9e36a426880410f2a074c26c81d509a20104152815b04ba05742e7884f0f3a06cc11e8233080604cc0c584f3073216e42c785bd0a6a0ffc1c183f50c2605f42bf8379167e39bc15784b50e47187c30e813f0e8d184e3a1885d0d5915fe3678df70da1100e2688041026603d426c81d503a60a943ce817902b6097403084d1109e18c4324865704ce)) (q (ReplayFast.packedGroup 6 0x137c268847a84fb09f40a743c5878a17ca42ec4a707dd1f562f584a70a3e148c2e685e308760e9c2f247c18f821f54412483b84e6039a3b5c2910ed520c6196883a88e30484238445386be114a0c4c18d031115be27b856e85a30b44418485985a223ea403c2d1100d213e1688904909b0b4446f484b85a223d2424c2d11211210e16888f690770eb472348359a722502415c0871a21205632a8230901f090c3cd480d832233fa153c4d11b6108a61158229099e0a9a3c8c25702b61e4412c45a78562169a238c20104bd11ae235847109d1200e26f84d108f11ffe22883cc8ffb0c3c6c447e384ce1d823efca5518f204e456a47dd887a21c23edc2430c590a6627b82988fb326445d482c917391f2e27f847a8f77115411747a9830e23221cacd97072913f627e851c8b770fe472944af895e16ea29fc4fd0a7d1e9e158852a8f43115411542f785ee177a08ec11d04ad1e7628c876f8b0a1ef23b5c76f0ed51e6e28082a08afb0f0c2be411784ce045a3cac4df03d91e4e22084c28f231334152478f92ba25641b289568f0704fc29b478195a62b6c1b28ad687e712c42fd80d307e515b61d68542821f061c087856d0ac11dbe1348e0a8ed7386c7054769863218ca3b1cdcf107607c23a9c22f0e9b0f2422f8e248e970494495474989f2110423d47478aa2035c693473b82be13440f7468181f20eba229c4530d011ce626f84d108fd1cc613b8d768aff14042bf472f85b60b0a396c27f03ad06fe0ed83db105600240df472983b62892393c1db0e290ebe229835885f30ebc17c47259642076c5b54723880201020ffc4cf11a9070612481ff03811c6e04281f08e271a24304455188be37722a4c1cb0936097a17cc1c70bdd08de17c884083ef15440fac55f03ed06861e083b30df2076c2a885490a16157c0d083d3046e07d2386c1db0a111c1e68986468a9f0fc42a78d6482830444133814086270c4c69646f5846a35e2131c26311820754406892703a221bc178888503b6214c2e885d90dea387c49046f983b6214a37ac28b051e0f6c1ec886f1c62238a131c26304c2137426a84c084c7098c41a8261051605840b482891236052c36bc13b1c15098e145828d1a4a22641a5892d04c2137426a816102d20a2448d84bf09561d4c3b0824904c621bc37081d302990e060ed83808ae305840b481488a7f09e4152424d871a1e0208bc24d0222045c2b8830d0a7e02dc03088608dab107406088488247048c199836a8da30a14077853a8d8b140c150464f89263582316c2790c9d15fe11f845508fd03de14680f71a76115411641479b4a051a2a1cd830821142643f81a28a0f026c032444d803e04dc0344421802e039a0c4c185031218b219cc3f908990c3e2bf89fd027628aa06fc17f1c25004601e8011058a0b2c4014011802223f2012c1990096141a008c03d12720b9447583d905d6205402682ab0f760ecc1f586c5003e00443ed8e3f11a6009449e86d101be06d442f40df832e0c3a012c345123d0046175881507d6007c362893907661eec17288eb07b20134155838d07160e3c01282c911a6037c0cb82bb057a142400883ad002a15242a18339110224441088421041a2272012c38d071e008c01286f48d8b030405f86c48da3107c20e86c5913a38cc48846a389ca134c20846a188821f7a194c41d06511a6e281841089670de40c084b2854f05741534689887a0ec2093c1270d350b46168838307121d8a168c2d10d4112760c9829e85a30b4418682d9067e1a22094c129093a096a350c38507061dc234dc12300311a6616f83688b330b6468842d18b320b44491469786060c1426f816d06b91a261b4836b09b2372224ac49509320ec22ccc2d11266166419d89128b330b442cc837b127d16c604383088b2f137c180835c85a3165c2cc82d10676243c20e867d0b3a17a43e482cb116606dc3ec42d18b320b4425380570b6a177c1f745978b2e203c48e859905a20ed4253869705d223922cbc59905a20e241c1891d00ae16c42cb8317013e221a168c599070a0e0c49482d1103a24dc1a3833b107e245c09c86890cf90b46494859905a21624288867d0676245a168c93705d223c4494859907120e1416883a705961f8c1a3833b107e245c3e1859d0bd21f240db88b88d2f0f6468a86668cd7199c33580568cfb0e141c3841d06450dee1c28387083a015c3fe832280af0e141c184a706f5014e02980571a21199e1c4838507b20b422ccc66710861664410892f128a0e241c282e9067623cc48c83d905a2196668d86768b33199c421867d0b32196234ac1390cee1a263fe837c8cb30e241c186588cfb0e141c185b5127619ee09c837c8cef0e141c380c1064919c6169866b8b0a16ba333c347125d196618b809f1129193e27e82a08c8f0f6416b463d851a11542744633806a0f2c15f462b88b60d6a30fc42b0415187615886f88c2b109421184e88c27125471e461181ca3632306c8af115a05da227c451089e0ec2305c40108591826229835f08f1181e280851c8c0b13e425d45ff87de05fc00145f985763a0c2f9c3c909d1179e00982bc801f1074007440b9b8207c42058e82805b00646c6802d03e117261d68e5e8b830aec16080311a2116a626c84cd0821164603c814e8533063414c455b8aee156a079c0f30079105e27f84168aff) (q (ReplayFast.packedGroup 6 0xe5a07ac1db01e9169e05780a902c50936126816a8adb13fc2b6453389f61302085c42701b101b6036801881e303c408585a70a6522fe4e18c8b059631da45ec36108be092a45dc60906be0cfc1d748b99b4a0532093c12706d50ac60b2805f1a11096612e812105620962240ce4b09010f8619e83e082ef22cc5f8410182ee0402459c99d05922f0a22dc45b079922be1458162915b11ec1a2847e858f251c1638cb505962742163c2c5058e27ca36ac01d0da918ae1da87f6836318ac0d848ab9bf221ca454c45904611ed60c8882e8edb0fa41d844ed89e613b43da43398e2a1cfc3b283390ed920e612f849710711bfe314837906e61bfa44ec4d7113905f60be80d88ddf0de4377489d87d2116244dc12102c6033c12f489985ba3442408c243102122561c7844288ef11dc0994883831e0522056c4d704a208c2053c0ad014e058a438c45902d500b6009802c8d4321c4350401180220af243fc4f90715079e0f38230849b093422d83b090fb005402347f58fea256a42bcd9f09a2147241cc49b07611f4e3e989ea88b3117422c83b0892b1254204c12706dd1016204840510071a244014447888e2372236c46d08e605aa2fcc71b0bf120b606c8d8c88ef1aa43b683510eed11be237847702d520a66e28d6a86ab0af443e83551a8a058a413cd071bf2017a411cc1f1916118c647481f89aa139c2084819984626ac1658c1a9023113c23d4809879a12323fdc2a9055631823ebc5f308591d063a08a5c8fa7040c57e415382a6325a25ec4f9097900b600a802c8f9b135c266847a8ec700bc3198762820304040b14207840e0ec205bc193016d1dc618a875a8e83118c530471d894e12b45dd470d805236e2372ccd517b91aae6b78e348d330d842928d6a8d0b04cc72a8690839b08040e680188d07049c1b6466983960fa231ec49506d1129601584a5008d187e09d86688c3b36bc6b54615895a12ac66b460d832e13921cfcc47027229221cec01f009a0f6470c43258bb234da191c365073a0e7c3de8d1b064500362c2859d0c8e003419245f9808e00546e845c781f635aa012ce35004a1462297c01f0a5e000a158c2b10419153e41387648a5b0f6c2a7417590e205d2283c49506dd0bde1db84a705ee2172274c01f11b113961ec82ab076e107469e8d3689c30304071c139003e1b6429680e289a7007c05943a98bf6368c6ac4329876e0f641558365083a171c1d485870a220ca2259c16b09760a2c13f4481816e215406c8df8824b049424044a580ee392a244c01b0a0d11ae19586988857007c09c8d288067122413384b28023004401943c580220f1220fc01108d51066008861e81ef004407b43eb802220a21c7c0110c290e3600885f88717004431e433d802220b2158c0110855034600880d083fb00443a04177802233da0bac0111ab505c6008841882d700442744163802205da08cc18f023103ce0088033057d0016006800500c9038606080bb8556065c028870c8173220415680c11ba900f60ed81f68023004442b80e1007a02e41f5817501e61dc471981631262187444d80bf083e1f242f480bb03fa084c0da86aa82c7138405c84d301e611ec40c40f3868a038405c861d09c205c4079819d045e00f419f8e3f11a2129405c84d309c211fc1f580e102ea058c0b5838b05d60b940a4881110fe04e438082390dc905d605c84d3071a13843e680b902ea05c40b1816b0c19038607080b909a60e3427082b10f9a1f5a158c33d10ae0fac272813902d6058c0308149071a0e3c71f83450d0a1a0c15888d089cb0cf401e8e3f068a1c7440844db85261b4a19ec4db09ca38fc27080b909a611ec19e87d31045136e0b5885702c601840a484d309b60e2c25d868689cb38fc1f588570172136c269816302d622f445488090ff6052409c84bb1176129c2724809817238fc454803d05d60b1445547d391b600f417582c512150cf671c803c81c30fac05c84d309c2036c3e9880901c20cf423d40e181b61f4c4048e3302c605c405c801d007a05d41c6816b06c2226c30680bf01c214c42f6833f1262107c3e448098ee20d1448647d38072036c1908771017236d407947718172134c1c684e108f60d841a646d98b0a167439546c18ee20de41b986d88c3b05d40b8816302d620e205cc1b3017113961c6838f0c3a1bf2194c647001a0ca205cc1b710ae0fac27280b88d47026c31840b982ea058c1c786a30d8202e41758d2e817305d40b1838f017219943e946c189b605d42698163071e202417580b9097619944858907094e19e402186c0901305d40b1816b071e0524058831f0cca202444186d782721ae604d863a8c7318fc31b83730c7113961a284d309ca1ae42088163036e05d40ea80b1071e199418f88f88d731ae40b18857103e134c152816b02960fac27284db071a0e3c46186d704b609743df8429048208340e580150d12221e15e87fe910b0af41e648398c1a1f5c081883890ff239c1b2890c90ef137c2164871888235fa437c4ef10b521a66b98dd08383107c1db84a907b610ec2f485d10176070236ac1030da91dc636d83770ee1218e16a8d131a6d20ce3f08d131c4500ce019883290c3063c03a86ed9b4a0522375c08f003107de0fb88528b47168c2f046e381de1ea2363c6c70dc61bac19c86ec90bf0c4c31985248be7) (ReplayFast.packedGroup 6 0x2c345ac8b5516b62d7c19183c1001d25a60e888a70896025413f83eb094212ec05e848d07721adc4a6896513fa00744a749658036007c4b4494d8dce253451d8a3d141e28bc519895f832e0ca24a6c4e90f1e0a1c5a88b5516be0f64007478f876e0ecc5fc44e997ca2d7455b8bfb09d22f42373cbf1146e2fcc2428b588d6f025437389470f1e000400f89670d6e25924a3c01b003a281c4fc84f113f51b9e4a089470dce1e3e4af89570f1e25844a683b310651b9e4c083ef0bc2148471a86e6930327944ba89d9131e27dc274c41d09d1251e4a38981131637644cdc54b0bba0fba4c5ca15141a285c50e8199065126065388a1b144e02ee01180ba928f251c0328e350006013409c8a9c928f146429185470b0a16742f18dd907de2cd43958b3c928310c44a0895d003e25c24a0c01b128510c64a089f112ba27bc4c5843113d925064a089430ea201924a1ca19150e13c451149418a32148c2a385e31bb22d1c59886351691200e0c98801089609b46fc880301b11b1e38188c70d8d24fe1e081a4927b135c1108d7f11a124e61e282c0926715446f982c2926306cc0e981ea924b1614490c04d0c8d1fbe580897105922b923eaccb3059233c23d2c3b70da91e7e126835c8f1724846b384428f0f37e40a846e7919a261a1bbc78b0dce0ddc3c3479998aa26dc1648c2a8dfb2eb45dc8a2b17622eec5da8bb707b20ecc00746b1876e1f52331c7ef016106260c489248cc3062433181830cc1198e0c489250d61197e32f866106e6198a37dc6fd06e61bea377c6ef0f311e5e00b832f11810c0618088708d6b1e7c3d2879706a21ad20a2c14501cd081e00b8207039d24b60c180a2925724943ad492997d220464f3809b14fd1f7e6f982448e331c640f987608ea3012c0268b7a84df09bc3a8445b880e116a1aac02f06a910e61da84388f5714044084705976604f45f447018f561c1438583730e011cee150873b053d017e0b2816d00bd1ec6493813d027627fa3d5c7ab06f20dd43d8425d841a0974105472f8fbe1cba493cabd184204e452041ef9b1a35cc0f746918d2204ca126c4cf049924960c5864a924729a454382c912b91a46388823b0d21225e44b875c923f2d642e18bcc91b72f1416489a2913325a455a82c915511f7e46d87de80d701ac4404251844209440b546ad8dd60c221e8c3d10ca5102e00c86eb113100464008010866b22ac346409186c23434356408d8816023404882bc854f17bc6d687b6812707ac15381ec80b30cd4374403180b200c404948db827604f4501488b827204f456e43358bde0cd43db46db8d9e19fc6a686da866f17bc19b87b79b1a07aa3d5c7ab0f6d119e279846681cb2244072888a9157039c48180c904ad22a63bf83790db9172669c86330bde17240f5482d8366056240bc817123d1f8e22c87959206039c06382308ed738dc45482448dd307ac0b3816d10591b0e3ca86c2880b10140f640e581ca22aa0acc1ed0bde07ac26f84d91b1a032c0ac46c38bde07ac0b688db1b191a363b587e31c151a2e36183790d19158634585610dd11bae04586ea9243361c6fa81211a05116e159845a80bf017c685491f9a1208c2467c137150d1ab6467836a8d3b1a7435682650d3d242608f836a9007082c7278418849b135c26f84e3049915f6401820c84cf1b743bf82670e9d07f65cd89ab01362902095c1fd121204aa22bcd310af904ae0fe862481e7118c1da86d48027115c07982bf002604aa3b8c7710c95246e00a8093115d2376021818b1a462372489cd1f18be12ac62b42b597762ee42538bb481fb03f415a491180861a1a487c98103b6263a15ac08f056924366e78e3a8c230f0430642b182da0ac20a4c15f0c220522485c1330eb608ec35347ab86ee1eaa484c1cb0761241e18c82ba908310046e840b3895202ca15dc633057511ae09f846a89330d9424c40679ada019c5d042bb8a4a0aec42083c9045d232e67588cb13d5189631283b0920b1164115466d86ee19b22d8c31b0b6123f64db84a7137523ee362831e84bb034c12e48f9915e083a47bc2c919b123d605f80c1180d11ee6fd847a91d72b741628ad091cf239c16048098c0a1fa440448e79ac60f12471c4910d6511e627184d508f1237e14688af1bad227626f889c9187133c15043eb841e393c1f548af819e230a1fec3fd0799211613b814e84a7093c107825303ad200e06980cf115e082a23dc84504fd0f7e27c847a871f393c1c740b787be101c4014087810e02da46dc205046123661ed86aa90eb08ec099423f8a02115411f4871851a21c2397cc7914ea04dc57846ff94fe04dc57c45ff8dfe30f222fc4ad027a17fa22ec45d08be1cbc22c477b805e21d22fac4d7099a11e2224c44901de17d231ecdf9016d0cc6198863c8c0335cc0f8456788b236ba24cc5671a2e388a11fc23f13b911ae0c0860088a7126423540f981f2114a284c1970a11081e0908206821710a408542698ef61d6c13486da91ab3424116483190620d82469c459045d1de63aa87790e2123460e88e6091931d6c35382350e79081e103825c9187034c0b146f7919a05fc69b44f180460f0435b432d865a0222140c24304fd08261048457041509ee278827b05011b36366852b0ded081e0e5820704b51f8e3f187449183342c1ac44af9b061db21cbc4ef095e))))) (q (q (q (ReplayFast.packedGroup 6 0x74460b8a3f17322d8c1ed80091352006c04d8e350a46178c70f8c148013000460b81d116c6075451f8b99064a2ff460a81a1036a2c72000c001147e1e141928bfd001230045cc8293182e304c26184ad0f450026362829f0f360a840ae84cf045a2452000c00118022e6404f8c05182a0b9460b8c0318260ecc1ec804d1a6e17642f085850a421ef42268c0906822aea000c40d13523054600832517fa228c4508001036a07e45cc8b1d0aba158c2b283c10a8e14842eb85e3034606940ee81df042a085c60b83b31c3e000c1e983d7026204d2000cc0100120004032851b0abe07e61928bfd17320a4c0fc4135826a1194301440d982e2e64600809b08be304a192cc15036e26a460b83b305963014607833b05ca0bac1a38c09180628fc6098abb01821b641924053837201141d580530752159c4698017082a392a029c3ab1bda17cc3ff82510f76159c15d80531c950fd60db800487c314941af83a9889624521d2c07904fa0d2c6a743a39d0209121d0c7cd09750e6e15d886a872b384c0bf87e0867b1bac19e8dae86ef08e41bb435d851a11e4122433d89be1d3418540a589de21bc0ab80a48667164c3d341878896153a083c187072a041a152c22b08520ec2128c44b0fd507066e7831e833f067c73a8cae829b302c5c58ce90382339a002c005031e03e403b88910299001603b80b5054a001407380cd00ee240c0d980f91bda0b9446288910986112c1a3836b04a21a341d040c58046031207cc0f900ee0cba07cc2a5000a03e41a386a081f30a946f680051cd20c6c03b88911b7a09fc0d980e71206074446880f910721364443417d82fa1a9c0c2875a865f2314448818f07c221ca195c33919590a9615287f1000a01dc15280b5061a08f406d8233089604cc276844b0e7e1ddc37186a8854b001412281b300ee02d418d88c511220a944818dbd0f2a1f8c2a889330a920d8449e84c30d1a318a152c33d116a02046ae4231913a08c2134c4ab19cd08762258702831b06346f386fe831b2b6452c8139191105f60c3818d0d3d04ae10e857c81cb2efc1648be2800b01dc00240ad967e2fa2002c00501ca231444880b5036602b426182e502fa09a40958193054a02c42678df90f2e004414a412b869a06cc09542698366039426187fd016a0b940be831b061a2314448823306760dac13481931bd208f46a382a501620d8437084eb099e37e41ae80d9055e07ec197828789561c745fd426984d20a6437786f104ab2fcc2548bf482fb2c445db83c10dfa0cec5d9412b8d1a075c172839a815b001407280b5061a231444881b3089602b414881931bd208f46a38d5f054a02c440084eb099e13340418df905ca1024095817d069a1e5c190847682fb112c19d817d049607ec1578339012a0e8c1978255076607e42b285e31a6634dc6614255951204dc581412b889604ac19d83a082570e4419940ad800a039405a830d118a22440d9844b03ae130c18d82e506561a340e481cb03860e6c1a680ad04aa04ac26f804107ea0d74120828687472a1c6788cdd160215ac679439b83960cec1288d49075215e421782b90ecd0cae05a82e50986039446288910366112c1cd834d06560e866448c8d191e129c314432b8a0e0cac1b783a90bea1f7a1cdc0b505ca130c07288910366112c19d836b06720cca1c8c44b06731b043144333992232545938c9318da1844640432f88960cbc1c88702865f112c2de85b90ad2163c2b086cc84a3096c26b85f50d7d04ae225846f048a141443840ad8d1a112c06c825b0032135c26684d91b3608c409582b90671001644888830009003e026804b16fd00164628891036602540e888a7000a08f414e87f102a209b44018df906760cbc199800f146a2fa45f78ab10d622fb2007c083012a003c473895b15020b24128400f9bf202f4041809511ce003c4a3801f12dd003e128819f001e02b4025800a800b06cc0e888a7112202d4002824107360d342fa8d490c0a23421cdc30d06be0c6c143c44b067109464e68b2d195e13c45ba419f877e0f0c5a040ad93120b245c6400f96820b244be400b8552076c0138508800b06cc0e888a7118a224405a844b012a091418d82e5127a08c4002834d075217ec3b3824704ea02b428283c50966103402083d516ae28d44b286aa800b224412280b5127a0b9418d821103660744462844b012a0cec1258361069e003c28284a1000a20cc4b286e7129a13a41d0839b07e20a1c2f0846916a1001604a800b0ea200141d18947003e25c44b3897712e625d41e787c08017025400583a107720e8c1cd82bf004209441f885d90a8e16741d2843107821ca40cf4431942a285c3e189f8874b250c4ae425194360f04546400b812a1adc4a0800b04a2262c4cd81a484a329f40608a08800b0254128875107420ee41d1839b057e00841d283f1050e17642f0859d0a4200142f58327153d0e961d289691c6a009428c84310a8e076c0cf4969961e0f045ca4751812a1adc00580050a32148c2a385e3034a0fbc218ca9701822cf2128c4310ea20e841cd80650a46178c1f88b49078233c2007c0b506c20d3c4628891048a24f4125833b036608c4172831b04220744453844b012a25a4123825100820fd41ea883312ca003a419ca3b147a28dc5178a1f14661e3c253832386ca20ca007c6ab16a2) (ReplayFast.packedGroup 6 0x106c13581130c6101ae14581b707ea0d144f581b3001e0744028828b07ea0d2c1a2809501f209c42208245042233ac5418b43031a01aa07cc1b7001e0744028828b07ea0d1419f8dfb112237fc22580698672339a007c0510516091c0db81b304660a9c0eb826104da09cc13a806901f202d4462833f04b209042398475069622ec4f58a83001e2fdc55b8b5d0a122f92007c01b001e2c0c5a48cdf172633c401182ad0182076c0258478801f0c34225831b05ca003c24485190a8e03f45838aa107022a5a07ec1390d8d01a602881b3054e091c0db8069068203f44f7898f1342243c4b089e50c82049404f89d905ca277a07ec05103ae01a4139826d03660a9c07e8bf714762d7458d801b0332012c0de854d110208440a28215048a097c1a3834b0be906f61a08be5055a06cc58d80230a2602f4073412587ba359468b87bc81fb091c07e8b4b14362c3c00d82b281fb091c07e8a8d144e0e040ed854b0c82154c2268d6505ca29c207ec09b0c820d1c3d6406980a206cc1538247036e03f4034897515422adc54b8a0903b60e0468781bc80d301440d98247036e04944c789a1121e25840de804b003e155429080690a1b04e44f7412580a2075c0928a2716ba14341398b8901360b2c6fd8b93170a04e4172863706ca2dfa286c33b171d049602881b3054e091c0928a3b0a7e14260d98b1b00460f040258199003a0ab406085090a1a154c6b28bd105ca0b2c3724125803a049450d82b381360b2c3558b3b07ba0b9459a412583b60e042a58553037a359453882e50826113432240fd93e62fdc5a58b95151a026c0ed864080a307540e98079115606cc0db81d303aa01dc174878500a2203c11e87910f16352403882eb093219941a683610d2e0acc07e8019024a36b43124499970a32e43728cd10932331a070c01d00460f040704051854e091c17487851c1a268455b8b5d16362f4400e819900460aac0288d650aaa144c060853f97da0cec5f244fb80ee0152278c4c309db12ac37044e981362fb2226c09b014229da0bfc3d9009a16840bf844c897712ec09d8137151112ee52f8139192511e61e0850888ef026c37b446f88de04ec09c8a5c88df233c648446994b22a142548a8284d715d41354465803e1bda1a9ca0915be014c58184c3029e12ac49a4249849214b2199c33306a510c61db86f6885f0d140298ab506762abc55981b5036e2a4c55283c108c62adc1da841d0baa2092066c2ad01990eb6145889a86630eb4198427184e2193a0c4c1890cc109663df876a80270eb4009425385160962069c0d304a5048e186842f0cca369c16c84d902461bac2cc442f861a046215bc1cb0af2080c22c82b6880f110430243e185761d9a1b8c11b11210ade72e83b1056e3a02183c5a909f612ec21f8542841b33ec1d881af04190c0e3d88927149a04dc56441f9849a113c1b04147810a1802098c04d06e2170c2c682470a46172c140408b8826101c688808b06060adc4158307028e07e41e581b702610dde59f864483f3101c415830307960adc0a64147880e0c0c1598361080e34444158307028d053602381b8828f057c6f48e0c826306e40af801905da074c02a81d500f222fc09181471c1a203c098414783f214fc6ed4131875a383419c8443047a0d346a4814c80a704c4029897682632ae4584813114160b2c1758af482632c2458583b30136006c37b8aed05ca0dda029c053089610bc3138ae880a706dc0da8acf085e2ba401780470262014c57f83e1058104c60da8ab9085e2ba4017804701521dec0f88a9902621c9c5514131836e06d42178ae9005e011c05780ab159e0744570849d028e1fac6ed8579026110be58482c515ea2bfc17582e506762c2c5058b0515da2bdc1d98d3707b21dbc2ec437785962bd219acca911ee2782143c265050d0ad638c8656850f1c3c0f9864884ab1c041bb868683db291c09c8ac28363070c706419b9a161e7a08ec0ff0489041e1bc866c819b066c3f240cb9c4e06c2063c2b5050e095202ac1d500aa0d2c065880f0f0a036c03c80c6819708f46bb8421120608f446188d4818f130c06388a90eed031e09986a9122a1ddc08380ef0e7d015606581b30f0a074c0668e0d126234e441686c30bde07b402a807902ce341421e8d5105c6031a066c0cd0196074c0ea811d048a01e43c98334823b06cc0e981d500f21e5432a8334819b032c0db81d5132607545db82cb0b15032e1a580cd019607541a38bb28197032c0e981d5085e0474455442f885e075426140cd8f0a383403c81d5019a05661a584c2819b10c406681d303aa0cd41758818819b039c06480cd0842074c69c81d903aa06d40ac85ef03da0d2421f8d5105c60cd460c8c8916ca126460e443183a61e146e187ea885f01e434642318632104a065c0cb00f2039a063c0e7048a031c11844158ffe0ec2206c913184e30842538c2483d307140f484df1b5d0f5e3bb844b0ca10c9669b8293809a385a0a2c0c90289085e1ed8d3d1a690856065883b1a4907e60928d7a83bf36ac2db4135826a261c0db8b67036a112c03b81dd04a237b448a41dd8562227411741a580ee075a0d1c89d045504d60d1803910da06e409a83f48347068c5b982c916f9068e1e5803516fa0afc18d82cb16ed04d61a28b7882631d34115400988aa0f7a000c00103aa)) (q (ReplayFast.packedGroup 6 0x23cc410893b00a6246409c800d0b5e0df209ac04b009a04d2134c02f0d59098e42b81d10939095e4ba850d12c108ee38383ee8047008c1fa40058046001210ac0231271081e011832e8023008c00840138046004a0f4c02311f1077e01188ae837b008c1c741898046169a080c0230201029e01180a682eb008c0ba418180460d520bdc023083d05ce011841882e3008c1c6416f80462002068c02301a105ae011817082d3008c0b541638046058a0a0c379030214dc6a9814082cb008c1f58017123505860c286f482b3149c1eb414582f614f2098c23b09e9048e6e181a703d21c6a089c20111a9042e0e4801881fb15e40d680c481c32b740708ad515be0ecc17282eb15a628041ec8d37009a17642c282d70f020cec56c40e181fa0384162862715a103f6165896c81f317442a381be81e70ec40e78497040d038656e807701e625b40708ad5089606d40db8e4b157a12743f5875311d503ce07080391cd103860708ad101e60b244b640f381c22b4456f83b308960b940db81b515a62af424e8a9507b21fac1f6821108ad038622582e515a60bac18d8a0101c225b40db8abd093a0aec3f540e195be0ecc00d8477154d03260e182a6818b072c0e485668177070c12b816703bd02e60d487b680e726845fb8bfb17ca03cc55b407180460fd40dc406988c6014a027c04d19610126172830a8047139c26a8411004606dc27184d5115a0124313816f09c6092c1314049812a008c0db84e309aa22b402782f1051a0a246b5807711621fe445b845f007a01240e888668047013c0b98161103e198c011404f809e21e4446806911260ed40db87c709ba139c26a84e3051201c40ea81d1111e1fcc432801b111212cc253812d072901c6034804f10f2137414584d5051221ec03884bf0d1901c60b0816900e20d1c0a5407185120d72034c263009e384443c404f911a08cc26a84e3115a013c71c8892809f0d141314049851a0a243f588a480470a3c1448e0c801f008c21f8023001e01240ea81d30349012621e834b036e06cc44888c502161e1c12c403780e60dc4441400f804610f401b8049068a003c034834b036620f412c4037868a008c213842903660a24121834b006e074414e86e9112a01045f64037848601241a28023084e1094211800f036e06cc0eb8bed00d6013c1b4836d0d060174718816502ce00dc460808c80d71c8c34d404f836e0d141a58049024a2114089833913dd01261a28023084e1094214800f036607540e980550dd201244078bed00821a6c03c82e906d2323419c804e80a301c4460404f96922e4c3908c1080930d140e9805503aa008c213800f036e06cc5f680790d1a0ba44e48b2b192e321456f8b7101c231c2011c04f05d6014402783450046110c239854304860d2c024800f00d215c423687ed063d01a6346827f1919014602783450046110c239854306960cfc02481b705d62244441836d00d1013e0db8e69068a008c22184730a86012466586650fda098c2364023809e0d2c19f84130046012435983a5001e06dc0d980511c922fb403580b903a60ba41f483b10772022c3328af3198e2cec65c8b85003a030405d40b9882603f2028c04f08820d2c209802300920e940db81d50972014416384130cca0bb416d83b1078a0c04707405195e6277c5ee8cd10dae29da027c30d0046012421981b304660cfc2208051009e17bc17c88691ae6373c0e883b1002a1954442404f860e1acc1d2804e80a31acc6938244809f2fb42fb8557063a13cc1cc807f0b7a196c2f88d27009d008e02486b3036e06cc03b8e6906960b9419f8345088209141088ceb13d62d0c66d8afd1506235c65f8197004602e2024c00f036e06cc26b84d900a212dc246848f079a012438d80771cd20694462831b067e0d140e783590bcd01260d981b700a212dc1a2834b067e2fb4247848d092216a40078049018a074c174849901161992062c1d705da2434718404985d60c7c17281d71b9e073c0248017041e339c4f58b4319b632fc60688d70189014619f834508860d2c064800f0482090c2d48483086606dc0d9823301f201e40a7826103a217bc091849f07c60bb4186831f05de01440c483bd0b9e0bfc2fb827b072e03bc2b7885b0cbd048e484812305ca332a07cc243001e1a341408c8c819316a426e81b700ee2244734832f05ca0dac034406b9bb62722028ca3b16ba2f444b28130801f003c0e8805101f205641a08dfb00d609bc48180e7068e032412d85a900d101ae028800f03a203e41a08dfb02b201ac0db8347028a104c1a582e5150627ac6468bed19ce336c6778cbf013612ac1b2866e828b003c0e880f902b201ac0e1834b191a2fb46778269077903e6035800f03a201440db80f9092614cc0a280fd81fa27aa0a2c1d1068a130a07ec125029e2fb435c8a8281f3014400781d1024a01ac07c80fd067e0d146fd8112824b12ec56f8a09027a2c0a089c14f150613a431c8ce681fb044c25d80fc82272adc504809b06a503f60a780fd14be1a8c5dc40fd81fa13b43188bf301362a2207eca910d462fea07cc051001e07440a7806b036e27244ba89ef129203e44f2833f09da27da07cc1b700a2258400f800f03a227244f980c101f218ac4fb40f9836e268400781d11392070c12380f9048611cc706843d0a8503e63df8443134e) (ReplayFast.packedGroup 6 0xb940718c3106960d046268c530652311204fca4b054e314461d81870232313c04f85e10c6a0fbc61884a105b20ce4626409f85de2e9404f85210a2a166c00182d5062e30c416c8c4d06ea1dca153cc3b189e0a4c4da82c50c4e30a2149cc4f052631441d98ba505ca30c4175822514950a4e1658c3a851f0acc518427b874a1dfa13ac07d051d09ce6558ce105922792127c0c1055a013428787c2831f063c3764227803e00744a9416798fa129c63c414982ce052206fc0df1a6906fe071814f0606104c36e40e38402038c1108345067e0bac1728a4b003e089c1a28c310402007c19f83d9049e2e9c62a8e1f0bb217842e885470a4206d44288b23060606fc0e88b6c849f0f6400f81390526093c0608106849f387c6244227949e30dc6258c570182093a071c43305ca0bac110822701c60cec628422784420bac10080e3044e0cec6264227844e0cec6184227894e0edc68e85e10a42089c09c801f10a1089e19d8a4a81c708040718a491896311c1cf839d185d038e10080c1044e315c52780e3186d093e09c8106844f08041138c55186606d43088b22844f0edc20e84a7044e291468e85a30f85089e25383b70182007c09c83950ad6089c36c8c1903a22d9a113c5d910b908861008c5918be0bac1728a5118ba30e400f813907b2214429185e31c3d083e060872a840308844ff8201041e2b0a112c01b08ed088610082eb158508061868200841f2b2c56682e515822b241ec8e1f0bb216143de8ac506762b1a100c20f040225ac5658ac3058a189c55f420f95962b3403b8ac706762b141a28053012a27fc20e82ad07662b2422f885d094e2af42ec85df0b9a10dc1e781d109462a6a100cacb05962b0a0e4c51d063d04ae095820f04661ed42d48d6b0402088418982730392377a110c2330f6a083c6b5890708250806119820f02561ed46b58d2d1c0203ec209801904020c6442f421d9a56053611981b50c3904ae119821d041e0d8411082950466380409580fb0299088610782330f6a1c8c20888291c0208cc10e8413041e1ed422583a50442171c0a6c44b046606d40a6422186c20c3446582eb05ca1c7c48586910fea24a40f9809b13d2274c1d9804d07b234dc2ec85850c8e1ef41b986b4843b37040b4421597f6118c5fb412b841e08cc095420f89fe08cc2b687d70822082e1fd8688840f33442548cd280db063c3af806d1171073e1db83d30ba6177442e41cd80ea081a032c095026a01920e5c3bf139d05e61e482b90f2e00620b7c029061505a6225827b0299059617c856682bb0edc23b414782ca1efa095c7b51ad5041e36c851910a1034e0e88984814f18e4083866f06ea19d2042c189015202bc47f81e880ff0594214808502b6057403f8493041e1a9400b814707ca034c05381d680ff01fc069c1b71cd101fe0b280d30256130421481651abe13e467e8147048a080426884cf09d602140ad815d0312029c186815f02f20e9408581cd00fe072c1d882b906c101fe4818245040233f411984290866042c0e682af03960adc1d882b9031a08741cc85bd0b7217c42c786cd00fe119c37986c9099212d2095c0d3010a056c0ae8189014e0594214860f0bf6083c10586a5017a005c00a8147039e38c41ea83ab001e0d140958747058104ae04a822081a702140ad815d014e05940eb40858852034c0a380850255034e10a83a5120605946af80950852074c0db800f118a034c05880b502de11041a2833f010637e417282451a4e02f40b483d507560b0c110c18d195a1fd419a80030a32148c36c85e31c3e32f210ac165034905a600b8201039d059625b8407054e0b440b48225044e088416383450852093c25c84b702ca09d41078015042a16c403b81b903a206240c381a085a305941a28429094207546b98041012a103c0e88a3517da2fac5ab8ab1003e1212163c3451a4e09d42fd42a784ea38720b2c42904ea082c163816902ca0744153889c8343332461d8b371702332c53981a117ad0596214827504160b1c0b48225097212dc43882d1074a0be40b2827903290b1e168842904ea083c00b83f3058d0b4621484b90a8507b60f68c3c858f07543f682e3063e0bb2159c13915590a9e16d8458839b0e8c1e681cd0761003600686d0851f003428b428d801a14ea145c00d099505a625c84b702d109f603c827c851333e446a427b805e06e2137c4f9074109361df8b1280af114c126400d84de015c006884306920b4202bc2eb00ad09be02b82eb00ae21641c482e904de213c42686591c8109be006805705d60cfc425426b8c6621aa02bc057001a0d2c13582d1001a0e141c1833f10b21a54425426b85ca00341a5826b068a20da135c00d068a2394135891c80af003402b834b0fcd015e006833f101619dc2cf858700ae2014333881c80af0b94403400d80ae09ec409805704f62074137800d0cd60b94402427b85d609ba138c44b0d5109be02b880710b2213c00682e90cd6213202bc00d00ae213c137884b0676210a137c37b10b1015e138805705ca0cec472405784e209bc00682e511c219f42cf85b300ae23a2138c00d04de0edc1c4886284d701341c483850ce209aa137c2e511e201340068389070a0b4c2c485110b6a19f448b8341107e24dc135c385070619ea006c94510920e141c38383125e0b9417583470676))) (q (q (ReplayFast.packedGroup 6 0x2bc05480d11a0e060417280ab0e9600cc0b781d10985061602280ab015e0d043764181815e01b40c040f381e606141308045015602bc45c8033015205ac1a6418583a200720a3c033004503ce0198023015601141a3818f015e02a418d8147006606d40c282170be607c43ff81d101e506161a380e3015e02a418d814706c221ac6b5818183a20a7a0bcc0c70ffa1b820a3c7630301033e13f88ff11a100ce0678032824f09040d782ac824702ac0eb40cf888206dc05780a90156011421f80cf0fe206d409181d1024e35ac46f890503460b846834127815202bc1d2816b01c5048e3f880a9015e0e940b58655045635ac07140cf828e07a40ef810b03ad02b622586ba806706dc1a580e3015200cc09187dd04c635aa019c17901560114057834b0dda03cc19f82e5024e038c18d83450866112c0678443037a14141368039036a07440ee8685015a1a1c12a8701030a00ca079c2e5008a02ac054849d003a1a340eb810b11fe1df43a580f282f305e41a28d95036a06dc15640cf9bda02ac02280af0dda0b94054827f11fe1d2c0c48019019e06dc6f6827f11fe35a4468417986361a3c1a28045057e05e405580af06961bb417280a90e9636546f6816f84fe05ba11ac6d30cfe08d436741c58f7e38dc0e2422f88861a34212825a838b24146b54173868a027a0b7c68d003902260448193028e120208fc501023d041e1e8822e811f1e140df84d1020e023c023410786120b9c18540338e8600cc39e41018c4e092a019c6cf00661cd2037c0f91721016e48a809e80a70f041df8b2e8017011c0b7831e800306dc0da8bfb169a07142f9805b0c0e203c3988501047e011c43e81d503a209b40738173005e2a445cb8053000232dc025801f017e002a02dc1c5036e06d402d8101020e1eec695806f05620b947254101836e07143eb87eb18bd03f647f83ad0201016e0db81c50f9a1f5c62f81d1193612f43f581d303a206dc0da81070f4203f4695805b1bfa1a320e2c1b718be06d467782690d3105966e181c502c909a662f8bfb169a01ac1b08525052607445cb81db0d0a172419b426588961d72121c09f099e073c11cc44b113d0236420879701190646540834506762a3c53d8a8705ee2a320a2c2390289052e4b9809b140d047e227847e80eb064408f880d00ea052a07cc3db1c3e03e42ec416782ce31fa117ce0d051d01d603a8054843b1d74132874e830b08e42244113893619a200bc017022504c60c28130842f35fc40441998332085a052c3150149002e1e1800a84370c3445f41ff8d161af20f5c21b1451079e2778dee839f01b428e41bf863e1994147416d82da079a0a8c151002a09a20a8c40b031e21f2024c049063d041e22a8dae81830d8404f4089893a01b603b87d1036e05444488d4701021fc4225824300461efc71b8443084a06f414e8e6680530c342098664803b06dc0e7806d06760074150879b008e0d842678088803b01b41a380e106760d1400e80290826038c0df87410182118c64b8c8305ee3242060c01f192a321c09c80c1020e0b9463941bf80da00a41a287d7026500a60368347037e073c1a2833b003a0c7c33281fe803b01b40e781bf05d6104c00e81b503a638340f58029008d0076332801c839f01dc036833b068e0d140df818703fe0b940228127039d07fe0708c7f14aa1cbc63e8c7518f2129c1db84d2839f01b41a3814f08960254070834509860ce4649821d192101b6036847d1ad20d2c19f8441039e0bac0a782e506d207fc2258212843b296c1518c6c84270ce464441ff837e01b40e7831f1c0223b20e7c1bf00da31dc0c3866503fe23b2036c1bf043a0d2c41181b5045e011c225806d12062ffc04f8b25039e084c15d878c845f08741a58823036a00bc0e7cc8b191a3224647819f039d087610e8029008e02a4117421d845e0bac17280e1043a02546458c8d14b231ac151c3b308c9087611781bf11f608bc0718bb3043a34ac0a68e011c1908760da81f109be0872117cc77037e104c2a740b7860a02dc18441bf845e06fc172831b02de011a117c1bf05de137c26882fd05f60ffc3fd82eb0fda106c1988e7b036a06dc45682b7045e0ce46498a5b18ca31b459383b3077e0f6416a81970dbd08be680814f054608bc1a382b99ad6027a15bc41b0ff6325c52e8c6f18ce2ca41ec82d5032e0f0c28a8541076e3264159c345191506fe0df82e90e1a01dc02341bf836e0acc17682dd036a0b6c2b3834b037e104c48a879b0fd50ace0db82b7068e0bb40a781bf05b20cec2618413036a0ce46488c95164e320423182b2856f06dc411847d02650ace20e83c108710ab639c87fe82df00bc0b740498dd60122147c01d17ad0a2e2bb828a803b0cec00e834517bd00761568997068e2ab400e8bd917aa2f6c1da828f0fee07545d7428f97b22ab414782b2855b06dc5d08347155a0ab45ed42b3868a2f7c06d8bd905662ebc0a784f085672f645ef8a31003e0acc5ed81d117ba0ecc1ca8b528567129c5ee42ad86760d145ea8bd917be10743e485e90bda167429887c308562f1c1748a30854f046c0558dfc85271e6c48a409f852626d40da82a7189e30ec5d282ad058a30a404f807703aa01e40e98055189a307c39285c9040204ec36542a7854e3142156cc5108260a9e6278293136a06d459083c1032e) (ReplayFast.packedGroup 6 0xcc01b806d000a224446281cd00ae06cc02d807f04b1016e1308815045d015e019806d04660c342258900808b2bec5028aeb156200944b7403780da0912019c09f0066112c01b86070fd500de1d480338066115418d82bb0e9203ec093847d06961ce46b4860705ca112c43086890812044c346827f042500ce18d83e105d60b94011844b0472064c0e484fd1122231405884cf099a0204041822d06de35643df82890699004618d8023006608cc01b8045002235ac15d88ca80230114019823305d60c6c011844b032607246a388c50162133c041801106b60aec11980cb037100461758023112223140c980450022232a022c037006608cc175831b0046112c1b0833b073623146b581c9099e092c31981b8806f008c01b8033046611f41a587d31ad20bac172889106de220c67386a10d0d00de01b803304660d141374037806608cc01b83450be500de01982eb05ca0c6c01183470466181c0dc863306760d143e680731122220c01b8153024a136a01bc2330372224444181d104fe23446cf83e9006e08d40d68471041900de53582570faa04e408640338066003c0b9403385d60b940118095000a26ec61b8a4f0036027c1a3804d18ae080409c80630a3216142ce833b041e312a014c615040d00060db8001036a00cc01485f30bf2105c1a380450e6200dc0834045800201741a38033005206dc2f984170f9a06d425287bb04de01140ea82ed00ae1eac6f682db05be0f440df833900f1015e02e8001068e00cc01481b70be6105c3e681b5094a1eec137804504c20cec23d805704a2099419c85810eed015e0db81b5006600a42f985f9082e189c43e86ad1c1a06fa022c1b50bf206dc00e85910f36075c346807704a6189c706808e8067104c02e803303ae011400083470066164400e8057036a00a4261805b0066017400e805700020d1c2c8802909861a3412382e9008a01bc147842f018e021409d861f042a1c2a042c91f062219e2037c001068e164400e81b50676017401481b7010a0ba4261840d00de1a3406483bd17562e9c5a78b9f0f1e0c8a042c05d03ad0116019805d034900ce0198057000206d402e83610c4e0cdc0834033800207541768057036a0d1c19d805d005206dc04a8e4b06c201141a785251ad60804019854f05b6116c2cb83b10816106c05e806f064e16942cf85230bba021400f80031c6a04e45b64085949e294442e8a4c80df2c7c6248c4b16d203e45d1403380020d1c01481b703da291c019800280af00040da8347067606dc02b80771c96215424e863d0fa20d8406c826d0a4a082202bc1b7000201bc0ea805705d901e659c8cd1199e03e45c14057800234ac0db81b50e6218b419d84a506c2040431385250336015c16d8665122a17fc3bb406f854212942678100800306dc04f802908fa01e4209800100ee061c043889e8003104c0db809f005211f402e804710fa02e40da808517de2d14676806f0001021671c8beb171a1c9c5a04079836a01746648b81166e0a3c07c8cca80bb00a40db805d03a6027c23e84130266100c2a783d1010e225a02ec1b503a2104c0e98029036e0d1c176814f09860f9c02e856700f21274128840d06061c2203cc02903a607441a3814f098605e417683e7094a0cec0da801d0826189c3cf805b101e0d8202dc68d01923832014c02900b60cfc1a28079060e06dc2528085113e0302042c35706b2090c31340798052016c0da833f068a06dc0e28443084612941ac80c08053016c0da833f06960d1421e8441015210140db8739082e35a425287bb0052046403c8151015500a60db816f1bf60264014808904a2027a014c1d502de06dc04280cf0242189c0d086ad005102a60db81d303a2053c0b780c5031a08d404f40898112104c0db81a106722fa42fb831506ed02260ea81d304b9016e1a281b70c5a0d2c19f81b5015209b405681d500b6189c3038088815b1efc2bf8e1c80b706dc0da80a9082607540e883450452016c6f68de902be02dc055c6650341016e0db83450826016a054c62d068a1b1440782a11b2a38dc26782a50526027a042c16f11a2096a019cc410a46178c28f85cd187e310c1da8c3d094e387c1d3843a804b0ecc11240238066008c22586a9004a00cc2f9808507be11440ba4085804a37b4042844b012a15bc1eb4085804a37b404280a901a202ac056818906e21cb2056c025010a02a40688ded015600e4074872d054e0984056875b119214e2056c0e9008a02ac1868039088e036c0c740a98152034401987cd08fa02bc1af80fc810b009404280af015203dc68380330f9a17cc06888ff04be03cc0c4820304460b8407f82370829021601280851bda00cc3e685f3071613ac43f8045061a00e404a827f0236062407483d702fa0e642de8535020a036c430408581a2048a012c0d1015602a4057830d0072051c04284fd053e073c398826d09d6133c0b58271004a0b940c04025826602541d4820107ae02546c08de10e6a185c367874301d603b408b814101ba0092042c44b113e09940d180ad04ca051c18d8039089621d40608085035e1e240b085350af6061409887b2830b03440558184835f099443a81a381a202ac18688c7030b09840eb4085857601143b38d2d01fe20c4042418185623972079c0d1015602a405788ff075a209a068c0f3030a)) (q (ReplayFast.packedGroup 6 0x26f41db8063130a0c8c4d9833b013d018e03f80710402074c031407f809e0c34176807f03a6261203fc9bb136e019402789af13720ecc25682490a5a0c8c4d282471366035c2584071861a013c27d82ec80c726f44dd89b7061a254403386b0809f01944db89bb061a0ba4027895080ab26dc4a88343040204e400f83b3064a037c4d7898505ca0744031804f80ce117a01bc75d01561a7c03880430eba1d6c05780710776015402786d3006e1a7a02acd7500aa1c8a027c12d0eb602bc04180ad09fe15b46c9842d0e220fec2dd87130ead00de038807f0eb602bc04183990b7e14a403e80a305de16e42c786190c3604b41d287610eba04ac01b87171c121de400f80ed01d6013a01bc0710eb602bc6f785b90b7e14a40958717125a163c01b40af89e613bc09980550ec100de00f80db08261d6c18c8755025a01c40c186190c3609f409587611c12385407884ef03ce055407680eb0e6e1d5c2dc85ad1962013401b82f5055e131c3b3886b06420d9c3ac860b1c0902b603f869f0ec201c40f380430266035439b85b90b1e104c36980ad0e220c643aa8e01066614ac3ab82af01fe37aa056c6190c3604fc3a281c3034e17f2055c2310ea90156220826f0f26098402a87db010239f202ac44100a902a61db80b2814b010c05240a78efe188431186dd08d61d3a039c073086a058a050c00103710276304817080d301a41004099843a09ec6ed40959b9a1aa2047c1cb13d9008e01180a68113008c0d84031804600c2043c023050d021601182b4808f008c0234083804624aa040c02307a101fe011877080f3008c706407780461c7a039c023032901c6011864a80db008c32040498046190a022c0230cb900ce011864c805f008c329402b804618fa005c4ff0a85000601181b700560d2c022833f068a0004172800b0042011c017887d1a5606d40df8049067a134426c87390fda0da46b5843f17d2346419c402b8066008c023802f005601b403884df049501c601181b700020084023802f10fa0122036c023036e00840008047005e21f42f98048806700040058023036e0084023802f10fa11f40368001004606dc0058021008e00bc015887d1a5606fc02484df1bc600ca036c1bf009213443f687e91a32184c036400b8002008c0db8021036a070401181b7004201c403987391c1a047c18f82db001501ce0118041008e21f40db8021005e0122038c023036e008418f8047005e06d4038807300160b6c0fc83cd07621094213817b090d01ce3f6843d008101c603880731b420102039c023036e008418f8047005e06d400582db03f21eac1e68361065a0ec2038c023036e0084706406f85d60002036c33917d101964e4801d076601944a9806305ca27144df83d91a6e17642f085850a421ef44e0834101c22524113885080cb0bac0314005800a0c7a031c8bf13920cec1a289c513820bdc4e540558b52350a00ec06500c2325c011801d138e324402a814f11160acc64c84c3094e018c31f406594ba0bac0324055803a325c4e3802300aa297400d8065176e026c648806d05ca31ba036c02300aa29741ec88cd00ae148c64185e30686179464c4065882600740328c99068a22fa032c06d01c200744e38c7b00ca297404e8c970d623242036c01d068e22fa032c02318f600744e38065184601540708103176e0284317406580ca297463d8023003a06cc20989c7176e074c59480a116de076c07a86450b92319a032cc7b00ca06dc1a3821a80cb31ec0db89c7013a03840308023082611bc0a7863a80c7026c5db404581c60002010c011089638042d48413036a011c0b483fd004207540e982e70d8a0114257832d018100862258e011a5606d40b48daf082621f4031882f00d61ed4281869b01ce056c071844b1c0234ac023802b004206d41fe8413061a040417285071c422ac451a8bcb162e030c5f48543003e065c12a868702721c0420d86fb049e0d42031c44b1c0234ac0a6844b1c02011c0158101013d01763b4841280b71da40b44045889638046958011029900a60148166806f39446e982f2804701dc0114033829a0302011c005000202d200cc1a702c9004643b87cb0ada082c216400984fe1a34070400580320d1c00c82eb0636008c2258345000a00240e48607118a133c125863300e1002601182eb000a00641a2833b00220b9404a80090402088401b83b700b6011425084c303a200ca004c251000a008c18d82bb00320bac46288bd068a002402d846106760b94008805d012a018c1d989230fde007c37b89d519861b5465d406399e627b458087a519b9017600c833b05ca0bac011889106d607341c8405b80320cec17282eb004622441b581cd000a00442258095006e0ce4022cc55149a30cc01289b6806f08045d18a29173e2e9c00f805680670fdc1f885e10a4217ac5108a4906462912002c01900460d140024019806e00cc17582e50046112c35081b300e222440e6833f06d6006419c8a7e8033008c17282eb006606cc038833f006e23141d7889106d6073412086a10636112c00c8d03002a0af4195401980460b941758011006606cc038834b008a007c19f8037118a22440e686a1012a036447a8019031a14ba00ccdf9012a0a040e882470e9604d403288d9003214645c38b610042033202bc3d90f3a233201bc02305d6) (q (ReplayFast.packedGroup 6 0x2f9a004c05b0825001e00580010826172417280070eea0e4c70085a9001e06cc42084c51b9e03240e8808d06760d1c1a28149002a397c20480090d1a0ee4113806500260ecc0088bad14561ff41924013992631c452f84e1190900460088a11004e294c530895f14ad004604d8025004631b2005c0010c160e4c70081b30bfa210426283fd038e0ec4122820502d9001e0008401005a011a000c01f0056000451d8bd117da2fcc19d8be5068e138455b40018056004400f8001001e001c1e0800b0366283a005c00f001606cc018400b801e0f041d98413079e06cc4bc8b1506320c1c005801b0dee0c9458c8043025a07fa003c0330002007c008802b000e0074157803d003606ec00783b30b52104c0eb8319060e34d406f85d9025a17446b8824704fe140c14d81710a860cc4009403d87b6003c1d98413061a1f144ca82ab1a6e06642ec85db083606cc2e885850a16150c4bc8d6510a616ac1e984eb03c2122c2958445051500760dd800f076638042d4803d0552007201ec1bb001e0ecc70085a9177a0aac00ec199083606cc1fe84ae800f00cc00783b30056007c0008007052a0074164801b177a0d1c19d803d01c900764ca83470676259401e8998800f00cc00783b30056004400f800108260c341578045132a260c0d9897903a234dc032899d0bb212b422f813d0a8e206c03e8325003a001a022c033001e0ecc015801f003601145ab8bcb03a21c1419240458066003c1d9802b003e0cec1a38345008a2f245578be102720c92022c03d16a22f345558bd303a20c3c0548bac807b0f6469b83250bb21ff42c281d10f7a2d62019c02b003e0004007894f145e0b2451a8a2d00ba283c19d8345032e28cc2728a3c80630f041264011800206e400f841300221da414a4011800206e420987690056000400f85a9001e1f640088345067604ac6a188b306d21c0423188da80570b942094027943229e45458a890c1a29ba00fc0011c0216a4209801f03720c641728307002201ac013809f025635ac3488077121603ec0f9881108121bba013c63305ca0c3419d834706c20244125826b00be20f40ce8d6b03a21e6418186db0e01007e209830d003e0abc0138319060e002c0358723005605f420882cd09d605641cc85b90b1e00c40198043008a14ac02440338d5e14ac349403180d60914209831903660b941198e01061a02140ac88c704c2021c0eb88171b4600c43df821f00e611a41a3814e804f0abc209830d0632002c0358723005605f420882cd09d6026c0ac83990b72163c019852b00d9002e005843d004d00ae2c185bf08260c34035872302fa1044275839902b1009e2d484ff0139007e0008413001e06cc172802b007a009c1a2833b068e012c230800b08360134139801f12ea13844f7404d8766013469b83ef13b6129c4ea404d8766177c2ed85cd0a160f4c0298825011d012e700806b049604741b04027801e067c46589d312fa27341d982ab07b234dc0cb80270bb2151c2a2893f08360844005806b048900f617282c9007a232c0128c9c807b0b24172834506760d1c01a8273003e32cc2708ae6806b026c0128c9f15c61ac4651402b8002003c3fa8a6b12460d1419d83b300560b245368a6314ca284c253841d05560f640cb87ae805725544b189591296255c1df860c803f32844ec401d87f214ac2ad81e4801f08c4209800f05d60642007c00f0142003c31980210826007c1728307052a0074007809f197a27a4656812b009a026c011848906c6249428c401f803a007c4f681770036026c1728345198210c4679401f801e018400e801f13720b9419d8347068a30d402a804a803f04ac2d482e506760d1c18383690046007c5e7803d1131007e030809b029600ac4eb401d801e316c00084130b522fdc4f98ceb05ca0bac19d834519e204ac54683691a86026c011400f8f0a0644007801d036e27ca00ec00f003e01340db81b3133e27b44bf803513ea129c42e823b0bb20d942e889e30df20d044c6897303a205fc00e403586960cfc4b9802b89c2278a00fc00108260b944eb400f8366104c172801f068a003c1a5833f00562ccc5e78035198100ae015809b17e22ad401ec4e117c500ae00d88cd0a3216144238920803f007c20982e5036600f4599804f168d007e209830705ca2fdc00f8cc519e233d404d81d1009a0074244813d0956147c01585b50b220dfc1a38341108d00f620982e5003600f46608bf102ba33ca01ec41305ca013c5e78035813600f422f803516f9013e209830705ca16a400d804f06d2015419286f7025a244202ac01b076e1e3c671809b00ad013e19d834100960edc676404b80360c9437b809b0ae500d60e8801c803f2a345fb8b95000206cc02589f31696122404d81db03ea146a001c9bb000626c40278063040200d44d7801f136613844db401f80c2007c4de80551371007e01a89af00c6080400f83b702fe01944db88fd02720e540694063868e027a027c2eb12a100d600182e51361000e00181d1009d000e4dd8985061a018c10084fb12a22644033803d03ee0bb44bd81d9137219cc16285e1135a148471380350006117409684210511018e4db8063135e01c42f0852100fe0ba44a8407f8272007c7094071937619cc4dc4063809e0c3416781d505d9013e4db89bb00ca12b402789af00fe) (ReplayFast.packedGroup 5 0x1600540008037000609e400380128007000c0008037002a0074002813309e600c400d81bb11de16e4006819d0012009439883a5046602940094009803a062c0078021052e16546e780090046007c141811101de09d2007c02b0039003647785b90ab200746a680230b2a008403d81e2800b000440780368007000401b80150006004c003880f000a04ca003c011001e09b413b80090f060092002c001006e000c00c802f000a00340164005802a000401b80030026005c00d801d003200bc012803901361ccc0a18007020604a40fd810f004608f400281fc8033005400080370006004c00d88ef0b7a15a42e284ef003a062c008800f025a1cc4119823d004600b414280ef0432025c01f803b00ea1ea414680bf000e04543e74017800200dc130880f0266006c00e8043002a23bc2df85290b7a14d413080030026000401b801d005a0034014873104663824084815701b624b4030814e801b00c411e82a1099e03ec00b810a8007000401b8015003a062c31687db074a08cc099801b004a13cc47785bd0b7e171429a8529000600346db810902ae04dc496400d803a025c11e8023028a04bc0064003874a009400080370fb604cc00e80150006026c39988e3000d000e00080370fb604cc316823d0059000600d80150522000c14c8001118d000e27b8291003a08cc01380190042000c015c07b11b900061308001005600c600281d6805f00bc00a400180020262017c001014d00b600080948057000404440298002099a013c0010fd5009600086dc8047000439f402180021c5200fc0010ec90076000802e80370004354401580021dda009c0010efd00460008620801f0004311400780021dca002c001000e00040ea800503a6130c21f8e4905d60044174800f068a022c2a78b371992332c07c8b80802306d4174843f001e0d141e583c6801f12343b6400b80020202002c001000a001e1758081051d0016000806f03a6075427d800b067e0d140078d390a9e0014003843d03de17bc34081ab106a0f1a003c0070f7e02ec02c81b3034e1ee46b5869d1835003e037800b068a0cfc0ea8003101e01042218d950846014417482eb0b820f1a005c00103aa0bac04080290efd0026000874e800f024c0d9873a800701e4000c41305d6001c010841305ca001c004800f000204ac001809f0fb20b241a283470025000600380011b66182c1c982b9001e00043ba860b000e002420982e5014206ac0d4849500160d141a3801100060b24009cc2d006a290a008c00700020e4c3058dba801722cc14a87d90e020d141a3833b08c607ac0348bd309c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20108 : (runProg 6 (evenMask 217) (s20108,get4 s20108 0) p20108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h44 h56 h76 h82 h86 h88 h90 h98 h100 h102 h110 h112 h116 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u34 := (R u98 Z1712 98)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u113 (R u98 (R u82 Z2577 82) 98) 113)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u84 := (R (R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90) u114 114)
  have u20 := (R u84 Z970 84)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u106 := (R (R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100) u114 114)
  have u42 := (R u106 Z2136 106)
  have good : Claims4 f s20108 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6068,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1273,Z6890,Z1273,Z1273⟩,⟨(R u127 Z2841 127),Z7587,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3881⟩,⟨⟨(R u79 Z328 79),(R Z6370 u88 88),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7028 u44 44) u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z3123 u116 116),(R Z7719 u110 110),(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R Z4910 u76 76)⟩,⟨⟨(R Z562 u76 76),(R Z6644 u116 116),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z2015,(R (R Z7167 u110 110) u116 116),Z2015,Z2015⟩,(R u127 Z3297 127),Z5185⟩,⟨⟨(R u15 Z762 15),(R Z6777 u118 118),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2401,(R Z7469 u44 44),Z2401,Z2401⟩,Z3620,(R (R Z5586 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,Z6099,Z88,Z88⟩,⟨Z1371,Z6934,Z1371,Z1371⟩,⟨(R u49 Z2932 49),(R Z7639 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R (R Z4409 u26 26) u56 56) u90 90)⟩,⟨⟨Z372,Z6445,Z372,Z372⟩,⟨(R Z1654 u88 88),(R Z7080 u118 118),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z3177,(R Z7774 u118 118),Z3177,Z3177⟩,(R (R (R Z4971 u26 26) u76 76) u90 90)⟩,⟨⟨(R u79 Z656 79),(R (R Z6678 u44 44) u116 116),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2083,(R Z7338 u44 44),Z2083,Z2083⟩,Z3378,(R Z5451 u56 56)⟩,⟨⟨(R Z939 u20 20),(R (R Z6804 u88 88) u118 118),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u49 Z2514 49),(R Z7505 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3703,(R Z5750 u56 56)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z6164 u118 118),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u84 Z1429 84),Z6971,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u106 Z3003 106),(R Z7671 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩,(R (R Z4799 u26 26) u90 90)⟩,⟨⟨(R u1 Z415 1),(R Z6514 u44 44),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1815 u97 97) u100 100),Z7110,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R (R Z3227 u110 110) u118 118),(R (R Z7812 u110 110) u116 116),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩,(R (R Z5055 u56 56) u76 76)⟩,⟨⟨Z695,(R (R Z6704 u116 116) u118 118),Z695,Z695⟩,⟨(R u106 (R u98 Z2171 98) 106),(R (R Z7389 u44 44) u116 116),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,Z3460,(R (R Z5519 u26 26) u90 90)⟩,⟨⟨(R Z1048 u22 22),Z6833,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u49 Z2598 49),(R (R Z7534 u44 44) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3762,Z5966⟩⟩,⟨⟨⟨Z247,(R Z6288 u118 118),Z247,Z247⟩,⟨Z1500,Z6991,Z1500,Z1500⟩,⟨Z3071,Z7697,Z3071,Z3071⟩,(R Z4855 u112 112)⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z6607,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u102 Z1907 102),Z7127,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z3258 127),(R (R Z7840 u116 116) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R (R Z5114 u26 26) u90 90)⟩,⟨⟨(R u79 Z745 79),(R Z6729 u118 118),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z7418 u44 44),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,Z3547,(R (R Z5541 u26 26) u90 90)⟩,⟨⟨Z1142,(R Z6869 u44 44),Z1142,Z1142⟩,⟨(R u113 Z2739 113),(R (R Z7553 u88 88) u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3816,(R Z6022 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z6076,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z6899 u118 118),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u127 Z2850 127),Z7622,(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R (R (R Z4067 u26 26) u76 76) u90 90)⟩,⟨⟨(R u79 Z340 79),(R (R Z6386 u88 88) u110 110),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z7032 u110 110) u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z3128 63),(R (R Z7723 u44 44) u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4917 u76 76) u112 112)⟩,⟨⟨(R Z589 u44 44),Z6651,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z2028,(R Z7171 u116 116),Z2028,Z2028⟩,Z3319,(R Z5191 u56 56)⟩,⟨⟨(R u15 Z766 15),(R Z6788 u44 44),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7477 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3666,(R (R Z5647 u56 56) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6116 u88 88),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1388,(R Z6947 u88 88),Z1388,Z1388⟩,⟨(R u113 Z2947 113),(R Z7655 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4701⟩,⟨⟨Z386,Z6460,Z386,Z386⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7086 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z3195,(R Z7782 u44 44),Z3195,Z3195⟩,(R (R (R (R Z4976 u26 26) u56 56) u76 76) u90 90)⟩,⟨⟨(R u79 Z660 79),(R (R Z6683 u44 44) u118 118),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z2108 u42 42),(R Z7350 u116 116),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3395,(R Z5496 u56 56)⟩,⟨⟨(R u84 Z949 84),Z6817,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u49 Z2524 49),(R (R Z7509 u88 88) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3719,(R Z5835 u56 56)⟩⟩,⟨⟨⟨Z194,(R Z6238 u88 88),Z194,Z194⟩,⟨Z1452,Z6976,Z1452,Z1452⟩,⟨(R u63 Z3025 63),(R Z7675 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4814 u26 26) u90 90)⟩,⟨⟨(R u65 Z437 65),Z6532,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u36 Z1828 36),(R Z7114 u110 110),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u63 Z3241 63),(R (R Z7824 u44 44) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z5096⟩,⟨⟨(R Z719 u110 110),Z6713,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u106 Z2178 106),(R (R Z7393 u110 110) u118 118),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3500,(R (R Z5526 u26 26) u90 90)⟩,⟨⟨(R u86 Z1057 86),(R Z6837 u118 118),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u113 Z2634 113),(R Z7540 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3769,Z5982⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z6308,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1516,(R Z7005 u110 110),Z1516,Z1516⟩,⟨(R Z3096 u44 44),(R Z7703 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4890 u112 112)⟩,⟨⟨Z512,(R Z6615 u110 110),Z512,Z512⟩,⟨(R u102 (R u98 Z1957 98) 102),Z7144,(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨(R u127 Z3263 127),(R (R Z7845 u44 44) u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R Z5124 u56 56)⟩,⟨⟨(R u79 Z749 79),(R Z6734 u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2342 u110 110),Z7428,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3575,(R (R Z5565 u26 26) u90 90)⟩,⟨⟨Z1168,(R (R Z6875 u44 44) u116 116),Z1168,Z1168⟩,⟨(R Z2750 u118 118),(R (R (R Z7557 u44 44) u88 88) u110 110),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3842,Z6032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6084 u44 44),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1341,Z6921,Z1341,Z1341⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z7628 u110 110) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,(R (R Z4313 u26 26) u90 90)⟩,⟨⟨(R u79 Z346 79),(R (R Z6396 u88 88) u118 118),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1606,(R Z7036 u118 118),Z1606,Z1606⟩,⟨(R u127 Z3153 127),(R (R Z7727 u110 110) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R (R Z4952 u26 26) u76 76) u90 90)⟩,⟨⟨(R u15 Z621 15),(R Z6660 u110 110),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z2037 36),(R Z7309 u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,Z3324,(R (R Z5420 u26 26) u90 90)⟩,⟨⟨(R u79 Z787 79),(R Z6794 u88 88),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2475 u44 44),(R Z7482 u44 44),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3683,(R Z5728 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6143,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1393,(R Z6952 u88 88),Z1393,Z1393⟩,⟨Z2961,(R Z7662 u44 44),Z2961,Z2961⟩,(R (R Z4754 u26 26) u90 90)⟩,⟨⟨(R Z400 u88 88),(R Z6478 u110 110),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u36 Z1770 36),(R (R Z7090 u44 44) u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z3199,(R (R Z7789 u44 44) u118 118),Z3199,Z3199⟩,(R (R Z5008 u76 76) u112 112)⟩,⟨⟨Z679,(R Z6688 u44 44),Z679,Z679⟩,⟨(R u106 Z2115 106),(R Z7373 u110 110),(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3418,(R Z5506 u56 56)⟩,⟨⟨(R Z969 u81 81),Z6822,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R Z7516 u88 88),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114)⟩,Z3743,Z5868⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6250,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1480,Z6981,Z1480,Z1480⟩,⟨(R u127 Z3049 127),(R (R Z7680 u44 44) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R (R Z4822 u26 26) u90 90) u112 112)⟩,⟨⟨(R u65 Z447 65),(R Z6584 u44 44),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1892 u38 38),Z7119,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z3250 127),(R (R Z7828 u110 110) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R (R Z5103 u26 26) u90 90)⟩,⟨⟨(R Z723 u110 110),Z6719,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z2212 u44 44),(R Z7403 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3519,(R (R Z5530 u26 26) u90 90)⟩,⟨⟨(R u86 (R u82 Z1107 82) 86),(R Z6854 u118 118),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u36 Z2661 36),(R (R Z7544 u88 88) u118 118),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3794,Z6002⟩⟩,⟨⟨⟨(R u102 (R u86 Z283 86) 102),(R Z6332 u44 44),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1530,(R Z7014 u118 118),Z1530,Z1530⟩,⟨Z3109,(R Z7710 u118 118),Z3109,Z3109⟩,(R (R Z4898 u56 56) u112 112)⟩,⟨⟨(R u15 Z519 15),(R Z6623 u118 118),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1978,(R Z7154 u110 110),Z1978,Z1978⟩,⟨(R u63 Z3268 63),(R (R (R Z7849 u110 110) u116 116) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩,Z5147⟩,⟨⟨(R u79 Z753 79),(R Z6744 u110 110),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2347,(R Z7442 u118 118),Z2347,Z2347⟩,Z3595,(R (R (R Z5577 u26 26) u90 90) u112 112)⟩,⟨⟨(R Z1180 u88 88),(R Z6880 u110 110),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z7561 u88 88) u110 110) u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3860,Z6044⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z6092 u116 116),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1364,(R Z6928 u110 110),Z1364,Z1364⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z7635,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,(R (R Z4377 u26 26) u90 90)⟩,⟨⟨Z363,(R Z6430 u44 44),Z363,Z363⟩,⟨Z1631,Z7067,Z1631,Z1631⟩,⟨(R u127 Z3164 127),(R Z7731 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4965 u76 76)⟩,⟨⟨(R u79 Z645 79),Z6671,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z2059 102),(R (R Z7316 u88 88) u110 110),(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3372,(R (R Z5430 u26 26) u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6800 u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2479 u44 44),(R Z7500 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3692,Z5746⟩⟩,⟨⟨⟨Z141,(R Z6152 u44 44),Z141,Z141⟩,⟨Z1404,(R (R Z6956 u88 88) u116 116),Z1404,Z1404⟩,⟨(R (R Z2989 u26 26) u42 42),Z7666,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,(R Z4764 u112 112)⟩,⟨⟨(R Z404 u88 88),(R Z6487 u118 118),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1811,(R Z7094 u88 88),Z1811,Z1811⟩,⟨Z3216,(R Z7801 u118 118),Z3216,Z3216⟩,(R Z5050 u76 76)⟩,⟨⟨Z689,(R (R Z6696 u110 110) u118 118),Z689,Z689⟩,⟨(R Z2135 u97 97),(R Z7379 u110 110),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3437,(R (R Z5513 u26 26) u90 90)⟩,⟨⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R Z6826 u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨Z2594,(R (R Z7520 u88 88) u118 118),Z2594,Z2594⟩,Z3758,(R Z5872 u56 56)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6268,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1495,(R Z6987 u44 44),Z1495,Z1495⟩,⟨(R u127 Z3057 127),(R Z7684 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4835 u56 56)⟩,⟨⟨Z455,(R Z6594 u118 118),Z455,Z455⟩,⟨(R u102 Z1899 102),(R Z7123 u44 44),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z3254 127),(R (R Z7834 u44 44) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R (R Z5110 u26 26) u90 90)⟩,⟨⟨(R u15 Z741 15),Z6725,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2238,(R (R Z7407 u88 88) u110 110),Z2238,Z2238⟩,Z3536,(R (R Z5537 u26 26) u90 90)⟩,⟨⟨Z1129,(R Z6861 u118 118),Z1129,Z1129⟩,⟨(R u49 Z2706 49),(R (R Z7548 u88 88) u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3810,(R Z6015 u110 110)⟩⟩,⟨⟨⟨(R u102 (R u86 Z293 86) 102),(R Z6354 u88 88),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u86 Z1541 86),(R Z7023 u110 110),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z3118 u116 116),(R Z7714 u110 110),(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R Z4902 u56 56)⟩,⟨⟨(R u79 Z551 79),(R Z6636 u44 44),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2004,(R (R Z7163 u44 44) u110 110),Z2004,Z2004⟩,(R u127 Z3291 127),Z5171⟩,⟨⟨Z758,(R Z6765 u88 88),Z758,Z758⟩,⟨Z2364,(R Z7463 u44 44),Z2364,Z2364⟩,Z3615,(R (R (R Z5582 u26 26) u90 90) u112 112)⟩,⟨⟨(R (R (R Z1208 u20 20) u22 22) u56 56),Z6885,(R (R (R Z1208 u20 20) u22 22) u56 56),(R (R (R Z1208 u20 20) u22 22) u56 56)⟩,⟨(R u63 Z2826 63),(R (R Z7565 u88 88) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3868,Z6054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6070,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1274,Z6894,Z1274,Z1274⟩,⟨(R u127 Z2846 127),Z7611,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3883⟩,⟨⟨(R u79 Z331 79),(R Z6376 u88 88),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7029 u44 44) u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z3124,(R Z7720 u116 116),Z3124,Z3124⟩,(R Z4913 u76 76)⟩,⟨⟨Z579,(R Z6646 u118 118),Z579,Z579⟩,⟨Z2024,(R (R Z7168 u110 110) u118 118),Z2024,Z2024⟩,(R u127 Z3299 127),(R (R Z5187 u56 56) u112 112)⟩,⟨⟨(R u15 Z763 15),(R Z6779 u88 88),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7470 u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3656,(R Z5605 u56 56)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6100,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1381,(R Z6942 u110 110),Z1381,Z1381⟩,⟨(R u113 Z2940 113),(R Z7640 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R (R Z4411 u26 26) u56 56) u90 90)⟩,⟨⟨Z375,Z6447,Z375,Z375⟩,⟨Z1655,Z7081,Z1655,Z1655⟩,⟨Z3183,Z7775,Z3183,Z3183⟩,(R (R (R Z4973 u26 26) u76 76) u90 90)⟩,⟨⟨(R u79 Z657 79),(R (R Z6679 u44 44) u116 116),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z2104 u42 42),(R Z7339 u110 110),(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3380,Z5456⟩,⟨⟨(R Z940 u20 20),(R Z6805 u88 88),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u49 Z2515 49),(R Z7506 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3704,(R Z5751 u56 56)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z6167,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u84 Z1438 84),Z6973,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z3013 u90 90) u114 114),Z7672,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩,Z4802⟩,⟨⟨(R u1 Z423 1),(R Z6516 u44 44),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1817 u97 97),Z7111,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z7814 u110 110),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩,(R Z5056 u76 76)⟩,⟨⟨Z697,(R Z6708 u116 116),Z697,Z697⟩,⟨(R u106 Z2172 106),(R (R Z7390 u44 44) u118 118),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3465,(R (R Z5520 u26 26) u90 90)⟩,⟨⟨(R u86 Z1051 86),(R Z6834 u44 44),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u49 Z2610 49),(R (R Z7535 u88 88) u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3763,Z5968⟩⟩,⟨⟨⟨(R Z269 u38 38),Z6292,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1503,Z7001,Z1503,Z1503⟩,⟨Z3086,(R Z7700 u44 44),Z3086,Z3086⟩,Z4858⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z6610 u44 44),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R Z1923 u97 97),Z7137,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z3259 127),(R Z7841 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩,Z5116⟩,⟨⟨(R u79 Z746 79),Z6730,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2295,Z7422,Z2295,Z2295⟩,Z3550,(R (R (R Z5562 u26 26) u90 90) u112 112)⟩,⟨⟨Z1150,(R Z6871 u116 116),Z1150,Z1150⟩,⟨(R u113 Z2743 113),(R (R Z7554 u88 88) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3817,(R Z6023 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6079,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6900,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u127 Z2852 127),(R (R Z7623 u44 44) u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R (R Z4133 u26 26) u90 90)⟩,⟨⟨(R u79 Z341 79),(R (R Z6388 u88 88) u110 110),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7033 u110 110),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z3137 63),(R (R Z7724 u44 44) u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R (R Z4918 u56 56) u76 76)⟩,⟨⟨(R Z590 u44 44),Z6652,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z2029,(R Z7172 u118 118),Z2029,Z2029⟩,Z3320,Z5192⟩,⟨⟨(R u15 Z767 15),(R Z6789 u110 110),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7479 u44 44) u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3668,(R Z5649 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6128,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1389,(R Z6948 u88 88),Z1389,Z1389⟩,⟨(R u113 Z2953 113),(R Z7656 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R (R Z4737 u26 26) u76 76) u90 90)⟩,⟨⟨Z392,Z6468,Z392,Z392⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7087 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z3196,(R Z7785 u118 118),Z3196,Z3196⟩,(R (R (R Z4977 u26 26) u76 76) u90 90)⟩,⟨⟨Z669,(R (R Z6684 u44 44) u118 118),Z669,Z669⟩,⟨(R u106 Z2110 106),(R Z7351 u118 118),(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3397,(R Z5500 u56 56)⟩,⟨⟨(R u84 Z950 84),Z6818,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u113 Z2530 113),(R (R Z7510 u88 88) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3721,(R Z5864 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6244,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1470,(R Z6977 u44 44),Z1470,Z1470⟩,⟨(R u63 Z3036 63),(R Z7676 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R (R Z4815 u26 26) u90 90)⟩,⟨⟨(R u65 Z440 65),Z6570,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u36 Z1837 36),(R Z7115 u116 116),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u63 Z3247 63),(R (R Z7825 u44 44) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z5099 u56 56)⟩,⟨⟨(R Z720 u110 110),Z6715,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u106 (R u98 Z2182 98) 106),(R (R Z7395 u116 116) u118 118),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,Z3501,(R (R Z5527 u26 26) u90 90)⟩,⟨⟨(R u86 Z1058 86),Z6838,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u113 Z2636 113),(R (R Z7541 u44 44) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3771,Z5994⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),Z6314,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z7007 u118 118),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z3100,(R Z7707 u44 44),Z3100,Z3100⟩,(R Z4891 u56 56)⟩,⟨⟨(R u15 Z513 15),(R Z6616 u110 110),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u102 (R u98 Z1963 98) 102),(R Z7147 u44 44),(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,⟨Z3264,(R (R (R Z7846 u44 44) u116 116) u118 118),Z3264,Z3264⟩,Z5140⟩,⟨⟨(R u79 Z750 79),Z6736,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2343 u110 110),(R Z7429 u44 44),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3578,(R (R (R Z5573 u26 26) u90 90) u112 112)⟩,⟨⟨(R Z1176 u88 88),(R (R Z6876 u44 44) u118 118),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2775 u22 22) u56 56),(R (R (R Z7558 u44 44) u88 88) u116 116),(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,Z3847,Z6038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6087 u110 110),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1343,Z6923,Z1343,Z1343⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z7629 u110 110),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,(R (R Z4315 u26 26) u90 90)⟩,⟨⟨Z349,(R Z6398 u88 88),Z349,Z349⟩,⟨Z1617,(R Z7054 u88 88),Z1617,Z1617⟩,⟨(R u127 Z3154 127),(R (R Z7728 u110 110) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4955 u76 76)⟩,⟨⟨(R u15 Z622 15),(R Z6663 u116 116),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2039,(R Z7311 u88 88),Z2039,Z2039⟩,Z3325,(R (R (R Z5427 u26 26) u90 90) u112 112)⟩,⟨⟨(R u79 Z792 79),(R Z6795 u88 88),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2476 u44 44),(R (R Z7484 u110 110) u118 118),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3684,(R Z5739 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6148,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1394,(R Z6953 u88 88),Z1394,Z1394⟩,⟨Z2965,(R Z7663 u110 110),Z2965,Z2965⟩,Z4757⟩,⟨⟨Z401,(R Z6479 u110 110),Z401,Z401⟩,⟨Z1808,(R (R Z7091 u88 88) u110 110),Z1808,Z1808⟩,⟨Z3200,(R (R Z7792 u110 110) u118 118),Z3200,Z3200⟩,(R (R Z5009 u56 56) u76 76)⟩,⟨⟨Z680,(R (R Z6691 u110 110) u116 116),Z680,Z680⟩,⟨(R u106 Z2116 106),(R Z7374 u116 116),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3432,(R Z5507 u56 56)⟩,⟨⟨(R u84 (R u82 Z998 82) 84),Z6823,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R u49 Z2542 49),(R (R Z7517 u44 44) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3745,(R (R Z5869 u56 56) u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6252,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1490,Z6984,Z1490,Z1490⟩,⟨(R u127 Z3050 127),(R Z7681 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R (R Z4823 u26 26) u56 56) u90 90)⟩,⟨⟨(R u65 Z449 65),(R Z6588 u110 110),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1893 u38 38),Z7120,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3251 127),(R Z7829 u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R Z5104 u26 26) u90 90)⟩,⟨⟨(R u15 Z727 15),Z6720,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2214 u44 44),(R Z7404 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3521,(R (R Z5531 u26 26) u90 90)⟩,⟨⟨(R u86 (R u82 Z1108 82) 86),(R Z6858 u44 44),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R (R Z2669 u20 20) u56 56),(R Z7545 u88 88),(R (R Z2669 u20 20) u56 56),(R (R Z2669 u20 20) u56 56)⟩,Z3795,Z6004⟩⟩,⟨⟨⟨(R u86 Z287 86),(R Z6336 u110 110),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u86 Z1534 86),(R Z7017 u44 44),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z3110,Z7711,Z3110,Z3110⟩,(R Z4899 u112 112)⟩,⟨⟨(R u15 Z525 15),Z6627,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1999,(R Z7156 u118 118),Z1999,Z1999⟩,⟨(R u63 Z3270 63),(R (R Z7850 u110 110) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩,Z5166⟩,⟨⟨(R u79 Z754 79),(R Z6745 u116 116),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2351,Z7453,Z2351,Z2351⟩,Z3596,(R (R (R Z5578 u26 26) u56 56) u90 90)⟩,⟨⟨Z1190,(R (R Z6881 u116 116) u118 118),Z1190,Z1190⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z7562 u88 88) u110 110) u118 118),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3861,(R Z6046 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6094 u118 118),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1366,(R Z6930 u118 118),Z1366,Z1366⟩,⟨Z2912,Z7636,Z2912,Z2912⟩,(R (R Z4379 u26 26) u90 90)⟩,⟨⟨Z365,(R Z6432 u44 44),Z365,Z365⟩,⟨Z1644,Z7070,Z1644,Z1644⟩,⟨(R u127 Z3165 127),(R Z7732 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R (R Z4966 u26 26) u76 76) u90 90)⟩,⟨⟨(R u79 Z646 79),(R (R Z6674 u44 44) u110 110),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z2060 102),(R (R Z7318 u88 88) u118 118),(R u102 Z2060 102),(R u102 Z2060 102)⟩,Z3373,(R Z5440 u56 56)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6801 u44 44) u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 Z2509 49),(R Z7501 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3694,(R (R Z5747 u56 56) u112 112)⟩⟩,⟨⟨⟨Z146,(R Z6156 u110 110),Z146,Z146⟩,⟨Z1413,(R (R Z6957 u88 88) u118 118),Z1413,Z1413⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7668 u44 44),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,(R Z4765 u56 56)⟩,⟨⟨(R Z405 u88 88),(R Z6488 u118 118),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R Z1812 u97 97) u100 100),Z7106,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z7804 u110 110),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩,(R (R (R Z5051 u56 56) u76 76) u112 112)⟩,⟨⟨Z690,(R Z6699 u110 110),Z690,Z690⟩,⟨(R u106 (R u98 Z2164 98) 106),(R Z7381 u118 118),(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,Z3449,(R (R Z5515 u26 26) u90 90)⟩,⟨⟨Z1023,(R Z6827 u118 118),Z1023,Z1023⟩,⟨(R u49 Z2595 49),(R Z7521 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3759,(R Z5934 u44 44)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6272,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1496,(R Z6988 u110 110),Z1496,Z1496⟩,⟨(R u127 Z3061 127),(R (R Z7685 u116 116) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4843⟩,⟨⟨Z459,Z6600,Z459,Z459⟩,⟨(R u102 Z1900 102),(R Z7124 u110 110),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z3255 127),(R (R Z7835 u44 44) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R (R (R Z5111 u26 26) u90 90) u112 112)⟩,⟨⟨(R u79 Z742 79),(R Z6726 u44 44),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2240,(R (R Z7408 u88 88) u116 116),Z2240,Z2240⟩,Z3542,(R (R (R Z5538 u26 26) u90 90) u112 112)⟩,⟨⟨Z1130,Z6862,Z1130,Z1130⟩,⟨(R u49 Z2707 49),(R (R Z7549 u88 88) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3811,(R Z6016 u110 110)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z6358 u88 88),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1542,(R Z7024 u116 116),Z1542,Z1542⟩,⟨(R Z3119 u116 116),(R Z7715 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4903⟩,⟨⟨(R u79 Z555 79),(R Z6639 u110 110),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z2006,(R (R Z7164 u44 44) u116 116),Z2006,Z2006⟩,(R u127 Z3292 127),Z5178⟩,⟨⟨(R u15 Z759 15),Z6767,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z7464 u110 110),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3616,(R (R (R Z5583 u26 26) u90 90) u112 112)⟩,⟨⟨Z1235,Z6886,Z1235,Z1235⟩,⟨(R u127 Z2834 127),(R (R Z7566 u88 88) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3874,Z6056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6071,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1277,(R Z6896 u44 44),Z1277,Z1277⟩,⟨(R u127 Z2847 127),Z7617,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3885⟩,⟨⟨(R u79 Z334 79),(R (R Z6382 u44 44) u88 88),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7030 u44 44),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z3126 63),(R Z7721 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4915 u76 76)⟩,⟨⟨(R Z587 u44 44),(R Z6647 u118 118),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z2025,(R Z7169 u110 110),Z2025,Z2025⟩,(R Z3316 u112 112),(R Z5188 u112 112)⟩,⟨⟨(R u15 Z764 15),Z6781,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7472 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3661,(R Z5640 u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6108,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1382,(R Z6943 u116 116),Z1382,Z1382⟩,⟨(R u113 Z2943 113),(R Z7641 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4413 u26 26) u90 90)⟩,⟨⟨Z378,Z6450,Z378,Z378⟩,⟨(R Z1656 u88 88),(R Z7083 u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z3189,(R Z7777 u44 44),Z3189,Z3189⟩,(R (R (R Z4974 u26 26) u76 76) u90 90)⟩,⟨⟨(R u79 Z658 79),(R (R Z6680 u44 44) u116 116),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z2105 u42 42),(R Z7348 u44 44),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3392,(R Z5460 u112 112)⟩,⟨⟨(R Z941 u20 20),Z6806,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u49 Z2516 49),(R (R Z7507 u44 44) u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3706,Z5752⟩⟩,⟨⟨⟨(R u84 Z173 84),Z6168,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6974,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 Z3019 63),(R Z7673 u44 44),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4810 u56 56)⟩,⟨⟨(R u1 Z426 1),(R Z6520 u110 110),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u36 Z1824 36),Z7112,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R Z3229 u110 110) u118 118),(R (R Z7815 u116 116) u118 118),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩,(R (R Z5088 u26 26) u90 90)⟩,⟨⟨Z703,(R Z6711 u118 118),Z703,Z703⟩,⟨(R u106 (R u98 Z2176 98) 106),(R Z7391 u44 44),(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,Z3467,(R (R Z5521 u26 26) u90 90)⟩,⟨⟨(R u86 Z1052 86),(R Z6835 u110 110),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u113 Z2632 113),(R Z7538 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3764,(R Z5973 u88 88)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z6294 u88 88),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1504,Z7003,Z1504,Z1504⟩,⟨Z3089,(R Z7701 u110 110),Z3089,Z3089⟩,(R Z4880 u56 56)⟩,⟨⟨(R u106 Z492 106),(R Z6611 u44 44),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u102 (R u98 Z1951 98) 102),(R Z7141 u110 110),(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,⟨(R u127 Z3260 127),(R (R (R Z7843 u44 44) u110 110) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩,Z5122⟩,⟨⟨(R u79 Z747 79),Z6732,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2300,Z7423,Z2300,Z2300⟩,Z3551,(R (R (R Z5563 u26 26) u56 56) u90 90)⟩,⟨⟨Z1153,(R Z6872 u118 118),Z1153,Z1153⟩,⟨(R u113 Z2744 113),(R (R Z7555 u88 88) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3823,Z6026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z6082 u44 44),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6917,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2855,(R (R Z7625 u44 44) u118 118),Z2855,Z2855⟩,(R (R Z4135 u26 26) u90 90)⟩,⟨⟨(R u79 Z343 79),(R (R Z6390 u88 88) u116 116),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7034 u116 116) u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z3151 127),(R (R Z7725 u44 44) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4919 u76 76)⟩,⟨⟨(R Z591 u44 44),(R Z6656 u44 44),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z2030,(R Z7293 u88 88),Z2030,Z2030⟩,Z3321,(R (R Z5418 u26 26) u90 90)⟩,⟨⟨(R u15 Z768 15),(R Z6790 u116 116),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7480 u44 44) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3670,(R Z5650 u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6136,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1390,(R Z6950 u88 88),Z1390,Z1390⟩,⟨(R u113 Z2956 113),(R Z7658 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4747 u76 76) u112 112)⟩,⟨⟨Z394,(R Z6474 u44 44),Z394,Z394⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7088 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z3197,(R (R Z7787 u44 44) u110 110),Z3197,Z3197⟩,(R (R (R Z4978 u26 26) u76 76) u90 90)⟩,⟨⟨Z671,(R Z6686 u44 44),Z671,Z671⟩,⟨(R u106 Z2112 106),(R Z7365 u44 44),(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3412,(R (R Z5503 u56 56) u112 112)⟩,⟨⟨(R u84 Z951 84),Z6820,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u113 Z2531 113),(R Z7514 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3733,(R Z5866 u56 56)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6246,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1471,(R Z6978 u110 110),Z1471,Z1471⟩,⟨(R u63 Z3037 63),(R (R Z7678 u44 44) u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4818 u26 26) u90 90)⟩,⟨⟨(R u65 Z441 65),Z6574,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u36 (R Z1840 u34 34) 36) u44 44),(R Z7116 u118 118),(R (R u36 (R Z1840 u34 34) 36) u44 44),(R (R u36 (R Z1840 u34 34) 36) u44 44)⟩,⟨(R u127 Z3248 127),(R Z7826 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z5100⟩,⟨⟨(R Z721 u110 110),Z6716,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z7397 u118 118),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,Z3505,(R (R (R Z5528 u26 26) u90 90) u112 112)⟩,⟨⟨Z1069,(R Z6851 u44 44),Z1069,Z1069⟩,⟨(R Z2645 u116 116),(R (R Z7542 u88 88) u110 110),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3773,Z5996⟩⟩,⟨⟨⟨Z275,Z6318,Z275,Z275⟩,⟨(R u86 Z1528 86),Z7008,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z3101,(R Z7708 u110 110),Z3101,Z3101⟩,(R Z4894 u112 112)⟩,⟨⟨(R u15 Z517 15),(R Z6618 u116 116),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z7151,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u63 Z3265 63),(R (R Z7847 u44 44) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z5142⟩,⟨⟨(R u79 Z751 79),Z6737,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2344 u110 110),(R Z7430 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3579,(R (R (R Z5574 u26 26) u56 56) u90 90)⟩,⟨⟨(R Z1177 u88 88),(R (R Z6878 u110 110) u116 116),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z7559 u44 44) u88 88) u118 118),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3848,Z6040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6088 u110 110),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1349,Z6924,Z1349,Z1349⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7631 u116 116),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,(R (R Z4369 u26 26) u90 90)⟩,⟨⟨Z353,(R Z6399 u88 88),Z353,Z353⟩,⟨Z1629,Z7057,Z1629,Z1629⟩,⟨(R u127 Z3162 127),(R Z7729 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4958 u76 76)⟩,⟨⟨(R u15 Z633 15),(R Z6664 u116 116),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u36 Z2048 36),(R Z7312 u88 88),(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3326,(R (R (R Z5428 u26 26) u56 56) u90 90)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z6798 u88 88),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z2477 u44 44),(R (R Z7486 u116 116) u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3686,(R Z5740 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6150 u44 44),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1400,(R (R Z6954 u44 44) u88 88),Z1400,Z1400⟩,⟨Z2976,(R Z7664 u116 116),Z2976,Z2976⟩,Z4760⟩,⟨⟨(R Z402 u88 88),(R Z6480 u110 110),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1809,(R (R Z7092 u88 88) u116 116),Z1809,Z1809⟩,⟨Z3201,(R (R Z7794 u116 116) u118 118),Z3201,Z3201⟩,(R Z5011 u76 76)⟩,⟨⟨Z685,(R (R Z6692 u110 110) u116 116),Z685,Z685⟩,⟨(R u106 Z2119 106),(R Z7375 u118 118),(R u106 Z2119 106),(R u106 Z2119 106)⟩,Z3434,(R (R Z5509 u26 26) u90 90)⟩,⟨⟨(R u84 (R u82 Z999 82) 84),(R Z6824 u44 44),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R u49 Z2543 49),(R (R Z7518 u88 88) u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3746,(R (R Z5870 u56 56) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6260,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1491,Z6985,Z1491,Z1491⟩,⟨(R u127 Z3051 127),(R (R Z7682 u110 110) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4824 u26 26) u90 90)⟩,⟨⟨(R u65 Z450 65),(R Z6590 u116 116),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1894 u38 38),Z7121,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3252 127),(R (R Z7830 u116 116) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R (R Z5107 u26 26) u90 90)⟩,⟨⟨(R u15 Z731 15),Z6722,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2224,(R Z7405 u88 88),Z2224,Z2224⟩,Z3524,(R (R Z5534 u26 26) u90 90)⟩,⟨⟨(R u86 (R u82 Z1119 82) 86),(R Z6859 u110 110),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2700,(R Z7546 u88 88),Z2700,Z2700⟩,Z3797,(R Z6010 u44 44)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z6340 u116 116),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u86 Z1535 86),(R Z7018 u110 110),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z3113,Z7712,Z3113,Z3113⟩,(R Z4900 u112 112)⟩,⟨⟨(R u15 Z531 15),Z6631,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2001,Z7157,Z2001,Z2001⟩,⟨(R u63 Z3271 63),(R (R Z7852 u116 116) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩,Z5167⟩,⟨⟨(R u79 Z755 79),(R Z6746 u118 118),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2352,(R Z7456 u44 44),Z2352,Z2352⟩,Z3598,(R (R Z5579 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1204 u20 20) u22 22) u56 56),(R Z6882 u116 116),(R (R (R Z1204 u20 20) u22 22) u56 56),(R (R (R Z1204 u20 20) u22 22) u56 56)⟩,⟨Z2806,(R (R Z7563 u88 88) u110 110),Z2806,Z2806⟩,Z3863,(R Z6048 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6095 u118 118),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1369,Z6931,Z1369,Z1369⟩,⟨(R u49 Z2920 49),Z7637,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4389 u26 26) u90 90)⟩,⟨⟨Z366,(R Z6436 u110 110),Z366,Z366⟩,⟨Z1645,Z7074,Z1645,Z1645⟩,⟨(R u127 Z3166 127),(R Z7771 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R (R Z4967 u26 26) u76 76) u90 90)⟩,⟨⟨(R u79 Z647 79),(R (R Z6675 u44 44) u110 110),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z2072 102),Z7331,(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3375,Z5449⟩,⟨⟨Z917,(R (R Z6802 u88 88) u110 110),Z917,Z917⟩,⟨(R u49 Z2510 49),(R Z7503 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3697,(R Z5748 u112 112)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z6160 u116 116),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u84 Z1425 84),(R Z6958 u88 88),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u106 Z2994 106),(R Z7669 u110 110),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z4766⟩,⟨⟨Z406,Z6492,Z406,Z406⟩,⟨(R (R Z1813 u97 97) u100 100),Z7107,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R Z3225 u118 118),(R (R Z7809 u44 44) u116 116),(R Z3225 u118 118),(R Z3225 u118 118)⟩,(R (R Z5052 u76 76) u112 112)⟩,⟨⟨Z691,(R Z6700 u110 110),Z691,Z691⟩,⟨(R u106 Z2165 106),(R Z7386 u118 118),(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z3452,(R (R (R Z5517 u26 26) u90 90) u112 112)⟩,⟨⟨(R Z1044 u22 22),Z6828,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u49 Z2596 49),(R Z7531 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3760,Z5954⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6276 u44 44),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1497,(R Z6989 u116 116),Z1497,Z1497⟩,⟨(R u127 Z3062 127),(R Z7686 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4851⟩,⟨⟨Z470,Z6602,Z470,Z470⟩,⟨(R u102 Z1901 102),(R Z7125 u116 116),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z3256 127),(R (R Z7837 u110 110) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R (R (R Z5112 u26 26) u56 56) u90 90)⟩,⟨⟨(R u79 Z743 79),(R Z6727 u110 110),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2241,(R (R Z7409 u88 88) u118 118),Z2241,Z2241⟩,Z3545,(R (R (R Z5539 u26 26) u56 56) u90 90)⟩,⟨⟨Z1135,(R Z6864 u44 44),Z1135,Z1135⟩,⟨(R u49 Z2719 49),(R (R Z7550 u88 88) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3813,(R Z6018 u116 116)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z6360 u88 88),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u86 Z1546 86),(R Z7025 u118 118),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z3121 u116 116),(R Z7716 u118 118),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R Z4906 u76 76)⟩,⟨⟨(R u79 Z556 79),(R Z6640 u110 110),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2009,(R (R Z7165 u44 44) u118 118),Z2009,Z2009⟩,(R u127 Z3294 127),Z5182⟩,⟨⟨(R u15 Z760 15),(R Z6774 u44 44),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z7465 u116 116),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3618,(R (R (R Z5584 u26 26) u56 56) u90 90)⟩,⟨⟨(R Z1259 u26 26),(R Z6887 u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u127 Z2837 127),Z7577,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3875,Z6060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6075,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1280,(R Z6898 u116 116),Z1280,Z1280⟩,⟨(R u127 Z2849 127),(R Z7618 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R (R (R Z4065 u26 26) u76 76) u90 90)⟩,⟨⟨(R u79 Z335 79),(R (R Z6383 u44 44) u88 88),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7031 u110 110) u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z3127 63),Z7722,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4916 u76 76)⟩,⟨⟨(R Z588 u44 44),(R Z6648 u118 118),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z2027,(R (R Z7170 u116 116) u118 118),Z2027,Z2027⟩,Z3317,(R Z5190 u56 56)⟩,⟨⟨(R u15 Z765 15),Z6785,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7474 u44 44),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3665,(R Z5643 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6112,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1383,(R Z6944 u118 118),Z1383,Z1383⟩,⟨(R u113 Z2946 113),Z7642,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4415 u26 26) u90 90)⟩,⟨⟨Z383,Z6452,Z383,Z383⟩,⟨(R Z1657 u88 88),(R Z7084 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z3194,(R Z7780 u118 118),Z3194,Z3194⟩,(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112)⟩,⟨⟨(R u79 Z659 79),(R (R Z6682 u44 44) u118 118),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z2107 u42 42),(R Z7349 u110 110),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3394,(R Z5484 u112 112)⟩,⟨⟨(R u84 Z948 84),(R Z6816 u118 118),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u49 Z2518 49),(R (R Z7508 u88 88) u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3716,(R (R Z5832 u56 56) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u76 76) u100 100),Z6236,(R (R (R Z189 u66 66) u76 76) u100 100),(R (R (R Z189 u66 66) u76 76) u100 100)⟩,⟨Z1447,Z6975,Z1447,Z1447⟩,⟨(R u63 Z3024 63),(R Z7674 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4813 u26 26) u90 90)⟩,⟨⟨(R u65 Z434 65),(R Z6528 u118 118),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u36 Z1825 36),(R Z7113 u44 44),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u63 Z3238 63),(R Z7821 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z5091⟩,⟨⟨Z718,(R Z6712 u118 118),Z718,Z718⟩,⟨(R u106 (R u98 Z2177 98) 106),(R (R Z7392 u110 110) u116 116),(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,Z3498,(R (R Z5524 u26 26) u90 90)⟩,⟨⟨(R u86 Z1053 86),(R Z6836 u116 116),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u113 Z2633 113),(R Z7539 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3765,(R Z5974 u88 88)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z6302,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1510,(R Z7004 u44 44),Z1510,Z1510⟩,⟨(R Z3094 u44 44),(R Z7702 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4881⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u90 90),(R Z6612 u44 44),(R (R (R Z506 u66 66) u76 76) u90 90),(R (R (R Z506 u66 66) u76 76) u90 90)⟩,⟨(R u102 Z1954 102),(R Z7143 u118 118),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u127 Z3261 127),(R (R (R Z7844 u44 44) u110 110) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R Z5123 u112 112)⟩,⟨⟨(R u79 Z748 79),Z6733,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2321,Z7426,Z2321,Z2321⟩,Z3553,(R (R Z5564 u26 26) u90 90)⟩,⟨⟨Z1167,(R (R Z6874 u44 44) u110 110),Z1167,Z1167⟩,⟨(R u113 Z2745 113),(R Z7556 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3830,Z6031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6083 u44 44),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6918 u88 88),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z7626 u44 44),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,Z4169⟩,⟨⟨(R u79 Z344 79),(R (R Z6394 u88 88) u118 118),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7035 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z3152 127),(R Z7726 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4920 u76 76)⟩,⟨⟨Z618,(R Z6659 u110 110),Z618,Z618⟩,⟨(R u36 Z2035 36),(R Z7305 u118 118),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3323,(R (R Z5419 u26 26) u90 90)⟩,⟨⟨(R u79 Z786 79),(R Z6791 u118 118),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7481 u44 44) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3680,(R Z5651 u56 56)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6140,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1392,(R Z6951 u88 88),Z1392,Z1392⟩,⟨(R u113 Z2958 113),Z7661,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4748 u56 56) u76 76)⟩,⟨⟨Z397,(R Z6476 u44 44),Z397,Z397⟩,⟨Z1765,(R Z7089 u88 88),Z1765,Z1765⟩,⟨Z3198,(R (R Z7788 u44 44) u116 116),Z3198,Z3198⟩,(R Z5004 u76 76)⟩,⟨⟨Z677,(R Z6687 u44 44),Z677,Z677⟩,⟨(R u106 Z2113 106),Z7369,(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3417,(R Z5504 u112 112)⟩,⟨⟨(R u84 Z952 84),Z6821,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u113 Z2534 113),(R Z7515 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3742,(R Z5867 u56 56)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z6248,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1479,(R Z6980 u118 118),Z1479,Z1479⟩,⟨(R u127 Z3045 127),(R (R Z7679 u44 44) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4820 u26 26) u90 90)⟩,⟨⟨(R u65 Z446 65),Z6580,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1871,Z7117,Z1871,Z1871⟩,⟨(R u127 Z3249 127),(R (R Z7827 u110 110) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R Z5102 u26 26) u90 90)⟩,⟨⟨(R Z722 u110 110),(R Z6717 u88 88),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z2189,(R Z7399 u88 88),Z2189,Z2189⟩,Z3517,(R (R (R Z5529 u26 26) u56 56) u90 90)⟩,⟨⟨(R Z1075 u81 81),(R Z6852 u110 110),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u36 Z2655 36),(R (R Z7543 u88 88) u116 116),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3774,Z5998⟩⟩,⟨⟨⟨(R u86 Z276 86),(R Z6330 u44 44),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1529,(R Z7012 u110 110),Z1529,Z1529⟩,⟨Z3107,(R Z7709 u116 116),Z3107,Z3107⟩,Z4897⟩,⟨⟨(R u15 Z518 15),(R Z6620 u116 116),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1977,(R Z7153 u44 44),Z1977,Z1977⟩,⟨(R u63 Z3267 63),(R (R Z7848 u44 44) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩,Z5143⟩,⟨⟨(R u79 Z752 79),(R Z6743 u44 44),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2345 u110 110),(R Z7441 u116 116),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3589,(R (R Z5576 u26 26) u90 90)⟩,⟨⟨(R Z1179 u88 88),(R (R Z6879 u110 110) u118 118),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R Z7560 u44 44) u88 88),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3854,Z6042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6090 u116 116),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1350,Z6926,Z1350,Z1350⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7632 u118 118),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,(R (R Z4371 u26 26) u90 90)⟩,⟨⟨Z359,Z6416,Z359,Z359⟩,⟨Z1630,(R Z7066 u118 118),Z1630,Z1630⟩,⟨(R u127 Z3163 127),(R (R Z7730 u116 116) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4963 u56 56) u76 76)⟩,⟨⟨Z643,(R Z6667 u118 118),Z643,Z643⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R Z7315 u44 44) u88 88),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,Z3327,(R (R Z5429 u26 26) u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6799 u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2478,(R Z7488 u118 118),Z2478,Z2478⟩,Z3690,Z5742⟩⟩,⟨⟨⟨Z139,(R Z6151 u44 44),Z139,Z139⟩,⟨Z1401,(R (R Z6955 u88 88) u110 110),Z1401,Z1401⟩,⟨(R Z2986 u42 42),(R Z7665 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z4763⟩,⟨⟨(R Z403 u88 88),(R Z6486 u118 118),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1810,(R (R Z7093 u88 88) u118 118),Z1810,Z1810⟩,⟨Z3210,(R Z7796 u118 118),Z3210,Z3210⟩,(R (R Z5047 u76 76) u112 112)⟩,⟨⟨Z688,(R (R Z6695 u110 110) u118 118),Z688,Z688⟩,⟨Z2125,(R Z7378 u44 44),Z2125,Z2125⟩,Z3436,(R (R Z5510 u26 26) u90 90)⟩,⟨⟨(R u84 (R u82 Z1010 82) 84),(R Z6825 u110 110),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R u49 Z2546 49),(R (R Z7519 u88 88) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3756,(R Z5871 u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6264,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1494,Z6986,Z1494,Z1494⟩,⟨(R u127 Z3056 127),(R (R Z7683 u110 110) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4825 u26 26) u90 90)⟩,⟨⟨(R u65 Z452 65),(R Z6592 u116 116),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1896 u38 38),Z7122,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3253 127),(R Z7832 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R Z5109 u26 26) u90 90)⟩,⟨⟨(R u15 Z735 15),Z6723,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2237,(R (R Z7406 u44 44) u88 88),Z2237,Z2237⟩,Z3525,(R (R Z5536 u26 26) u90 90)⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z6860 u116 116),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u49 Z2705 49),(R (R Z7547 u44 44) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3800,(R Z6012 u44 44)⟩⟩,⟨⟨⟨(R u102 (R u86 Z289 86) 102),(R Z6344 u118 118),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u86 Z1540 86),(R Z7020 u118 118),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z3116,(R Z7713 u44 44),Z3116,Z3116⟩,(R Z4901 u56 56)⟩,⟨⟨(R u79 Z550 79),(R Z6635 u44 44),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z2002,Z7162,Z2002,Z2002⟩,(R u63 Z3274 63),Z5170⟩,⟨⟨(R u79 Z757 79),Z6747,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2358,Z7461,Z2358,Z2358⟩,Z3613,(R (R (R (R Z5581 u26 26) u56 56) u90 90) u112 112)⟩,⟨⟨(R (R (R Z1205 u20 20) u22 22) u56 56),(R Z6883 u118 118),(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R (R Z1205 u20 20) u22 22) u56 56)⟩,⟨(R u63 Z2824 63),(R (R (R Z7564 u88 88) u116 116) u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3866,Z6052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6096 u118 118),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1370,(R Z6932 u88 88),Z1370,Z1370⟩,⟨(R u49 Z2921 49),(R Z7638 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R Z4391 u26 26) u90 90)⟩,⟨⟨Z369,(R Z6444 u118 118),Z369,Z369⟩,⟨(R Z1653 u88 88),Z7076,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z3175,(R Z7772 u110 110),Z3175,Z3175⟩,(R (R (R Z4968 u26 26) u76 76) u90 90)⟩,⟨⟨(R u79 Z648 79),(R (R Z6676 u44 44) u110 110),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z2081 u100 100) u112 112),Z7337,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3376,(R Z5450 u112 112)⟩,⟨⟨(R Z938 u20 20),(R (R Z6803 u88 88) u116 116),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u49 Z2511 49),(R Z7504 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3701,(R Z5749 u112 112)⟩⟩,⟨⟨⟨Z152,(R Z6163 u118 118),Z152,Z152⟩,⟨Z1427,Z6970,Z1427,Z1427⟩,⟨(R u106 Z2997 106),(R Z7670 u116 116),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z4767⟩,⟨⟨(R u1 Z414 1),Z6500,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1814 u97 97) u100 100),Z7109,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R Z3226 u110 110),(R (R Z7810 u44 44) u118 118),(R Z3226 u110 110),(R Z3226 u110 110)⟩,(R (R Z5053 u76 76) u112 112)⟩,⟨⟨Z694,(R (R Z6703 u116 116) u118 118),Z694,Z694⟩,⟨(R u106 (R u98 Z2170 98) 106),(R (R Z7388 u44 44) u110 110),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,Z3456,(R (R (R Z5518 u26 26) u56 56) u90 90)⟩,⟨⟨(R Z1046 u22 22),Z6831,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u49 Z2597 49),(R Z7533 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3761,Z5956⟩⟩,⟨⟨⟨Z244,(R Z6280 u110 110),Z244,Z244⟩,⟨Z1499,(R Z6990 u118 118),Z1499,Z1499⟩,⟨(R u127 Z3063 127),(R Z7687 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4854⟩,⟨⟨(R Z481 u42 42),Z6603,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u102 Z1905 102),(R Z7126 u118 118),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z3257 127),(R (R Z7838 u110 110) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R (R Z5113 u26 26) u90 90)⟩,⟨⟨(R u79 Z744 79),(R Z6728 u116 116),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 Z2271 106),(R Z7410 u88 88),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3546,(R (R Z5540 u26 26) u90 90)⟩,⟨⟨Z1136,(R Z6867 u118 118),Z1136,Z1136⟩,⟨(R u113 Z2738 113),(R Z7551 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3814,(R Z6020 u116 116)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z6366 u88 88),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1549 u90 90),(R (R Z7027 u44 44) u110 110),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z3122 u116 116),Z7717,(R Z3122 u116 116),(R Z3122 u116 116)⟩,(R (R (R Z4907 u26 26) u76 76) u90 90)⟩,⟨⟨(R u79 Z557 79),(R Z6642 u116 116),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2013,(R Z7166 u44 44),Z2013,Z2013⟩,(R u127 Z3295 127),(R Z5184 u56 56)⟩,⟨⟨(R u15 Z761 15),(R Z6776 u116 116),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z7466 u118 118),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3619,(R (R (R Z5585 u26 26) u56 56) u90 90)⟩,⟨⟨(R Z1260 u26 26),Z6889,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u127 Z2840 127),(R Z7583 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3880,Z6066⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20108 ok20108)
