import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s26887 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 79168327221264) (lf 57349) (lf 57349)) (node (lf 129205167022219) (lf 102260219002932) (lf 129205167022219) (lf 129205167022219)) (node (lf 135804250415315) (lf 14765514844) (lf 135804250415315) (lf 135804250415315)) (lf 141304224653533)) (node (node (lf 9887652990688889487364) (lf 8855364976076177129488) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93696104730989123407757334) (lf 1080963973643927606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553499295900) (lf 93467883945996) (lf 138553499295900) (lf 138553499295900)) (lf 3227913)) (node (node (lf 14429642899) (lf 117658213859356) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810925) (lf 14362935382) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040960235) (lf 134150351552532) (lf 16040960235) (lf 16040960235)) (lf 3490133)) (node (node (lf 8117414157133615890572) (lf 13825065004) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486466154191170060422) (lf 1008923970718318676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 138555110105316) (lf 6936777505910978658346) (lf 138555110105316) (lf 138555110105316)) (lf 100066497314860))) (node (node (node (lf 1089541) (lf 9150368766067990708240) (lf 1089541) (lf 1089541)) (node (lf 11142328850567594819598) (lf 123158724870196) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526963769429) (lf 134155385372728) (lf 66526963769429) (lf 66526963769429)) (lf 1007727)) (node (node (lf 9731956871) (lf 9298239956233342550032) (lf 9731956871) (lf 9731956871)) (node (lf 66524279136309) (lf 1008916280176803898) (lf 66524279136309) (lf 66524279136309)) (node (lf 1013431976714764448) (lf 1098979473543856140) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3408159)) (node (node (lf 118759605141652) (lf 9150593952646429409308) (lf 118759605141652) (lf 118759605141652)) (node (lf 516143) (lf 981902379933450326) (lf 516143) (lf 516143)) (node (lf 13429788191944845590572) (lf 103366038880306) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342691)) (node (node (lf 1826971) (lf 131948912214060) (lf 1826971) (lf 1826971)) (node (lf 981897982089117834) (lf 9150666047623862812768) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66527500640313) (lf 7748515317645549535288) (lf 66527500640313) (lf 66527500640313)) (lf 981884785264377910))) (node (node (node (lf 11208351879) (lf 9150404794865009737744) (lf 11208351879) (lf 11208351879)) (node (lf 1581201) (lf 119852807913524) (lf 1581201) (lf 1581201)) (node (lf 121510733439131) (lf 134155385585746) (lf 121510733439131) (lf 121510733439131)) (lf 1958111)) (node (node (lf 1204243) (lf 837755296490618908) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 1117002671636545600) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 8117540246923703418892) (lf 1990891) (lf 1990891)) (lf 3359031)) (node (node (lf 1286173) (lf 109963377033260) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595545760) (lf 136353267253326) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16175194287) (lf 118759872987196) (lf 16175194287) (lf 16175194287)) (lf 3539321)) (node (node (lf 15100813469) (lf 864786790262145070) (lf 15100813469) (lf 15100813469)) (node (lf 6510206993) (lf 945832893065191436) (lf 6510206993) (lf 6510206993)) (node (lf 1153058410180837560) (lf 8117540273311982485564) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 131954818441328))) (node (node (node (lf 9597722763) (lf 963880281084444688) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286643) (lf 8855301946572114755638) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398294557) (lf 14093533192) (lf 51133398294557) (lf 51133398294557)) (lf 17249050817)) (node (node (lf 46732801187861) (lf 7600923335263932383260) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738222026797) (lf 1080969471202066496) (lf 35738222026797) (lf 35738222026797)) (node (lf 7986798631) (lf 16375775252) (lf 7986798631) (lf 7986798631)) (lf 3227973)) (node (node (lf 121508719730843) (lf 105558753935404) (lf 121508719730843) (lf 121508719730843)) (node (lf 109964384813188) (lf 136354475212896) (lf 109964384813188) (lf 109964384813188)) (node (lf 16846332147) (lf 14093713490) (lf 16846332147) (lf 16846332147)) (lf 10939924496)) (node (node (lf 10847144912192639614982) (lf 8855401021365870575662) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933972369429) (lf 12819251250) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727732019261) (lf 1062964968028962898) (lf 68727732019261) (lf 68727732019261)) (lf 1080987063388209219)))) (node (node (node (node (lf 1106053) (lf 9664036880) (lf 1106053) (lf 1106053)) (node (lf 1053944578863022218) (lf 109964048203828) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 135804250415255) (lf 1826920) (lf 135804250415255) (lf 135804250415255)) (lf 139104664527037)) (node (node (lf 702640716170477700) (lf 1008885487811330064) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135802102669463) (lf 8855446061760190873654) (lf 135802102669463) (lf 135802102669463)) (node (lf 778327) (lf 108861046964236) (lf 778327) (lf 778327)) (lf 3178765)) (node (node (lf 12416376981) (lf 136349911810076) (lf 12416376981) (lf 12416376981)) (node (lf 139101174472891) (lf 16644636792) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040943819) (lf 129753513033766) (lf 16040943819) (lf 16040943819)) (lf 3424599)) (node (node (lf 221207) (lf 15033172012) (lf 221207) (lf 221207)) (node (lf 13490503876) (lf 1080987063388209236) (lf 13490503876) (lf 13490503876)) (node (lf 7986667575) (lf 1098981674580410410) (lf 7986667575) (lf 7986667575)) (lf 10939433004))) (node (node (node (lf 1409392645) (lf 864770297587728400) (lf 1409392645) (lf 1409392645)) (node (lf 16040452267) (lf 688180) (lf 16040452267) (lf 16040452267)) (node (lf 136903762043081) (lf 134153237921852) (lf 136903762043081) (lf 136903762043081)) (lf 2105595)) (node (node (lf 13892706443) (lf 864776894657429532) (lf 13892706443) (lf 13892706443)) (node (lf 12953526455) (lf 119859250413626) (lf 12953526455) (lf 12953526455)) (node (lf 843877) (lf 7969840193544191967244) (lf 843877) (lf 843877)) (lf 3309863)) (node (node (lf 6107144219) (lf 1116988373152940076) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 1008926176720978010) (lf 1564847) (lf 1564847)) (node (lf 1135039063399416036) (lf 11946229810) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342697)) (node (node (lf 1564815) (lf 1080981565829988396) (lf 1564815) (lf 1564815)) (node (lf 1695823) (lf 122605478772744) (lf 1695823) (lf 1695823)) (node (lf 136905775554777) (lf 8117513249515194957880) (lf 136905775554777) (lf 136905775554777)) (lf 1135009371618508858))) (node (node (node (lf 13356032135) (lf 105562780467216) (lf 13356032135) (lf 13356032135)) (node (lf 131954281660560) (lf 1008923970718318644) (lf 131954281660560) (lf 131954281660560)) (node (lf 138003407855771) (lf 1062970465587028060) (lf 138003407855771) (lf 138003407855771)) (lf 8658067577)) (node (node (lf 10134659219) (lf 85767544537116) (lf 10134659219) (lf 10134659219)) (node (lf 103916399583387) (lf 117660629778496) (lf 103916399583387) (lf 103916399583387)) (node (lf 8929278100447367282850) (lf 134149814681612) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359035)) (node (node (lf 51131384569869) (lf 1116992771199516716) (lf 51131384569869) (lf 51131384569869)) (node (lf 680003) (lf 15033172052) (lf 680003) (lf 680003)) (node (lf 16040911023) (lf 16376102972) (lf 16040911023) (lf 16040911023)) (lf 3391869)) (node (node (lf 15100813457) (lf 1135002771930906670) (lf 15100813457) (lf 15100813457)) (node (lf 1728595) (lf 12819005460) (lf 1728595) (lf 1728595)) (node (lf 8255135803) (lf 1099008064067829820) (lf 8255135803) (lf 8255135803)) (lf 16107462768))) (node (node (node (lf 11476787339) (lf 1135017066924834832) (lf 11476787339) (lf 11476787339)) (node (lf 11363464596172608782356) (lf 1080973873946427446) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 68725987057693) (lf 134151827439624) (lf 68725987057693) (lf 68725987057693)) (lf 17248952545)) (node (node (lf 83418980840616371454885892) (lf 8855301932278463594524) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33539064504349) (lf 8855401031261475225664) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577781959) (lf 7969840197942238478356) (lf 16577781959) (lf 16577781959)) (lf 3211591)) (node (node (lf 103914654638221) (lf 1080969471201902636) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630279) (lf 963883575726997582) (lf 1630279) (lf 1630279)) (node (lf 16577880243) (lf 16376332376) (lf 16577880243) (lf 16577880243)) (lf 89620667007004)) (node (node (lf 12282290311) (lf 9298239972726016966702) (lf 12282290311) (lf 12282290311)) (node (lf 51133264076869) (lf 12819333180) (lf 51133264076869) (lf 51133264076869)) (node (lf 114852675792889672121417788) (lf 134155183390812) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 702640710196887568)))) (node (node (node (node (lf 1138823) (lf 1080943082922672144) (lf 1138823) (lf 1138823)) (node (lf 59926403964941) (lf 981890277923356724) (lf 59926403964941) (lf 59926403964941)) (node (lf 8191327264458147414166) (lf 1998943) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445872513900345131196)) (node (node (lf 85771370446980) (lf 8265105194513416765456) (lf 85771370446980) (lf 85771370446980)) (node (lf 135801968320663) (lf 900825491073138746) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827031) (lf 9396092940) (lf 1827031) (lf 1827031)) (lf 3490065)) (node (node (lf 14563942549) (lf 8855364982673246896156) (lf 14563942549) (lf 14563942549)) (node (lf 138551351550138) (lf 1008919579651211342) (lf 138551351550138) (lf 138551351550138)) (node (lf 15772246187) (lf 107763548586026) (lf 15772246187) (lf 15772246187)) (lf 3277149)) (node (node (lf 1319067) (lf 113255335444524) (lf 1319067) (lf 1319067)) (node (lf 12175328519692063694914) (lf 1135043453861691476) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16712130743) (lf 7969840214434912895026) (lf 16712130743) (lf 16712130743)) (lf 102265520603188))) (node (node (node (lf 13221601413) (lf 1008885487811067920) (lf 13221601413) (lf 13221601413)) (node (lf 96218744414351) (lf 16107044916) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101272265) (lf 134155385471044) (lf 15101272265) (lf 15101272265)) (lf 2105535)) (node (node (lf 7600842263877932630150) (lf 963856087935975452) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711622839) (lf 9298167921729048674362) (lf 16711622839) (lf 16711622839)) (node (lf 1892581) (lf 1098981672567144460) (lf 1892581) (lf 1892581)) (lf 3391789)) (node (node (lf 12550643867) (lf 13422198828) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268288241696) (lf 1135030264822464608) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 138554573168868) (lf 107764488110136) (lf 138554573168868) (lf 138554573168868)) (lf 3342701)) (node (node (lf 4362346525) (lf 1117012562409111596) (lf 4362346525) (lf 4362346525)) (node (lf 131405532717199) (lf 122609103093768) (lf 131405532717199) (lf 131405532717199)) (node (lf 141303956283577) (lf 134152767471672) (lf 141303956283577) (lf 141303956283577)) (lf 1008911880586788928))) (node (node (node (lf 1188959098322862084) (lf 8043645186436697161744) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 133603213631667) (lf 1135030259721961524) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675162) (lf 76972793364488) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8658034801)) (node (node (lf 12013723795) (lf 100066027552796) (lf 12013723795) (lf 12013723795)) (node (lf 138001260044443) (lf 136352327729216) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693637) (lf 101165002326036) (lf 7315693637) (lf 7315693637)) (lf 3408193)) (node (node (lf 85837127663781805736280076) (lf 102260219002924) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 123159664394326) (lf 1728707) (lf 1728707)) (node (lf 7584194665) (lf 129755526299716) (lf 7584194665) (lf 7584194665)) (lf 3383707)) (node (node (lf 417827) (lf 900825490267832366) (lf 417827) (lf 417827)) (node (lf 120410953375891) (lf 1004418175557320724) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980598971) (lf 1098999268511547460) (lf 16980598971) (lf 16980598971)) (lf 1008919572671741987))) (node (node (node (lf 13624500363) (lf 123154966773776) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (node (lf 123709890977949) (lf 134153975185416) (lf 123709890977949) (lf 123709890977949)) (lf 3162371)) (node (node (lf 1237015) (lf 109961632448540) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 9298140903429819285568) (lf 68723570860061) (lf 68723570860061)) (node (lf 1621357445551800420) (lf 1098986071150592020) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3195211)) (node (node (lf 121506572181645) (lf 113263120072748) (lf 121506572181645) (lf 121506572181645)) (node (lf 127007486189767) (lf 8265105228598277226574) (lf 127007486189767) (lf 127007486189767)) (node (lf 9224480056519836713138) (lf 15838576744) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 864780749122306076)) (node (node (lf 1515687) (lf 100061195714612) (lf 1515687) (lf 1515687)) (node (lf 12544200349672429731860) (lf 13289119814) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 139105067245789) (lf 7600761199080276983824)))) (node (node (node (node (lf 1335435) (lf 7084333429808762830864) (lf 1335435) (lf 1335435)) (node (lf 1351139265865949196) (lf 1638452) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1777753) (lf 1004413778987139114) (lf 1777753) (lf 1777753)) (lf 9445872510601273245884)) (node (node (lf 3154255887) (lf 8855446040869469945872) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651826838) (lf 8265006138411358617658) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106390194929471084095537184) (lf 747674510937079820) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3440925)) (node (node (lf 118757994446996) (lf 1116978477548601372) (lf 118757994446996) (lf 118757994446996)) (node (lf 138551351550108) (lf 119860189937748) (lf 138551351550108) (lf 138551351550108)) (node (lf 62129722662957) (lf 11409358890) (lf 62129722662957) (lf 62129722662957)) (lf 3440993)) (node (node (lf 1826977) (lf 1135020364117164076) (lf 1826977) (lf 1826977)) (node (lf 129207314800843) (lf 8855446081551400173658) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781943) (lf 8117414170323392626744) (lf 16577781943) (lf 16577781943)) (lf 123156241842228))) (node (node (node (lf 2617319431) (lf 100065222246416) (lf 2617319431) (lf 2617319431)) (node (lf 1433745) (lf 981897974504865844) (lf 1433745) (lf 1433745)) (node (lf 51133398278219) (lf 1062960569982378058) (lf 51133398278219) (lf 51133398278219)) (lf 2056383)) (node (node (lf 10035172900632860393480) (lf 1116978477548273692) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 2039993) (lf 963880284305670208) (lf 2039993) (lf 2039993)) (node (lf 1876131) (lf 1098989369148653580) (lf 1876131) (lf 1876131)) (lf 3457327)) (node (node (lf 12550627467) (lf 131948911951916) (lf 12550627467) (lf 12550627467)) (node (lf 141300197728441) (lf 13825114190) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449731119) (lf 129754720993336) (lf 7449731119) (lf 7449731119)) (lf 3375481)) (node (node (lf 6510092321) (lf 1135030259721961516) (lf 6510092321) (lf 6510092321)) (node (lf 1071978770998050958) (lf 16376389640) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1153058410315284664) (lf 1098986073834946620) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1638595))) (node (node (node (lf 1138699) (lf 9298023783451228373008) (lf 1138699) (lf 1138699)) (node (lf 1089973376620322978) (lf 9297996782744185028662) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53332555817045) (lf 11408850952) (lf 53332555817045) (lf 53332555817045)) (lf 8657838145)) (node (node (lf 14161436819) (lf 102265050841116) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150619963546) (lf 8855365002464456196160) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 134156258156740) (lf 118757188632596) (lf 134156258156740) (lf 134156258156740)) (lf 3522881)) (node (node (lf 103914386186389) (lf 1135009369000722476) (lf 103914386186389) (lf 103914386186389)) (node (lf 11953940565910645915652) (lf 131956025983066) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990771) (lf 16376184902) (lf 1990771) (lf 1990771)) (lf 734172510832263184)) (node (node (lf 1368103) (lf 11677630510) (lf 1368103) (lf 1368103)) (node (lf 1089990970752647314) (lf 12819152934) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846250171) (lf 1099008064738918470) (lf 16846250171) (lf 16846250171)) (lf 1080983768276009050))) (node (node (node (lf 24740957888523) (lf 927820693713305616) (lf 24740957888523) (lf 24740957888523)) (node (lf 65424633159703) (lf 8265069186607118663734) (lf 65424633159703) (lf 65424633159703)) (node (lf 123160135155868) (lf 81373255860236) (lf 123160135155868) (lf 123160135155868)) (lf 3293443)) (node (node (lf 1237127) (lf 1117002669220626460) (lf 1237127) (lf 1237127)) (node (lf 35738221912093) (lf 9150666030031676768320) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925227) (lf 1098993767732101140) (lf 1925227) (lf 1925227)) (lf 3162451)) (node (node (lf 8117288054694580748428) (lf 123158724870188) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118211393151111) (lf 9298167932724164952142) (lf 118211393151111) (lf 118211393151111)) (node (lf 1135043461982863588) (lf 1098981674311974950) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1080953531236483100)) (node (node (lf 90068884532266470469812234) (lf 1135007169977434164) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 103367511432038939215151126) (lf 14094426194) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139105067049149) (lf 8855139796094808195088))))) (node (node (node (node (node (lf 90117) (lf 819734300642869264) (lf 90117) (lf 90117)) (node (lf 837765199679471754) (lf 1008908577555300404) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 119311441748119) (lf 14967079004) (lf 119311441748119) (lf 119311441748119)) (lf 141304224653501)) (node (node (lf 9887652997285959254020) (lf 9298086833846011674640) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101717107957927) (lf 1116992771199762486) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 101164465455116) (lf 1826911) (lf 1826911)) (lf 3260681)) (node (node (lf 12282159239) (lf 119857237147676) (lf 12282159239) (lf 12282159239)) (node (lf 68723570810909) (lf 14631370842) (lf 68723570810909) (lf 68723570810909)) (node (lf 16846266603) (lf 93469628776486) (lf 16846266603) (lf 16846266603)) (lf 3539285)) (node (node (lf 270363) (lf 688172) (lf 270363) (lf 270363)) (node (lf 8486466157489704943750) (lf 1080981565829988436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2023543) (lf 6936804527508742930474) (lf 2023543) (lf 2023543)) (lf 102265520603180))) (node (node (node (lf 872488965) (lf 9297942718657935556624) (lf 872488965) (lf 872488965)) (node (lf 91277957943849737030778894) (lf 131954818023476) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709622509769) (lf 1004413780195098684) (lf 123709622509769) (lf 123709622509769)) (lf 974959)) (node (node (lf 11745239183) (lf 9298275985030361579536) (lf 11745239183) (lf 11745239183)) (node (lf 66524816023607) (lf 1080973874214862906) (lf 66524816023607) (lf 66524816023607)) (node (lf 9445746397716005191840) (lf 7231970430594467725324) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3440927)) (node (node (lf 1269787) (lf 9150666010240467468316) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 1008923977697722454) (lf 1581247) (lf 1581247)) (node (lf 139104396091627) (lf 107764085456946) (lf 139104396091627) (lf 139104396091627)) (lf 3178857)) (node (node (lf 1237135) (lf 136347495596076) (lf 1237135) (lf 1237135)) (node (lf 1053955576127045770) (lf 9298240000213807661152) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13872528070710259417176) (lf 8117450199120411656248) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 1135007172595253302))) (node (node (node (lf 13355835527) (lf 7084387473004291375120) (lf 13355835527) (lf 13355835527)) (node (lf 1974465) (lf 123151745450036) (lf 1974465) (lf 1974465)) (node (lf 138003542139083) (lf 118754235899992) (lf 138003542139083) (lf 138003542139083)) (lf 1958079)) (node (node (lf 3422724115) (lf 864776894657495068) (lf 3422724115) (lf 3422724115)) (node (lf 103916399648939) (lf 1135017070146060352) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925283) (lf 8707836057283482812428) (lf 1925283) (lf 1925283)) (lf 3424567)) (node (node (lf 33537050976269) (lf 12214255660) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 138552290541646) (lf 565315) (lf 565315)) (node (lf 16040943823) (lf 120958896275516) (lf 16040943823) (lf 16040943823)) (lf 3187075)) (node (node (lf 1319057) (lf 109962840145966) (lf 1319057) (lf 1319057)) (node (lf 7583948817) (lf 1062926485121916940) (lf 7583948817) (lf 7583948817)) (node (lf 2056315) (lf 1098997068951388220) (lf 2056315) (lf 2056315)) (lf 13825761358))) (node (node (node (lf 10403029131) (lf 1008916277358231568) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579221) (lf 9298023804341949300790) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725718605853) (lf 851976) (lf 68725718605853) (lf 68725718605853)) (lf 17249018097)) (node (node (lf 10182836931262867980292) (lf 864776895999770652) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35738222026781) (lf 1116998268757901376) (lf 35738222026781) (lf 35738222026781)) (node (lf 6912794663) (lf 1098969578475929620) (lf 6912794663) (lf 6912794663)) (lf 3260741)) (node (node (lf 88521223348365) (lf 963875879145439276) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026930679425286276) (lf 138553498501216) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443662547) (lf 16376283218) (lf 16443662547) (lf 16443662547)) (lf 1008885487810928656)) (node (node (lf 12282355879) (lf 9150548926545760272430) (lf 12282355879) (lf 12282355879)) (node (lf 51132995625029) (lf 14966734898) (lf 51132995625029) (lf 51132995625029)) (node (lf 14020102025499227553884) (lf 134154512302162) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 1135039058432458864)))) (node (node (node (node (lf 1138821) (lf 927820693310373904) (lf 1138821) (lf 1138821)) (node (lf 8633913991695749628042) (lf 12885426228) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 135804116164807) (lf 15839256684) (lf 135804116164807) (lf 135804116164807)) (lf 139104664395965)) (node (node (lf 702640716170477700) (lf 1080943082922999824) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 100617327796375) (lf 9150593966940080570422) (lf 100617327796375) (lf 100617327796375)) (node (lf 778319) (lf 115458116829196) (lf 778319) (lf 778319)) (lf 3244301)) (node (node (lf 14563860629) (lf 138548935098396) (lf 14563860629) (lf 14563860629)) (node (lf 139100906021021) (lf 16913072252) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040943787) (lf 16375922726) (lf 16040943787) (lf 16040943787)) (lf 3490135)) (node (node (lf 221199) (lf 16107044908) (lf 221199) (lf 221199)) (node (lf 118760746303684) (lf 1117015860944044116) (lf 118760746303684) (lf 118760746303684)) (node (lf 16712130803) (lf 1098989371161919530) (lf 16712130803) (lf 16712130803)) (lf 119857706909740))) (node (node (node (lf 4630618117) (lf 109960826880016) (lf 4630618117) (lf 4630618117)) (node (lf 11745419407) (lf 14362001460) (lf 11745419407) (lf 11745419407)) (node (lf 14564384969) (lf 1004418178778546244) (lf 14564384969) (lf 14564384969)) (lf 2105591)) (node (node (lf 11745222791) (lf 109961632120860) (lf 11745222791) (lf 11745222791)) (node (lf 136902151184567) (lf 123157785346106) (lf 136902151184567) (lf 136902151184567)) (node (lf 876647) (lf 8117414146134136815628) (lf 876647) (lf 876647)) (lf 3326247)) (node (node (lf 6107389979) (lf 100059182432300) (lf 6107389979) (lf 6107389979)) (node (lf 1581121) (lf 1117012567778066522) (lf 1581121) (lf 1581121)) (node (lf 131957302051044) (lf 129754318340146) (lf 131957302051044) (lf 131957302051044)) (lf 3178861)) (node (node (lf 1826959) (lf 1117010363385823276) (lf 1826959) (lf 1826959)) (node (lf 5302214727) (lf 1564680) (lf 5302214727) (lf 5302214727)) (node (lf 136905775554745) (lf 1098993770148020280) (lf 136905775554745) (lf 136905775554745)) (lf 12886237248))) (node (node (node (lf 891803995751956615) (lf 7600923328666862616592) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1466419) (lf 1008926169741606964) (lf 1466419) (lf 1466419)) (node (lf 138003407790235) (lf 134155385667676) (lf 138003407790235) (lf 138003407790235)) (lf 8658067569)) (node (node (lf 10403094675) (lf 1008892084880834588) (lf 10403094675) (lf 10403094675)) (node (lf 138001394393259) (lf 119859653066816) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876069) (lf 1099008060846604300) (lf 1876069) (lf 1876069)) (lf 3391803)) (node (node (lf 85835946946058649289785356) (lf 864793387331960876) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1614019) (lf 16107044948) (lf 1614019) (lf 1614019)) (node (lf 16040714415) (lf 115461874925636) (lf 16040714415) (lf 16040714415)) (lf 3416479)) (node (node (lf 15101075617) (lf 8855256906177794457646) (lf 15101075617) (lf 15101075617)) (node (lf 50033618231379) (lf 14966489108) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980599027) (lf 8117513256112264724548) (lf 16980599027) (lf 16980599027)) (lf 16644333688))) (node (node (node (lf 13624270987) (lf 113259361976336) (lf 13624270987) (lf 13624270987)) (node (lf 1387141674337476658) (lf 1117002670965456950) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 68725718556701) (lf 134152767078408) (lf 68725718556701) (lf 68725718556701)) (lf 17248952513)) (node (node (lf 10537312403) (lf 9298023790048298139676) (lf 10537312403) (lf 10537312403)) (node (lf 68723570860085) (lf 9150548936441364922432) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577781927) (lf 1098981673104015380) (lf 16577781927) (lf 16577781927)) (lf 3293511)) (node (node (lf 121506840682637) (lf 1116998268757737516) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736546106338197510) (lf 1008919572671791182) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846315731) (lf 14764802140) (lf 16846315731) (lf 16846315731)) (lf 89620667072540)) (node (node (lf 15503646887) (lf 837769590141796404) (lf 15503646887) (lf 15503646887)) (node (lf 51133264076821) (lf 14966816828) (lf 51133264076821) (lf 51133264076821)) (node (lf 14020088513050138345532) (lf 1099008066215313500) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 7084252365015470014480)))) (node (node (node (node (lf 1204359) (lf 1116971880478507024) (lf 1204359) (lf 1204359)) (node (lf 59927477723149) (lf 1008911876090232884) (lf 59927477723149) (lf 59927477723149)) (node (lf 9076798002144061571222) (lf 1999071) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445872513900345000124)) (node (node (lf 85771571798148) (lf 9150548910053085855760) (lf 85771571798148) (lf 85771571798148)) (node (lf 7010591510958326464662) (lf 105565599039546) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827023) (lf 129751768203276) (lf 1827023) (lf 1827023)) (lf 3277077)) (node (node (lf 14564139157) (lf 981870486714220572) (lf 14564139157) (lf 14564139157)) (node (lf 1135012671898730652) (lf 1080977173689270350) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 9224444023324234301610) (lf 108863060230186) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3318163)) (node (node (lf 1319063) (lf 1008919572671741996) (lf 1319063) (lf 1319063)) (node (lf 12175256455500754599946) (lf 8855446079352376918102) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880279) (lf 7231970454783723536440) (lf 16577880279) (lf 16577880279)) (lf 105564055535668))) (node (node (node (lf 13221666949) (lf 1134986279256490000) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971407) (lf 16643981364) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711950553) (lf 1004418178912763974) (lf 16711950553) (lf 16711950553)) (lf 2056439)) (node (node (lf 1187857) (lf 981870486713892892) (lf 1187857) (lf 1187857)) (node (lf 1581241) (lf 13423345728) (lf 1581241) (lf 1581241)) (node (lf 1925349) (lf 1098986070613721100) (lf 1925349) (lf 1925349)) (lf 3457325)) (node (node (lf 14698127515) (lf 426028) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705601568) (lf 1117024662405972080) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1957999) (lf 118759604551736) (lf 1957999) (lf 1957999)) (lf 3285391)) (node (node (lf 6509830173) (lf 1135026961187029036) (lf 6509830173) (lf 6509830173)) (node (lf 131405532684431) (lf 122609640030216) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905641107641) (lf 7748515319844572790844) (lf 136905641107641) (lf 136905641107641)) (lf 1080969474624847936))) (node (node (node (lf 145136138895364) (lf 8265006115321614434320) (lf 145136138895364) (lf 145136138895364)) (node (lf 133602945163411) (lf 1135039055815114804) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029609626) (lf 134149813927944) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658034785)) (node (node (lf 14161207443) (lf 8264961085922410414108) (lf 14161207443) (lf 14161207443)) (node (lf 7010609527555859234970) (lf 138551351017536) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443613413) (lf 103364025614356) (lf 16443613413) (lf 16443613413)) (lf 3440961)) (node (node (lf 85837127663780156267462668) (lf 981886979388424236) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 131955757547606) (lf 1613893) (lf 1613893)) (node (lf 16175194349) (lf 16376168516) (lf 16175194349) (lf 16175194349)) (lf 3408255)) (node (node (lf 1368227) (lf 8265006131814288850990) (lf 1368227) (lf 1368227)) (node (lf 1089990970954113218) (lf 1004423673115541524) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315739) (lf 134153572778052) (lf 16846315739) (lf 16846315739)) (lf 1008919572671742019))) (node (node (node (lf 7453250302387237781643) (lf 131951059927056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 131953610063926) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766813) (lf 1062964968028782600) (lf 139103053766813) (lf 139103053766813)) (lf 3187075)) (node (node (lf 5838659603) (lf 981894680399265820) (lf 5838659603) (lf 5838659603)) (node (lf 35738221977645) (lf 8855446067257749012544) (lf 35738221977645) (lf 35738221977645)) (node (lf 1621361843598311524) (lf 8117513229723985657876) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3342667)) (node (node (lf 121508719730837) (lf 13422460972) (lf 121508719730837) (lf 121508719730837)) (node (lf 113812943986823) (lf 8265123242996786741326) (lf 113812943986823) (lf 113812943986823)) (node (lf 139104933028083) (lf 1998952) (lf 139104933028083) (lf 139104933028083)) (lf 10940022812)) (node (node (lf 1507494) (lf 963870381587218484) (lf 1507494) (lf 1507494)) (node (lf 12544200349672429617172) (lf 14966898758) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 139105067245757) (lf 702640712344371216)))) (node (node (node (node (lf 1335443) (lf 900815592649768976) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 113263120072756) (lf 1433647) (lf 1433647)) (node (lf 53332287348821) (lf 1004418177033715754) (lf 53332287348821) (lf 53332287348821)) (lf 1056891)) (node (node (lf 5301739535) (lf 9150593946049359642640) (lf 5301739535) (lf 5301739535)) (node (lf 9076653868811560468630) (lf 9298023806540972556346) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345474265) (lf 1098969577939058700) (lf 141302345474265) (lf 141302345474265)) (lf 3490077)) (node (node (lf 972878685320429716) (lf 1134992876326518812) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 532543) (lf 123158724870228) (lf 532543) (lf 532543)) (node (lf 68727060930605) (lf 129753781469226) (lf 68727060930605) (lf 68727060930605)) (lf 3490145)) (node (node (lf 1269911) (lf 117653516222508) (lf 1269911) (lf 1269911)) (node (lf 120410416439435) (lf 9150593986731289870426) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577650871) (lf 846777891995222072) (lf 16577650871) (lf 16577650871)) (lf 131952334995508))) (node (node (node (lf 4764803079) (lf 819734302656217104) (lf 4764803079) (lf 4764803079)) (node (lf 1974447) (lf 1008919572671742004) (lf 1974447) (lf 1974447)) (node (lf 104576584825608357357961242) (lf 134155385520202) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2023663)) (node (node (lf 9731956877) (lf 1134992876326191132) (lf 9731956877) (lf 9731956877)) (node (lf 33539064487979) (lf 981894682815184960) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 8117513225325939146764) (lf 1925351) (lf 1925351)) (lf 3522863)) (node (node (lf 14698111115) (lf 138546787024940) (lf 14698111115) (lf 14698111115)) (node (lf 12953559201) (lf 119860592590926) (lf 12953559201) (lf 12953559201)) (node (lf 16175194347) (lf 16376070200) (lf 16175194347) (lf 16175194347)) (lf 3424633)) (node (node (lf 1319069) (lf 1117024657037197356) (lf 1319069) (lf 1319069)) (node (lf 1071978770998018190) (lf 12818939916) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9445854497302812229816) (lf 7969903270327254335548) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 113263120769102))) (node (node (node (lf 2885787659) (lf 13422952464) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177395601554) (lf 900825490804703286) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725987057755) (lf 12348489736) (lf 68725987057755) (lf 68725987057755)) (lf 17249050873)) (node (node (lf 7748434236364146507923) (lf 9297996768450533867548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 9298086860234290741312) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 120956211920916) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 121506572230805) (lf 109964048203820) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953940565910645915652) (lf 136354072559706) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986896947) (lf 13556842570) (lf 7986896947) (lf 7986896947)) (lf 89619861766160)) (node (node (lf 30239724199943) (lf 119858445107246) (lf 30239724199943) (lf 30239724199943)) (node (lf 8929206034056095482002) (lf 14966636582) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846119099) (lf 8707809069770579001418) (lf 16846119099) (lf 16846119099)) (lf 1135026963804553306))) (node (node (node (lf 24740957921293) (lf 7896134284241535614992) (lf 24740957921293) (lf 24740957921293)) (node (lf 93694038668630720082395158) (lf 9298086854736732602422) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1135030266232520860) (lf 7969660049559096819724) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3350935)) (node (node (lf 1499287) (lf 1135017067730141212) (lf 1499287) (lf 1499287)) (node (lf 68723839311917) (lf 9298276011418640646208) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315742795) (lf 8117540251321749930004) (lf 7315742795) (lf 7315742795)) (lf 3227987)) (node (node (lf 8117414157133615939732) (lf 131954818023468) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8486466157489772093634) (lf 9298239990318203011150) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 138555110105330) (lf 1098986072358551590) (lf 138555110105330) (lf 138555110105330)) (lf 1116982328255512604)) (node (node (lf 102816082649227) (lf 864793387331960884) (lf 102816082649227) (lf 102816082649227)) (node (lf 103367511432038939215052822) (lf 14966997074) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 141304224719085) (lf 9150287701274697891856))))) (node (node (node (node (node (lf 155655) (lf 864770297587662864) (lf 155655) (lf 155655)) (node (lf 1053944579064422562) (lf 1080966172666970164) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 135804250415303) (lf 1564776) (lf 135804250415303) (lf 135804250415303)) (lf 141304224522429)) (node (node (lf 86321394720907) (lf 963849490866536464) (lf 86321394720907) (lf 86321394720907)) (node (lf 101717107957911) (lf 8265105215404137693238) (lf 101717107957911) (lf 101717107957911)) (node (lf 794719) (lf 103363488743436) (lf 794719) (lf 794719)) (lf 3293449)) (node (node (lf 14429642887) (lf 123155772080156) (lf 14429642887) (lf 14429642887)) (node (lf 68723570745373) (lf 15034024032) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906726091) (lf 103365233573926) (lf 15906726091) (lf 15906726091)) (lf 3359063)) (node (node (lf 270359) (lf 14362001452) (lf 270359) (lf 270359)) (node (lf 119310502125765) (lf 1008926169741606996) (lf 119310502125765) (lf 119310502125765)) (node (lf 8121147479) (lf 7231970447087142141994) (lf 8121147479) (lf 8121147479)) (lf 105564055535660))) (node (node (node (lf 1409359877) (lf 819734300642934800) (lf 1409359877) (lf 1409359877)) (node (lf 11745452199) (lf 138551887888436) (lf 11745452199) (lf 11745452199)) (node (lf 136904298930391) (lf 1004418178241675324) (lf 136904298930391) (lf 136904298930391)) (lf 974943)) (node (node (lf 13892722831) (lf 85765396987932) (lf 13892722831) (lf 13892722831)) (node (lf 66524816023605) (lf 1135017069743407162) (lf 66524816023605) (lf 66524816023605)) (node (lf 1153045214564941984) (lf 7305757406889440149516) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490079)) (node (node (lf 1946378251) (lf 109962840096812) (lf 1946378251) (lf 1946378251)) (node (lf 1564859) (lf 1117010368754810966) (lf 1564859) (lf 1564859)) (node (lf 139104396091621) (lf 118759201898546) (lf 139104396091621) (lf 139104396091621)) (lf 3211625)) (node (node (lf 1564823) (lf 138546787287084) (lf 1564823) (lf 1564823)) (node (lf 1053962173196812426) (lf 9298276029010826690656) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13872528070710259286072) (lf 1098986073566511160) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 864793393975787578))) (node (node (node (lf 11208417415) (lf 837748701165731856) (lf 11208417415) (lf 11208417415)) (node (lf 1974417) (lf 131948912214068) (lf 1974417) (lf 1974417)) (node (lf 121510733373595) (lf 1062968266563772504) (lf 121510733373595) (lf 121510733373595)) (lf 9445859000902036996286)) (node (node (lf 5570207763) (lf 109961632186396) (lf 5570207763) (lf 5570207763)) (node (lf 103916399648923) (lf 113262583201856) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990851) (lf 1098997065730162700) (lf 1990851) (lf 1990851)) (lf 3506487)) (node (node (lf 51129237020685) (lf 1008906378532012076) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 14362001492) (lf 581699) (lf 581699)) (node (lf 16040943791) (lf 12617318460) (lf 16040943791) (lf 16040943791)) (lf 3219847)) (node (node (lf 1581217) (lf 11677368366) (lf 1581217) (lf 1581217)) (node (lf 7584096273) (lf 1062972117002059788) (lf 7584096273) (lf 7584096273)) (node (lf 8389615707) (lf 1098999267974676540) (lf 8389615707) (lf 8389615707)) (lf 1335380))) (node (node (node (lf 11476770955) (lf 1080973871396290576) (lf 11476770955) (lf 11476770955)) (node (lf 33538661834773) (lf 109963377279030) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725987057749) (lf 15838576648) (lf 68725987057749) (lf 68725987057749)) (lf 17249018081)) (node (node (lf 10182981046450943836164) (lf 8043645193033766928412) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723839311931) (lf 1135012667535818816) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911047) (lf 8117396136133673811988) (lf 16040911047) (lf 16040911047)) (lf 3342661)) (node (node (lf 103914654638229) (lf 981890277923356716) (lf 103914654638229) (lf 103914654638229)) (node (lf 1026930679425286276) (lf 136355548954736) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443662515) (lf 120960775323736) (lf 16443662515) (lf 16443662515)) (lf 1008885487811190800)) (node (node (lf 11745419399) (lf 9150593962542034059310) (lf 11745419399) (lf 11745419399)) (node (lf 51132995624981) (lf 12819300408) (lf 51132995624981) (lf 51132995624981)) (node (lf 14020102025499227553852) (lf 1099008065544224850) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 1135043456478969976)))) (node (node (node (node (lf 1204357) (lf 79170474704912) (lf 1204357) (lf 1204357)) (node (lf 33538124898317) (lf 105558753935412) (lf 33538124898317) (lf 33538124898317)) (node (lf 135804116066455) (lf 15839518828) (lf 135804116066455) (lf 135804116066455)) (lf 139104127525053)) (node (node (lf 79174300680324) (lf 1116971880478834704) (lf 79174300680324) (lf 79174300680324)) (node (lf 135801968418983) (lf 9150666024534118629430) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843423) (lf 118756651761676) (lf 1843423) (lf 1843423)) (lf 3293453)) (node (node (lf 14564139159) (lf 8043708243428550230044) (lf 14564139159) (lf 14564139159)) (node (lf 139101174472861) (lf 113263120121934) (lf 139101174472861) (lf 139101174472861)) (node (lf 16846250187) (lf 101166478721066) (lf 16846250187) (lf 16846250187)) (lf 3391835)) (node (node (lf 188431) (lf 16643981356) (lf 188431) (lf 188431)) (node (lf 14497161414) (lf 1135030259721961556) (lf 14497161414) (lf 14497161414)) (node (lf 16712130791) (lf 1099008062859870250) (lf 16712130791) (lf 16712130791)) (lf 138549404860460))) (node (node (node (lf 4630683653) (lf 9664102416) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 14630469684) (lf 16040452263) (lf 16040452263)) (node (lf 16711885015) (lf 107759119622212) (lf 16711885015) (lf 16711885015)) (lf 2105583)) (node (node (lf 13892706439) (lf 10469343260) (lf 13892706439) (lf 13892706439)) (node (lf 1515703) (lf 136351925076026) (lf 1515703) (lf 1515703)) (node (lf 942187) (lf 846753702739410956) (lf 942187) (lf 942187)) (lf 3162411)) (node (node (lf 10537361555) (lf 102258474123308) (lf 10537361555) (lf 10537361555)) (node (lf 11806208975238779568160) (lf 1080987069293920352) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 138554573168874) (lf 16376021042) (lf 138554573168874) (lf 138554573168874)) (lf 3244397)) (node (node (lf 8191210140627507527822) (lf 1008926169741606956) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405532717255) (lf 1826824) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905775325369) (lf 8117540271112959230008) (lf 136905775325369) (lf 136905775325369)) (lf 927847087293972544))) (node (node (node (lf 1188959098322862084) (lf 864770298930003984) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 32439284441139) (lf 1080983764853276724) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956933029675210) (lf 9395339272) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658067553)) (node (node (lf 12013707411) (lf 1134992876326256668) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 123158187999296) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 93468420816916) (lf 7315726437) (lf 7315726437)) (lf 3350935)) (node (node (lf 85837127537679366701088780) (lf 109963645501484) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 16643981396) (lf 1630403) (lf 1630403)) (node (lf 8855513644349823500462) (lf 120959433146436) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539325)) (node (node (lf 319523) (lf 9297978763947629002798) (lf 319523) (lf 319523)) (node (lf 47834460741651) (lf 1004406080929234964) (lf 47834460741651) (lf 47834460741651)) (node (lf 16980599019) (lf 1098993770953326660) (lf 16980599019) (lf 16980599019)) (lf 16643981379))) (node (node (node (lf 11476885643) (lf 9664364560) (lf 11476885643) (lf 11476885643)) (node (lf 11363464596172608782356) (lf 12214501430) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 12839492372788973043740) (lf 134153035546632) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 17248821441)) (node (node (lf 10537312389) (lf 13423050780) (lf 10537312389) (lf 10537312389)) (node (lf 33539064438813) (lf 8265123235300205346880) (lf 33539064438813) (lf 33539064438813)) (node (lf 15503777959) (lf 7748515297854340235284) (lf 15503777959) (lf 15503777959)) (lf 3342663)) (node (node (lf 121508719763613) (lf 1135012667535654956) (lf 121508719763613) (lf 121508719763613)) (node (lf 12027736550504384708614) (lf 1080977167783460942) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846315699) (lf 129757136912476) (lf 16846315699) (lf 16846315699)) (lf 819744752848519196)) (node (node (lf 15503515783) (lf 864791188308672564) (lf 15503515783) (lf 15503515783)) (node (lf 48933972254741) (lf 13154902084) (lf 48933972254741) (lf 48933972254741)) (node (lf 14020102025498287898684) (lf 134156257165416) (lf 14020102025498287898684) (lf 14020102025498287898684)) (lf 900805697044971536)))) (node (node (node (node (lf 1335431) (lf 1134986279256424464) (lf 1335431) (lf 1335431)) (node (lf 1351112876580225036) (lf 1080969471201902644) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 9076798002144061472918) (lf 860290894329774122) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445872513899808129212)) (node (node (lf 1171471) (lf 8265123208911926280208) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 864793388674187322) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 16375709708) (lf 1843297) (lf 1843297)) (lf 3326229)) (node (node (lf 14564139169) (lf 1008892084881096732) (lf 14564139169) (lf 14564139169)) (node (lf 1135012671898730652) (lf 1117005970708299854) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1941613) (lf 118758665027626) (lf 1941613) (lf 1941613)) (lf 3375457)) (node (node (lf 1319055) (lf 1080977167783411756) (lf 1319055) (lf 1319055)) (node (lf 12175328513094792527882) (lf 9150593984532266614870) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880247) (lf 7453331383668640809016) (lf 16577880247) (lf 16577880247)) (lf 13422198819))) (node (node (node (lf 107762072780933) (lf 7084369458605781860368) (lf 107762072780933) (lf 107762072780933)) (node (lf 8781505959233624260750) (lf 16912449588) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711885001) (lf 134155385487430) (lf 16711885001) (lf 16711885001)) (lf 2056431)) (node (node (lf 1140957193) (lf 1008892084880769052) (lf 1140957193) (lf 1140957193)) (node (lf 16711688377) (lf 927851487286640704) (lf 16711688377) (lf 16711688377)) (node (lf 1990885) (lf 1098987170125365260) (lf 1990885) (lf 1990885)) (lf 3359023)) (node (node (lf 12550627475) (lf 5637570604) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705568800) (lf 1135039060915486832) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584211023) (lf 120958627840056) (lf 7584211023) (lf 7584211023)) (lf 3482023)) (node (node (lf 4362346513) (lf 1080987063388209196) (lf 4362346513) (lf 4362346513)) (node (lf 1071978770998051014) (lf 122610311200776) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 141303956054201) (lf 7969876248729490063420) (lf 141303956054201) (lf 141303956054201)) (lf 1135012670153392192))) (node (node (node (lf 145136608681990) (lf 8855301925681393827856) (lf 145136608681990) (lf 145136608681990)) (node (lf 133603213598867) (lf 7084387493895012302902) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956382669815962) (lf 9932275720) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658034753)) (node (node (lf 12013756563) (lf 7084387479601361141788) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 927847081992372288) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906676933) (lf 107762072190996) (lf 15906676933) (lf 15906676933)) (lf 3473729)) (node (node (lf 85837127663781805736230924) (lf 1008908577555300396) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1459221260487139394) (lf 136353804124246) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 17248952557) (lf 115462009143366) (lf 17248952557) (lf 17248952557)) (lf 3473791)) (node (node (lf 1400995) (lf 13423198254) (lf 1400995) (lf 1400995)) (node (lf 981902380672499858) (lf 1062930883168428052) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315707) (lf 1099008064604700740) (lf 16846315707) (lf 16846315707)) (lf 1080977171206242382))) (node (node (node (lf 1155085) (lf 136349106503696) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 927841584434233398) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103322218653) (lf 134155183292424) (lf 139103322218653) (lf 139103322218653)) (lf 3195139)) (node (node (lf 5838921751) (lf 1008916278163537948) (lf 5838921751) (lf 5838921751)) (node (lf 35738221977629) (lf 9150593972437638709312) (lf 35738221977629) (lf 35738221977629)) (node (lf 1621361844068098150) (lf 945837292588253204) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3178833)) (node (node (lf 121508719730829) (lf 117661166649388) (lf 121508719730829) (lf 121508719730829)) (node (lf 127008023060679) (lf 8855446074954330406990) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104933028069) (lf 16376496236) (lf 139104933028069) (lf 139104933028069)) (lf 981874339434151964)) (node (node (lf 1400875) (lf 1008906378532012084) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 13556768842) (lf 1761367) (lf 1761367)) (lf 139105067180253) (lf 8043483056850111528976)))) (node (node (node (node (lf 1597587) (lf 95667175669776) (lf 1597587) (lf 1597587)) (node (lf 11142328850567594852390) (lf 13422460980) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 66526426882133) (lf 1004406082942500914) (lf 66526426882133) (lf 66526426882133)) (lf 1056879)) (node (node (lf 5301985295) (lf 9298167898639304491024) (lf 5301985295) (lf 5301985295)) (node (lf 1515577) (lf 13423296570) (lf 1515577) (lf 1515577)) (node (lf 123709890961569) (lf 1098971776962347020) (lf 123709890961569) (lf 123709890961569)) (lf 3522845)) (node (node (lf 118759605059732) (lf 8855419025868775440412) (lf 118759605059732) (lf 118759605059732)) (node (lf 516155) (lf 136352864600148) (lf 516155) (lf 516155)) (node (lf 13429788193594314408036) (lf 16375955498) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3514795)) (node (node (lf 1269903) (lf 119852807913516) (lf 1269903) (lf 1269903)) (node (lf 129206509461643) (lf 9298239996915272777818) (lf 129206509461643) (lf 129206509461643)) (node (lf 9150697582724241866934) (lf 8707709980683172020280) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 138549404860468))) (node (node (node (lf 2617368583) (lf 7896026197850478526480) (lf 2617368583) (lf 2617368583)) (node (lf 12953444497) (lf 1135020364117164084) (lf 12953444497) (lf 12953444497)) (node (lf 121510733439179) (lf 115455701016658) (lf 121510733439179) (lf 121510733439179)) (lf 2023647)) (node (node (lf 10805715085) (lf 95667980976156) (lf 10805715085) (lf 10805715085)) (node (lf 94902964506261946789871642) (lf 1008916280579457088) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990887) (lf 8707809035685718540300) (lf 1990887) (lf 1990887)) (lf 3375413)) (node (node (lf 14698373275) (lf 837769590141796396) (lf 14698373275) (lf 14698373275)) (node (lf 17248559293) (lf 123159127523406) (lf 17248559293) (lf 17248559293)) (node (lf 16175194343) (lf 107764756545596) (lf 16175194343) (lf 16175194343)) (lf 3449251)) (node (node (lf 10805813393) (lf 1135039055815114796) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092016033906830) (lf 14966423564) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1121531563521802424) (lf 7969939299124273365052) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 13423108180))) (node (node (node (lf 5033271307) (lf 927851484065415184) (lf 5033271307) (lf 5033271307)) (node (lf 1089973376418857106) (lf 864791189650931766) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332555816989) (lf 12616957960) (lf 53332555816989) (lf 53332555816989)) (lf 17249050865)) (node (node (lf 1220629) (lf 900825489059872796) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 981890277923520576) (lf 1548349) (lf 1548349)) (node (lf 7047274567) (lf 9932963860) (lf 7047274567) (lf 7047274567)) (lf 3178821)) (node (node (lf 103914386186381) (lf 12885426220) (lf 103914386186381) (lf 103914386186381)) (node (lf 125907571875973) (lf 138553095848026) (lf 125907571875973) (lf 125907571875973)) (node (lf 7718199347) (lf 16376217674) (lf 7718199347) (lf 7718199347)) (lf 864780748316999696)) (node (node (lf 10847144912193109418018) (lf 123156980039726) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 51133264076883) (lf 12819185706) (lf 51133264076883) (lf 51133264076883)) (node (lf 9298289549712696230074) (lf 1098997070427783250) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1080987063388209187))) (node (node (node (lf 24740957888517) (lf 8043708236831480463376) (lf 24740957888517) (lf 24740957888517)) (node (lf 93696104730989123407855654) (lf 963870381587464246) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1135030266232520860) (lf 1098959682334261260) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3178761)) (node (node (lf 1761431) (lf 113260167282716) (lf 1761431) (lf 1761431)) (node (lf 68723839311901) (lf 13826064462) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315742763) (lf 1098997066267033620) (lf 7315742763) (lf 7315742763)) (lf 3391829)) (node (node (lf 8117414157133615939724) (lf 136352864600108) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7896134315035445444742) (lf 9298276019115222040654) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136355885498596) (lf 1098993768940060710) (lf 136355885498596) (lf 136355885498596)) (lf 1134996726765027356)) (node (node (lf 129205167055019) (lf 109963645501492) (lf 129205167055019) (lf 129205167055019)) (node (lf 103367511432038389123694614) (lf 14497079384) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 141304224719069) (lf 9297861653864642740240))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 109960826814480) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053937981793255562) (lf 1135009369000722484) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 119311441649815) (lf 852063) (lf 119311441649815) (lf 119311441649815)) (lf 139104664527069)) (node (node (lf 86321394720901) (lf 981863889644453904) (lf 86321394720901) (lf 86321394720901)) (node (lf 135802102669491) (lf 9150548930943806783542) (lf 135802102669491) (lf 135802102669491)) (node (lf 778331) (lf 107761535320076) (lf 778331) (lf 778331)) (lf 3326217)) (node (node (lf 14429905047) (lf 131951865233436) (lf 14429905047) (lf 14429905047)) (node (lf 106115557187741) (lf 16107765872) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906726059) (lf 11140923430) (lf 15906726059) (lf 15906726059)) (lf 3408215)) (node (node (lf 270351) (lf 14630469676) (lf 270351) (lf 270351)) (node (lf 118760746303684) (lf 1117012562409111636) (lf 118760746303684) (lf 118760746303684)) (node (lf 8121147447) (lf 8707709972986590625834) (lf 8121147447) (lf 8121147447)) (lf 1335340))) (node (node (node (lf 4630585349) (lf 837748699420852240) (lf 4630585349) (lf 4630585349)) (node (lf 11745452175) (lf 13825065012) (lf 11745452175) (lf 11745452175)) (node (lf 15101272279) (lf 990896933999181884) (lf 15101272279) (lf 15101272279)) (lf 115457138689183988937637950)) (node (node (lf 11745222795) (lf 837755296490553372) (lf 11745222795) (lf 11745222795)) (node (lf 12953526455) (lf 12482936890) (lf 12953526455) (lf 12953526455)) (node (lf 1153045214564909216) (lf 7748479264659274694668) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3162407)) (node (node (lf 3959660571) (lf 1008901980485435436) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 1135024767264325718) (lf 1564855) (lf 1564855)) (node (lf 1135039063399416036) (lf 120958225186866) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3309929)) (node (node (lf 1826967) (lf 1008923970718318636) (lf 1826967) (lf 1826967)) (node (lf 8634058124478159274122) (lf 122604941836296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 113643749955258445145505848) (lf 1098987173078155320) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 12483584058))) (node (node (node (lf 13355901063) (lf 900825488254566416) (lf 13355901063) (lf 13355901063)) (node (lf 16174817425) (lf 138546787287092) (lf 16174817425) (lf 16174817425)) (node (lf 138003407855819) (lf 134155385634904) (lf 138003407855819) (lf 138003407855819)) (lf 2105473)) (node (node (lf 5570453523) (lf 10469408796) (lf 5570453523) (lf 5570453523)) (node (lf 138001394393267) (lf 12885590080) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990819) (lf 1098999264753451020) (lf 1990819) (lf 1990819)) (lf 3522871)) (node (node (lf 51131384569877) (lf 1080963973643681836) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 14630469716) (lf 614467) (lf 614467)) (node (lf 16040911055) (lf 129754989428796) (lf 16040911055) (lf 16040911055)) (lf 3375485)) (node (node (lf 1843361) (lf 1008901980485484590) (lf 1843361) (lf 1843361)) (node (lf 184725470445646) (lf 134155385012236) (lf 184725470445646) (lf 184725470445646)) (node (lf 8389615675) (lf 134153035907132) (lf 8389615675) (lf 8389615675)) (lf 15033720928))) (node (node (node (lf 13624254603) (lf 1117002668415320080) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286613) (lf 1008916279908368438) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555767837) (lf 1998856) (lf 53332555767837) (lf 53332555767837)) (lf 17249018049)) (node (node (lf 10182981059645083369476) (lf 8265006121918684200988) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 33539064504365) (lf 8265105220901695832128) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040911015) (lf 1098979474080727060) (lf 16040911015) (lf 16040911015)) (lf 3162439)) (node (node (lf 121506840682645) (lf 1008911876090232876) (lf 121506840682645) (lf 121506840682645)) (node (lf 125357547602052) (lf 138554572243056) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577880275) (lf 129756868477016) (lf 16577880275) (lf 16577880275)) (lf 1134996725959720976)) (node (node (lf 15503581351) (lf 9150666020136072118318) (lf 15503581351) (lf 15503581351)) (node (lf 46734814781461) (lf 14966784056) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020102025499227422780) (lf 1098999269853724760) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 6420169578360718196752)))) (node (node (node (node (lf 1335429) (lf 1008885487811002384) (lf 1335429) (lf 1335429)) (node (lf 59927477723179) (lf 963875879145439284) (lf 59927477723179) (lf 59927477723179)) (node (lf 9076798002144061571270) (lf 1999039) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445872513900345131228)) (node (node (lf 85771571798154) (lf 1134986279256752144) (lf 85771571798154) (lf 85771571798154)) (node (lf 135801968418967) (lf 9298276005921082507318) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827035) (lf 120955675049996) (lf 1827035) (lf 1827035)) (lf 3326221)) (node (node (lf 12416458901) (lf 8265069172313467502620) (lf 12416458901) (lf 12416458901)) (node (lf 105565801365660) (lf 963883583377424462) (lf 105565801365660) (lf 105565801365660)) (node (lf 16846250155) (lf 103365502009386) (lf 16846250155) (lf 16846250155)) (lf 3244381)) (node (node (lf 86441664369572614215221262) (lf 16912449580) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14497161412) (lf 1135039055815114836) (lf 14497161412) (lf 14497161412)) (node (lf 16712130775) (lf 6936804531906789441586) (lf 16712130775) (lf 16712130775)) (lf 11678277678))) (node (node (node (lf 10000375941) (lf 79170474770448) (lf 10000375941) (lf 10000375941)) (node (lf 16040452239) (lf 15033172020) (lf 16040452239) (lf 16040452239)) (node (lf 136904298930377) (lf 1062957271447494724) (lf 136904298930377) (lf 136904298930377)) (lf 2105567)) (node (node (lf 13892968591) (lf 85767544471580) (lf 13892968591) (lf 13892968591)) (node (lf 16711622839) (lf 138550948364346) (lf 16711622839) (lf 16711622839)) (node (lf 106994141370981130044981282) (lf 8707709956493916209164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375405)) (node (node (lf 10537361547) (lf 105557411659820) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601592) (lf 1117015866312949856) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 138554371817700) (lf 103366441533496) (lf 138554371817700) (lf 138554371817700)) (lf 3309933)) (node (node (lf 2214830097) (lf 1080983764853276716) (lf 2214830097) (lf 2214830097)) (node (lf 113813078204559) (lf 122607894986760) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303956283609) (lf 1098997068682952760) (lf 141303956283609) (lf 141303956283609)) (lf 981890282822516800))) (node (node (node (lf 1188959098322862084) (lf 7896071233846752313360) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102816619585683) (lf 1135026961187029044) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191345281055680184474) (lf 846753699786227720) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658067521)) (node (node (lf 14161191059) (lf 900819991501651996) (lf 14161191059) (lf 14161191059)) (node (lf 138001260109979) (lf 131954281152576) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258181) (lf 97866467393556) (lf 7047258181) (lf 7047258181)) (lf 3375425)) (node (node (lf 85837127663781805736280084) (lf 12482723884) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 16912449620) (lf 1663171) (lf 1663171)) (node (lf 1974385) (lf 13154189380) (lf 1974385) (lf 1974385)) (lf 3359103)) (node (node (lf 352291) (lf 8855274920576303972398) (lf 352291) (lf 352291)) (node (lf 102158438020455122562727954) (lf 1004413777510744084) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980599003) (lf 1098997069488259140) (lf 16980599003) (lf 16980599003)) (lf 16644595832))) (node (node (node (lf 13624369291) (lf 117657408552976) (lf 13624369291) (lf 13624369291)) (node (lf 1387141674337476628) (lf 119858981978166) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 139103322218715) (lf 134153706717192) (lf 139103322218715) (lf 139103322218715)) (lf 9482761497348356702400)) (node (node (lf 85771907383428) (lf 927851484870721564) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723570860077) (lf 8855419045659984740416) (lf 68723570860077) (lf 68723570860077)) (node (lf 1108016365720617126) (lf 8117450179329202356244) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3162443)) (node (node (lf 103914386137229) (lf 1638444) (lf 103914386137229) (lf 103914386137229)) (node (lf 118211393167559) (lf 1117005965339295822) (lf 118211393167559) (lf 118211393167559)) (node (lf 16309182643) (lf 16376365148) (lf 16309182643) (lf 16309182643)) (lf 837759151358033948)) (node (node (lf 8486322024707295297670) (lf 109963377033268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132995510293) (lf 14966882372) (lf 51132995510293) (lf 51132995510293)) (lf 139105067245805) (lf 85771570872336)))) (node (node (node (node (lf 1204363) (lf 783705503489703952) (lf 1204363) (lf 1204363)) (node (lf 11068532865973856059404) (lf 1135012667535654964) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 9076798001593970114710) (lf 1004406082405629994) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9335178535360133824700)) (node (node (lf 1140973575) (lf 9298140877041540218896) (lf 1140973575) (lf 1140973575)) (node (lf 9076653869361651925142) (lf 8043645209526441345082) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321753) (lf 6936723446222775697420) (lf 6510321753) (lf 6510321753)) (lf 3391773)) (node (node (lf 101165808402580) (lf 1080949679992766492) (lf 101165808402580) (lf 101165808402580)) (node (lf 138551150198940) (lf 117661166649428) (lf 138551150198940) (lf 138551150198940)) (node (lf 62129722712109) (lf 120957688315946) (lf 62129722712109) (lf 62129722712109)) (lf 3408225)) (node (node (lf 1564833) (lf 1117005965339246636) (lf 1564833) (lf 1564833)) (node (lf 12175328519691862294538) (lf 9298167937122211463254) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577781975) (lf 7748479288848530505784) (lf 16577781975) (lf 16577781975)) (lf 1335348))) (node (node (node (lf 1543577607) (lf 900819990696345616) (lf 1543577607) (lf 1543577607)) (node (lf 1581231) (lf 113255335444532) (lf 1581231) (lf 1581231)) (node (lf 1117015867454570696) (lf 1004418179181199434) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 2056415)) (node (node (lf 2214731785) (lf 1080949679992438812) (lf 2214731785) (lf 2214731785)) (node (lf 16711688377) (lf 109964048367680) (lf 16711688377) (lf 16711688377)) (node (lf 1876163) (lf 909804097522712588) (lf 1876163) (lf 1876163)) (lf 3408175)) (node (node (lf 14698111123) (lf 123151745187884) (lf 14698111123) (lf 14698111123)) (node (lf 12953559225) (lf 1135043458961997944) (lf 12953559225) (lf 12953559225)) (node (lf 7584210991) (lf 12348883000) (lf 7584210991) (lf 7584210991)) (lf 3252619)) (node (node (lf 6509830161) (lf 1117015860944044076) (lf 6509830161) (lf 6509830161)) (node (lf 999912930287337614) (lf 129757338238984) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1153058410315284696) (lf 8117450201319434911804) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 1638563))) (node (node (node (lf 145136608681988) (lf 9150449830861283524624) (lf 145136608681988) (lf 145136608681988)) (node (lf 837769598262853778) (lf 837769591886659638) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1810525) (lf 11140382728) (lf 1810525) (lf 1810525)) (lf 8657969217)) (node (node (lf 14161240211) (lf 900822190524940316) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 8265069192104676802624) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443547845) (lf 115458653700116) (lf 16443547845) (lf 16443547845)) (lf 3506497)) (node (node (lf 86322065875085) (lf 1080966172666970156) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459221259480481796) (lf 123159932829786) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 140753663541484) (lf 129755660517446) (lf 140753663541484) (lf 140753663541484)) (lf 3539327)) (node (node (lf 1466531) (lf 113261375242286) (lf 1466531) (lf 1466531)) (node (lf 1089988771729391762) (lf 134155385077780) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846250203) (lf 8707809067571555745862) (lf 16846250203) (lf 16846250203)) (lf 1008926174237950042))) (node (node (node (lf 24740152582155) (lf 138548129792016) (lf 24740152582155) (lf 24740152582155)) (node (lf 65424633258023) (lf 7896134305132256542774) (lf 65424633258023) (lf 65424633258023)) (node (lf 138553499295962) (lf 134156257165320) (lf 138553499295962) (lf 138553499295962)) (lf 3219847)) (node (node (lf 1237139) (lf 1080973872201596956) (lf 1237139) (lf 1237139)) (node (lf 68723839311925) (lf 9298167925027583557696) (lf 68723839311925) (lf 68723839311925)) (node (lf 1621361844068098148) (lf 8707809040083765051412) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3211601)) (node (node (lf 6936696433977169445004) (lf 119860189937708) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127008023109831) (lf 9150593980134220103758) (lf 127008023109831) (lf 127008023109831)) (node (lf 1135043461982863588) (lf 6936741474914936373286) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1008895937198424092)) (node (node (lf 32438747504683) (lf 1080963973643681844) (lf 32438747504683) (lf 32438747504683)) (node (lf 48934106587207) (lf 14966931530) (lf 48934106587207) (lf 48934106587207)) (lf 139105067180221) (lf 8264843985735028801552)))) (node (node (node (node (lf 7158066364012550996100) (lf 8043564121643404345360) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328850567594852366) (lf 117661166649396) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 66526963769431) (lf 1004410481391730744) (lf 66526963769431) (lf 66526963769431)) (lf 1007735)) (node (node (lf 9731956875) (lf 9150666003643397701648) (lf 9731956875) (lf 9731956875)) (node (lf 35737953558581) (lf 109963645714490) (lf 35737953558581) (lf 35737953558581)) (node (lf 1153045214564942040) (lf 6936777489418304241676) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3359007)) (node (node (lf 118759605141654) (lf 8855446047466539712540) (lf 118759605141654) (lf 118759605141654)) (node (lf 516151) (lf 138551887888468) (lf 516151) (lf 516151)) (node (lf 13429734148749317144620) (lf 101167015591986) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3539297)) (node (node (lf 1564827) (lf 123151745450028) (lf 1564827) (lf 1564827)) (node (lf 1053962173398212802) (lf 9298276025712291807322) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2039929) (lf 1098981675519934520) (lf 2039929) (lf 2039929)) (lf 864791194952532022))) (node (node (node (lf 4765048839) (lf 8264961079325340647440) (lf 4765048839) (lf 4765048839)) (node (lf 16174669969) (lf 117653516222516) (lf 16174669969) (lf 16174669969)) (node (lf 138003542139091) (lf 1062964968028889170) (lf 138003542139091) (lf 138003542139091)) (lf 2023615)) (node (node (lf 87970662170764) (lf 8855220867485170778140) (lf 87970662170764) (lf 87970662170764)) (node (lf 94905178124558541550665754) (lf 1080973874617516096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892515) (lf 1098993767195230220) (lf 1892515) (lf 1892515)) (lf 3424565)) (node (node (lf 8043618171440365453450) (lf 864791188308672556) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17248559289) (lf 131955220676686) (lf 17248559289) (lf 17248559289)) (node (lf 16175194319) (lf 108864268189756) (lf 16175194319) (lf 16175194319)) (lf 3506553)) (node (node (lf 12953329821) (lf 837765192095268910) (lf 12953329821) (lf 12953329821)) (node (lf 7584096335) (lf 1004406080392364044) (lf 7584096335) (lf 7584096335)) (node (lf 1153058410315055288) (lf 8117513251714218213436) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 123158725419104))) (node (node (node (lf 5033517067) (lf 109960827142160) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 8265006136212335362102) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605909) (lf 13153894408) (lf 68725718605909) (lf 68725718605909)) (lf 17249050849)) (node (node (lf 46731190509573) (lf 105563585773596) (lf 46731190509573) (lf 46731190509573)) (node (lf 35738222026805) (lf 1008911876090396736) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047274535) (lf 129752305074196) (lf 7047274535) (lf 7047274535)) (lf 3195205)) (node (node (lf 121506572230797) (lf 927847081589604396) (lf 121506572230797) (lf 121506572230797)) (node (lf 125357748953282) (lf 131956428636256) (lf 125357748953282) (lf 125357748953282)) (node (lf 16577896691) (lf 120960372670546) (lf 16577896691) (lf 16577896691)) (lf 109962102702096)) (node (node (lf 10847144907794593103878) (lf 136351119769646) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933972369477) (lf 14966669354) (lf 48933972369477) (lf 48933972369477)) (node (lf 2072701) (lf 1098999269451071570) (lf 2072701) (lf 2072701)) (lf 1080987066810892384))) (node (node (node (lf 9887580933094851559428) (lf 8265069165716397735952) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 93696104730989123407855638) (lf 1008906378532257846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553297944732) (lf 91268860657676) (lf 138553297944732) (lf 138553297944732)) (lf 3211529)) (node (node (lf 12282159251) (lf 10469670940) (lf 12282159251) (lf 12282159251)) (node (lf 33538661785629) (lf 1638484) (lf 33538661785629) (lf 33538661785629)) (node (lf 7181262891) (lf 1098999265290321940) (lf 7181262891) (lf 7181262891)) (lf 3424597)) (node (node (lf 8117414155484147122316) (lf 138551887888428) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8486430125394151096454) (lf 981902372551442516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 138554908754148) (lf 1098999266498281510) (lf 138554908754148) (lf 138554908754148)) (lf 10939170860)) (node (node (lf 129204361715851) (lf 12482723892) (lf 129204361715851) (lf 129204361715851)) (node (lf 119311441748167) (lf 14967046232) (lf 119311441748167) (lf 119311441748167)) (lf 141304224719037) (lf 783705503087034384))))))
set_option maxRecDepth 524288 in
private def p26887 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe7e1a7839e8b03075c2c043b789260eda1dac49307690eee24983ba852b0c9c14a4299864e0a6214dc32705350f4e1a883d285b70c9416d42d5864a0b52169c32505a507be0e981ee84130754104495580d2255212bc1d704ad096e0eb825a87b70d441ed43d586a20f521c0c34d0701105e2488416882b124420a44138922104a149c32705250a5e193829684bf075c12f425983ae096212ec1d704b9082e0ea820a87070d341c1437f869a0dfa1bdc34d06f50df61a6837c87470d3c1d143a5869e0e921ecc35107b1103e248840e88231244208434186460d02251c48d09451156247845488a3123c228444f891e113a229c48f08a5380e1a78e0289431234250449f891a127a252c48d09493bc61a68ef09ddb0ac47764ec586a23b12759c1d51d6538c62488e309c9f075c7274e39864e38e2781c0331c2d1a86350818e9e0311947684eff82b206b2385c71d0e151b0e39e86c29dfb01040d64efb826205da77cc22700d2081a77bc4eb0b710d9e26a83669deb148c29284c89de704ec7164ef1809213b41c14eef8156029c00f435986860d62776c3270b2203ec14b4eeb890a196424c4ee98b9e11cc30943d786a20f5a773c2f91dcb119c768469d8db61a72768c1b91da110ee09585c9079610ea771c1c3022d352e2e882d499af335c6a58cd507ca3532770c491091a10da76fc53d0a76132276ec32701f60a4a76dc12d003d3b6638c873b8e7a1cea76bc4850366119c24c4ed5844a081274accf11b9e0f846e64d7d99fe37441f38dde9af718ac319860e81cf0d0c01680e71d2a0d621ebc56f07ad338e6718d7d07ce35ea1ebc0d907ad3b4e230846717353b4624286590932396c1994e2b805e38aa767c48d0862071c32f84a285af0c9416b4ecd8322066c08b4ecb9d823b260dd819b02f53b1e06783d89d8b123c24883d29d8713ac27386449d8306ec08b4ebf86a2033c1eb4ebd8ba20b5a66bcebd19ae0f8c66d4ebd87de0f9c6af4e538cba394a75dc66106813ae61a883d68e43137401d84f30d0b014c33dc7270ab71c4c34244e1996a0eac65c44af8132088213bc4e10ab609dc25781e10cf61c8216cc32505b13ade19285d105b13ad6098817c9d67144403882089d5b19242f346898d123ab2758c4cf09e53abe2a4854509913ab60e7805b03f1129e33484a69d57216c476807b12dd3aa644d807b12413a9e26783588d131ab43444ea58c6618a42df4ea396b22d9c22d8b5e9d4303f42094e9f864a15842b282da9d3b06440cd811886b713441ad4e9b8322066c08f4e9989a618242bc4e978c1615ea74ac6e50d2b1b3434a4e93897612f42ee4e9181c2053a747c42109313a36191866d03960d02745c66d09493a2633086149d0f193c1984e4780b6391a742ce630cb61912740c66d1d013a0e4c4851b16c53a0624681cb094d39fe0e18121814a02fa08ec11d0326048273ec0d907b509fe18f827e9cf7009c1ab804f1cf319fc36f4e598636396273bc02706ad39d61a68043015e0e0a129c01f01fe094c14b4e7380ce0e82738c133025e0e82298c4910a62007c09681ac9cdf0f141df886a9cdb1b3c35ac7510d6939ae0cb81a9017d39a638b86978e961a5a733c1c51ccb03f408f4e638b9a172c26440938a121532047c08f0016024a730c0670745397e2e784730c290ee624980af0771397603383a49cb71b5c38dc71d0e3539660dc83349caf00bc064801e9cab03ec0e282a9023d394e29d86449ca3123c19285db0c890d8e01983629c9f15bc06c825a8303157c264858d0af905fe0bf8191030119fe3a2867e9c9b00bc0b780ee9c9700ec02945c18ba219122dec5c10c5616f2724c65d0c1d391e01180b50101391627e82110a3d390e0e2811a9c8302240ab8163035914861ab85211c7f1b84396c7370e5938f62a884f09c77070c08f4e398b36041c14b46ef8dde1d0c36e4e378aa2147a71ac4c5096a0d9a719c56d0bb60972718c59b020e104a717c1b3031e126434f87510e291a4e39986929c5b173c2284e2b80ca0222714c48d094d38961a78e249c4f043c08481ac9c4b144403883a29c47176416a4e1b80ca089410340c9819603240d646a79c361a9a1dcc54b07713886249854b077918661078d1686c30d2c1b046178c2e18a430c4e0983ae382270fc49307711aae70781ac8cf719ec35546eb8d521c4c3754e1d8e861bba373c34b06cd19ce33986e69c371d0c3914e178696385a356c7430d59386600b80ee8dd31ba4378472581fa06b233bc6770e491ba633b86e886cb0d2c1b24e1789ae0d9a70ac0cd01dd384e3a186a69c23033c07745318202041400f452d8a6212cc29640ff820603fc00f4e0f81f203dc00f49658b9e04cc228433386360cca2c0c0cd04b515ee2c084b50af525560e982310405254e4b282f305be254c4aa845912a125967078e1105ce259422c89669c232a6422c8a969c1f2584706c2e71529382e4468889083e2212704c0cd0aca096a703c193033605f2702c1bb01f6047a701c12f02660e92700c195033a05f26ffc1d3097a09440f74dfd9a9234ec1308d2c9b3b18c4314813105ad366e6cd85511b3937ee58283c510b537e60208045035937de15680fb023937d601883669be700bc0774cf387be0fa46794df19be237cc0118c789be731546f8c025005231326f7c1b90661) (q (ReplayFast.packedGroup 6 0xf47d842bd83c608d20e6c0f50b123cd4369403d96ca06f460a8fc70926029411c82411f1a3ed404380850f9a1f3c4ef8ad10f962634584853703723e0c77486d5155a145c28c81f705c23ee47438b5b0da61b3c4b281330e121ad436483c9043a07e401e818b031a0af40e68fc90776190c3554fc986d20dbc1fe8b549f07081c2a18f829f8f3c3c5b08b65077e2d025b2cc1516c93f162a580af07753e5e07a8f969f873e746fe4fc184923efe0df830d05663aea7dec2c11f6e0cca7ddc1b91f7307dc17085c902563a1c1608fb78d961b427aac0650d651b5603a824116ca2ab44ef8ad10d5e2632359c507040d1abe29b82e103ee085c35786b30d6a1b540fc81871d1530561228c149dd30c2c7aa4def83723a1a60ac8751f6a090c11d865d036e0f047db85150a46154c4ef8b4115a2263404c8def155a08140fb861d05c201d405a8e870d9e1ad436481f90c420b040958b5b182a18246344c1588e6173c2498965182a3ba40bf8e010c8a158c75f840b077537be2e8830b1bdd3ede7da83c10cba1d545a04fb59e1e2d826f7c1311d6e3eac6f782068c3b07dc17082170d5e1acc35a86d503f218741994fb19f6221d27d9c1311d793ec65b083c516c9210614f88409f5f15942be4fad825211847484fab833a3be416c4fa981ea16240c786c504fd3e867d0813704ad3e9e269857883c300e40f04fa19c9e3e8412c4fa58a1e08227d1c6330b2a166c75f84509f4315b42284f9f8c6638cc14b46c781ea1b1a7cec0cd04ad3e6e08384149f33126471785e68d8f122418e8589049a09fc363874e9f2f162413f4f9581fa1d4a7c9c31d0d9219e415f80f104960a5a7c8c19d08a51a3e34786e49f1f19dc36f4f8d837a04827c5c6390c293e260e08f409f0f00c41b34f859c5e12627c1c5111c3d3e0627483809eff19a47294f7d86e60eda7bdc4311d013de632f8e529eef12cc260857c9e3f081c10185111e3d3dd62e182d89ee709142964f71837605ea7b7c37307753db60fa82d89ed718547b4c6350aad3d9e32f8f309ecb0ccc0a88f638d361b5a7b0c0fd082d3d7e2b4859c8a63021c2984f5d825a04bc00f4f5b8ac63afa7acc28b04b53d5e1598e8c9eab04c475b4f5389ae15f27a8c62b0c661852398c68f0e613d3e2c986449e9b15a43224f4b8a7207e27a4c02b01053d1e287820a9e8b176416c4f438b9e11bc30a4f1185fa3c427a0c66909493cfe28382048e4b12443924f3d8c9e3cee1998f398bd23cde39986d09e3703b478d4f358e120fea799c4271cc93c3e32f8f0e9e63071c2524f2f80620d82796c1a3022d3cae2ed84549e5312042294f278b1203d41fd4f2581f60a5a791c00d04b53c86017808a84ab175409a825505b53c7e09e84528d431a5c3504f1d8d3a1d3278dc0eb003d3c660ca81a302313c5e07d82989e2b13541af4f138d220cca788c64f06653c3e0e0847509493c3609984529e1713b41c04f09833a02fa76ac1c909493a9e09e85db08a53a3e1b783bb0c761052745c65706651a4634886d684330ccc10c86b30da93a1e32c83329cd339a40a84e7b81ba046273bc0670121394e0e384311c5119c633886dc9c8f14e41104e418346047a717c7330e2d386e0348def80e2387a3abc53f07751d5629f85568ea70dbc20a47518c9a11a424c474b81b215bc12e47498012004c0774745805e3902129c32704a514862428e2e84ef0d0c29041cd839a09da3a1c3431cf51cf63298e8e8877121c21d4737804e3a9a2e6c5cd1ca51cd60e98ed4895f0c84257471d891a3a2a389c31b1d0d0d6e1a1835a8e030d0c73b43958422391a19ac1d51c35087e18d833483f30c8410f41cf839e07e21b6c34506d90a0618f828083c307340f041dd839a07720efc1cd03bd08861908220868f0d1c1ca427d863e09f213dc31f04f5088e1908222843b0c8410e46db863637ba198c31b06610cbe18d832e865b0c6c196435786860d5a1aac34306a90dae1a2836a8db31b6c36c46c78db61b1a35dc6db0d75063e38e818e8d9b1c74380469b8e3a1a6a348c71d0d211a3e366868e8d0f1b3434340078e26001a346c7130d191ae639a86b88d671cd435946ff8e7a1bfa35fc73d0d7d1c2639e87088e671d2c3a4470d8e961c3237ec74b0df91b2e3a586ca8d631d2c35846a38ea21a8a33cc7510cf11c163a887048d931d4436446c18ea21b02388c7330e211c3e39b870e8d171cdc34546f78e8a1bda338c7430ce11be63a186f88c4f1d54313474f8eae189a352c7530c4d1a8e3a78626831f1a940c7469f8d46063a33cc69f031d001e33c80068ceb19d400346718ce2001a783c0330dcd0af618e82bc857f0c7415f42c1863a0b021fcc48907f10ff624483fc87f712241fd4393868e0e4a1cbc347072d0e461a38390879f0d241e74499890a1262679c3ed19e53be60ea8ef886cf0d2c1b34ef3891e3bca775c1b91dd5352e1928d4a9c5b123c71644a7891a129a75dc3231d7537d61a58df49d4312447504ebd864a3af2763c3511d8d396632c8e589ce30d3c7384e73869e39ca73ec56f1cf939761a78e5c9c67075c7194e61869e3982782c0311c690d8e1a583629c470c94711496588e6259211ac32904690ef624983bc84070754101420783aa081a102c1d504091136247844c86bf0d2c1af43a7869e0e9a1d0c34f0741) (ReplayFast.packedGroup 6 0x158c762503b82ee11e281cc0cf07a939f61a88e7ca06f123c24990358a0a0e7a819c48d091e183423b50318c9a17b279dc5db027a0b62785c64f0b8a3cea63dc0491e151cf624284650e7a3b642d248ef98f623ba817c6630b7d170632e85c0a05b0ab414c502b9f1e13c2784c1911e11077e01f81de872f01741cb50218982082280dc6630b6e400631d855686bb0f2422b835c8d53173c226435d889a10e45a343498a0e14ba0e8c5070a5501de28283a2809b14441d24007806200cc26b84d506ba319c64a800b004233846b980c509660d246ba896f0422084c68e8d490412081c161821b044a34b468581d109be00e40ef86a90ab6001c03b804c9fc3045408681ac9f9711dc09984809ecb04cc22a4c0b89be00e40ef4be589ba00ec1b541e189be07825f0c0fd08212d962cd8b6497b300bc81080ee9793195419882770b4919e633c86ce952b16cc74b492b83623d922aec6091255031e063855d079d24f6269857e81c7030c071492b89a61d06282852e857716cc2bd42778db21d02073d02b17c22fb45dd892b17ca24f45f482bb179200b407383e707da2fe46078bfd0ac616cc2be857b099612cc26985df2002302c5ee820f09fa09da073cbe904ca030c5f68bd901cd0aee8158bed177624ac49e8be917ca2f8419383230576044c5fe8fcb152a093416f8a5c952b2fb40898bfd1f962fa41928323152a0bcc4a84fcb805e0f7c1f48fca85770c9449e8be920562f845f68bbb12562f947ef8bdd057627f4708c113071d300632a85a514b31d0436c821e94ab195410f493da0562f845f6892b17ca2eec192832306220c3c0b78175179224f46058609181d24f631c86310a2a183c01680c3127a0c941918311061e29540a08a578dca1a540724a558c120d6c605493d98020f9c1ef8bc902262ff2495cbbb14ae24f44958325064629545e483ef1fc12956192832302de0c5249ec92b17c20db41398325064e0c8c5f48fdf17ba0aec52a8a5905f624f2495cbe11c222fa4130836d04e60c94193832313d627b4170892a9c23406c600cbf9064a0c8c7088c0102ea0c3a708c3ef179200bc708501b87c6303c3058c00a01b12cc8064e1182de38427e5cbf9180205c47084a5797c20db41398bbb205a13446058c0f20362f74192832314ae0aec7e54a57864a0c9c52b502d97c22eec8168bc9205e0c9419182611fba2fa2817c36d04e60c9c4f8502d97c2030c13180e69fc33f84600502b864a0c9c12c8565181d40a600680170119409e27e851ea04b0044046408b801a005c0455023801a408600b80909faf12d47eb5001864a0ca4800501f864e0c947ce501d86da07640f9501b864a0ca42839000872f10e41cb501989ba38f280bc4dd0076154480ac051202719ec2784fd1871a0d92374c6430c623f421a3c6e9068d40462b18eb89fef13041054ff1804e3fda7f3c4bb0a5d30161028fe704050db67f8836d17b330142678bec86db3fc41b68bd8a01f12ec293500589a615dc7fec4c10a4d3fae25884bb0a5539862828e609faf13042974fc789a6181c2bb436d9ffa3f5c318863f181e3fac1b685bf086a28621b6cfeb17da06940cb836d1f8d3fae7eb84d31fd62fb48028be1064a0c9c194901117920db45f2857d0af612f4260860903de2fa4008900f04162f72808c0c301ce0f9c2be856317f1403e192832706460aec4fd89eb13fa0a8c1c584351465403626085789faf2fb4607900517c240345f2836d179209945f48bf18c123f5a1b6cfeb17e22eac01d8027180a13740d2863f022610545fe900b0c0e30041f483590dba19cc1b683f71eb62fe2806c325064609846078fcb9f962fa2805c2b90af54026304857ea00f0f9c0735005864a0c9c194825904ae12f4801c01303dd3ff67fe8c04a00301941054fff80b602027fecfeb0c8618c46058557071215445834ffb878613c27fcc51100e2082a7fbc6e50d0e014a7f8cff109ae303a7fac00906c913fe27f83469fe700343734ff197b206940cb86e700663fbe0f881169fdb122c04e818e9fd70c9c1948fe989da01240f74fe7897600440f74fe58a0a39727f1c01101153d8e7b1814e8ab315641e74fe182ea0c523a7c4d71be91aee35d874e9fbf0c941948fd49e7f0c941948f3e9fbb05bc1874fdb8aca0962041c05b01053f660b88df2919b181c2bd48c19186230417288cc9faf0c9419183109fab01941014fd389ba00ec1b64fd18aae3f3e194832304913f361ff8ebe9f9718241884fc98ac63b1a7e3c5b302312c4e17b8712863b0c742e386a296232c4450482e513f92c4617582f71521219617280f50b12093414f827f0e261b04367485d90ca217458883c310c521761e283bf10b921964328b1307822cb27a6c56d1e993ee62e385e89f6b066c22a4f9981fa04627c6c13d0bb611427b7c64d1f313d6604f80a1003d1a46348821e9e6b049c2e382be8e3b072c38e4e878382128a741c1c91c5139a626a85289caf162407a8280966701940ea8e56962b2ccc1df8b1498f70efc47b4c15836604a422e8e6909312dbe7418b5e8293051c0a48c7a96cb041c20b4aad8b0a16924efc12d02ed034e06b80d3035925960be8eb5025e08223e7c325026206b23e6c47109491f2e056853f1edd1b5609882d88d5710c41b2451996de0f0444645179bfe3d6201ecf0f182a))) (q (q (ReplayFast.packedGroup 6 0x1be22e0c3250b81406626690189fdb0c847f64bb782062eda79ac0fb20590bc61788f348f9b07043e64f1183623c42799c1c71e651cde1a187368db7196436d506983ae0754833c311063204c416d5065899e1c02830c0311ced416e1f68358a0b303240774f9b8b363e6a39ec4210e7941262c3827ea07f11c47c4503b82661142804c1c109413ff6023837c9d33066c0c981789a4b14241d34cd989ca0dfa082c6430c7612440828415178b010c0d64bb783d20a625daccd904ca34925d9c1bd014206b2387cf4d04b91bee24980a503591b8e0e9834d09da398a236c41f0dc5031e21c80c708da1c3c37d4bb1849a09b25d3c51100e211cc1d24b158a861322489c06f088a0e9243fc065041121ee31686350c1d1c460df83408df304a40d981508dc7194c5564559a0be0f52279cb15165d0dae2b2857881d303a45f784f306d6135c43d868f035606646fa80bf0ab20eac8228bf68ab3124c43c80b5177913ce26b835d03ba13cc6fa8bc489e70d741b584cd0d1e4064391867317ca0eac5de8c4717ed0dae26b836b06ba37d45d3436b9d8a2ecc26b86e700622e9c1b59045176a244c5d840e981d22ef434784cf06ba00a443d83590dca1a1c7258bac81d33b145fd887f01d2077460640e990fe00b4267887b06b21b7c33b86e30e221b9434a86dd0df20d5424784f309e2167c2a78bb71fca134c074855916da15942bc85df0c0e3a625dbc68f099e00b443d8359207e2eda74ccbf71806402421c846c8ab3134c74c86091ff903a62478fe5018a03a40a08bf72076300c80484390ab23a6260ac65318294026601814717d52db65f1826517d5222e5b68b890782222a43fc68f20124124267835910fe1b7a804c87b20122f2a824c027175940261f18ff5891a123c5ed8c02862f0b0c18b4ff187ee2c5a5dcc74f20c121ee609887b1d8a2fea43dc87b07ce2fba43dc87b09ae304a43dc68f0922123c7f88df510f63fcc1ea487b90f60dac5dc487ba08a06ac0cc8bbd17ee21ec5fd4ff19fa2300c1f28bfa9fa33b146094f8f804a392a440c557016a0eac2a8888090f702fc43d468f8922124c3474e3d81ba06640d3841902311cb62488493070a0dea370c0331fa11476370872d0a392f6e0b884788feb384c33e43558922124c3fa41dd97960d74604848f207a2fec5de8fe51e0641645fb8bef1806133c1f183550dba384c37c80c717c641347048f8f05062f6c26f81dd0c6e06847aa8e3d05b109c6032820683bb38241418bdb04e207727c7cbcb1c121594826835d177a18dc0d381a10c7a0a6475882d91dc3141c19a4eb189a640220eec21b03b938f6304816f20a938de34386ec98970e2421b4c47891e124c7394c3b9fe21c0261ac25b05b5228e1e088a293330914047468d848a14a21aec35d206e1a32397c3c113311a36606835d1812413c5ef84fd0422133471b872f0d1a0e545d64c339f1e3ac2618c4cd06ae1b843968e3697af09240f8823497a7133471e4b7f828211ea1aec35d16fe30325c3c173091a123c8244919923201ec4464b7f86ba01d46048641035618bc2468199092615442ab8b3f16be0f0405f887290ff19dc80c435d86ba4164609487d8a0e08223fac4df09ba1a3e5ed8ef117e512b60dc8659043e396c77543cf8d1e0d5a1b5c48d091e0dac3058476872f3fd41be435d86ba2f5c1ae8075035612340cc848f09262f4c1cb903d18760f3c25687f5070a02fc5bf8c3317660eac05a887910fe116443e4b7f86ba2f4c1cb8c3b079e12b43fa8b8716fd1fd6317863d0fea3b825c3c075035606641c28c35017e2ee443dc3ab016a21ea5bfc35d17a630ec21c83cf189612b681e862f0c7a123c2db8c47188210e41ee8b86879f2f4c1ae8397187640f41e7848d0922123c6238c4107ba2dfa1e7c59f207a01d40d5848d092206642478493086e0e1405f8c41177230d421c905a809f00ec027439797a60d7461883cf18763024267903d188200ac1f183970dde0d621e7c35d207a31041ae8c3b17a60d74618802b1812133c1f183590dba1be42568439079e00145dc86e50d0e00ac0294c4b8c5e18f43fa848f170d2dfe21c8b85083e2dfa5e9c35d18951fd608985b886bb1fd47818c0317ee3b1431b8bef06ba2fea5e8c48d091e11842338b5686bb0f8c1ae4bcf8572047a5d4c369071922ce21a857a8feb3b1403a81ab033206842478bd3179e05e45e88439116641945d480bf016a1fd2832cbcf17a63b145e8843900ea18dc03d835d035612340cc848f08ce02fc44a48b388721234247899d1166119c4d640c78872031a831c0cd04b90d6e041868f06b540ee246848f0c0e11f21b5c74f091a06640d0848f1e0640ea01fc03f09c60daa830c03106ce418243dc491091e124c43d83cb10f9418631b862f091a123c23b847902ea184282fc4b51fe53f9e2588fe6a0bb10e41f18b46a0b702d41d5887c922701d40cc81a1091e03740a2817908720f944895059891a123c3038476a0af13547835033891a06640d0848f08f240cc0bb5055866e0c62829c4bd04b54146246848f08ed413e247849300e214441d3504d819a412e2b2825ca093182c23d50478e9e1842822c48f09260e841cf800b09661b9a821c2c3061d3d2e04e8f4a80ff013c03f868b0d01410632b832ea07f1b943438e4aa07b124424790389d8b) (ReplayFast.packedGroup 6 0x3ac1948eef035a04bc78d516383a608d28b0c3b91d6608d28afc04306f9456e1568e049f2706d41994aa58d9e0ab47c946bb95860b7c552422189160c8429c86bb04413c4e07d81169c1b06d478980b89403158c1e949519c1a280449a82df12a1280617982e1140138364b08e0d1419378e6f18dd2a1a312fc868500fa01e24c44ad82f712fd403e8078a0905f62892807c2f306022b0a7dec4b1201d1b2e1078d44858300cc1b041878a0614a20c1c2e103ee195c29b818303f2061c0c58fbc83071adc35a86cb0d9e0b040c18e8a81d303a46045155838e10cc3328e28a2130d348ad48e588ce1164472491d88ce116448e505b804a416a28bc0d10a2d43fe32991088ca3194487f50318b9e40c2083c59b020d3ece1858fb2964745545918b2f08362c928aed0e11ec1456e27284c8a2b3194c24c51579902351a591d15508422c8a8aacb1b163a107c58b5153990e0844688514d930226241df898a990332048a651518a120e7a8a7c8a712b93206109820f190145368a28c84a29715446a24ed3877e1f02490ced31241452674a83ed07be33e256ecadf11c6117456e514798fe08346814de39bc60f9c6805135a26a33828a1d1431acd3bce76d8077002e3ae4779497192f625e41df8970a28b08441098d0ea24f449c62651439a2a084464651278422316227fd127160d017e02f84fea2830f841f58ddea27f3bcc03b513d841a316289dc4d5218544e64d0899f077e264289bcb4b16920efc59c5007818a401a6d5c4d1099e35c26d2cda507ce36aa89ac3e71ac544ce1df8ad4964710745914f619ec210da880c5431cba4402049c3ad0125420e707811e8e031c040139082908315bc42042e385c623744ad82ed152144c62158e64915711745a342e391560be4171894c915722ac17088d6a25f045c08e80fd086d44b61768a92a257034c1ea5129801e00640485121957a448455f50eb8b0a43aa893c3bf15f944962c3827ca247074c0f95121877e2ad288fc193034602fa88ec4271c5141260cd81a300e6383a15fd04903120afa7b7c42108ca3dba88dc859060620a288cc74b16c9445e17482eb11d544562388f0c8d2b1a5439451098caa442284dd09b1ab12c4e32481b5054a2c4c13bc2771559298e50b82a114c52a5e2e28a96a2270b64831507f88ce41fa847c7330bc53bf6321864121f63bf40f74f9588563e52420c0d907b12096412908f10ad209642082a505462092420c84114651ff61e28ace8fd31ff417b82fd0fd11ff63fe82f5106544460e08e288b4f06c42d3510f8b0a20f22d3c2f50b4d44361b9804aa217027411151098c922bda883c655066144162728382a207159412d5101814a0eda87fc6530caa2bca2d3c6550b4d43f6050804aa1f7011486c50f988ba119c58c50f788c22bb287ac4e506f543b625890eca1e73fb436248db85be0bd417b88da94d70a9453550f195722b0420e8ab6a1df2b3c56683bf158943b6259854ca1d7161c54249f38b0a27ca86cc6430c6a190431690d8a1d314241d150e780c601840d650e580620222871c009001602c2870c04306fd437e2858206a1bb0e241c7842b0705436e03681aca1b33b0c0f74521883e03d429050d782ae024286ac0090022024200ec01d0036095476f4ead8ca63ab2290c45d0252148283ec50b04092ec609380e1176241f40a550d385ea3eb2868c01506fd38ee07d82ad1c75433e79d8478a14b1194852507f854a41fa496c4bd09821532453c8a7114a0b8c49648a785ea0b7c45350cd8af237f27d4c2d51f520b5a78ec46b1e39431632481b321893a4609382e91d21432e2808528a193074c0eb8294a18f142c13850c5860611a4756cead0931430e280852a962b151c58a48b7916e0bf44de50c1860622a285fc1e5009542368468738a17b0ae4316863b086a16fa85dc351069a103a85cc1d706a215bc26450b782be024285ac5630af942ce00481eea16304cc1ec50af826605e2856c0b1035942ae0d987ea9d5b1c6438b873b0e66169430f8eac82031054080840ea15301a410350a79d72115278ec5e71e3a053a84cc73b0e664262852c2f71cb5428e37f83f2a06311cc78649d793ba0f044eb4f859f0a40c2850c0f507f1427e306871c90170f14405509d855616e2405c3bf1015426e01d8fd31c6f38dc02850998bca187c2d250978c9a119424c410182020f6284ac19b053519fe02886758cfe19d276dc453089a04dc75c44b780c612e425b80871db5424e7788388a1230bfc474507f85ea396a271c13d026a0f62083c1070531077e27181de82ab035483f415382a6060c0aa508f906a0a84414508d8d82395a60ac8e9182a2bba845cb4b0a362d3a844c51b15a5421e28d8b0aa10b04f416d50839cf2015a353c6a709e12b6656c83c115e5169e19882770b4d2b865708e5b17111cf62c3873ca103011c2038380a0ff0b1412e507d8d7e1a6283cc6490b493f8e0048fe2929341e44a4829f12d541ee0128c5ea0f30a84152893ea0ef05d40474e5b9dd6396c36d507580761d0a839c1e31e6926561e089949e473c8c16b4959a0e60bdc16f8958a0e7252c175896ca0e30194046506f931e253c172895ca0db034412d506b837a05da816d02b06ad3ea60368206898b12247d44253898a094a063c3e3018d1cf6324873c8a2f011428b46f988ba)) (q (ReplayFast.packedGroup 6 0x30ce6199064a33f071478945d98bb20b6a8c5c4ed03e238e40f751778a1a110c1d2451180e214441035163a30e0f628a9c435023944761f283f8a233071c07d82ad023d445e2c89176881f199c2075109a23238e27fcc20301523fe246dc4b3098215fa46ac74f02ed230646088db222e2352883c4c107b1363e1268d8e9e9f12447a750db9e9a097a77fc0c901de042c77f42c5858a097a85dc197034a046284cc49907e61bf438b4fdd8c9e04a4231892a8a43194c2904fb5896212f42bf426b85d609aa7c2c20300d2436a155c2ab1b4b16442df4ce79b4a339a750c50507492abe26184b90a5d263e1098c82929f2abc4c782e5129d2abe17d82e1155d033e85d8413035a033c7ac4e8f89a2133c6f64e43899e35ca624c1d522c5311615282f704d9310e33182af0b7d30fe7ae8176987310c408e4c11a2a63542587c32506463f72389c94312ba0a8c4c6470d91fe2d3c2348b4887ef0fdc7e946bd8c9e0a9438986d321321b4215fc64d1f0909ae150824d0b8e0afc35e826a8e0f070425346c98566390a15fc6c10d920afa245c45f087512263868706890b0ca42a486448203121460884270912122c0808485182210c45874c11982204042458487167530462428c39182230f68aa857a9873197c237849e985f10ac7504137827604da616c0fd180f06ec08c4b258c1214ba242c1010916121459e44a18cc619742bb4101890a2c94080862b09122d447ca8b04839307242504bf58bce3cdc8834b25820230443a9c6650cbe15ea37bc38517850d461da91d31c3d04061a881012379149e26985268de3174c264839908a50d461a881010912394c58b4351884e38a40c981951d1e2bfc080c3510de2040424384890dee11bc7298b2086a330441a8859f0af51bde79886f18202471a377c13d0bb60b5a207c2b707a307141a043878e9a1b641994351890a12241a8810116a10d46729810109124554592434f8b1e10a43a94101890a121c6088101069e0d44594836f032a10ac2078fc91f310dde269855686a304040ca911c869f04040ca911d020206a42418c1106a2461424283770dde0ed41a786f108020e1c3df83d123150e1e080835106ee1bc420086ef076a0e642cb8c11090a1bdc26b838697ab1b9c1c346f186a204041bb86ef081e10ac8e246ef8c66102c8e943778352068c241864506ee0dbc8e24377882e111c1da43518c7604040d183b3082e30442b18351082a109c2a185471822121458287c70992135c1c44101820210ac8e28427020330441bb8bf50c7604042b18ea0820318ec85d8543182204041b783ad0dde135c1b2800f22111bbe6088bd5162a134c37886ee97eb0ddc243848507760dbc8e58b2897ab121c24291cb0fad2f0e26b835e8ddf30bc62283ed07be2f547638c3e87270d3c26986ee86ef0e4c70f83bb06de0f441dd837706de387c1cc834f1822120c24286f70f6e13248ea855f034a104a37bc34f0ac610f4264849f0f8d0f46608848509ae134c2ab83d10dee30b42a891cb16591bde60884d709a60f44242919f160a154424f8c43087a0f7c61e43d1985e31141ef83e9187e10f46244393982212147da83d10dee135c1c9843d075a127c1c38b048def30447da85630c7642ec2a1854723ae13221c9c3930de31bc48d38bf48de31bc437b91a5180d0e4e60884d309ae132c61c8c2f188a0fb41f4839317aa31247ec8bc29f6b18ec7da840ea3af12148eb81931c521f1a8ebc63b0ea61eda8eac5d30c8a387c2c98399099145d6316862b22e904de09b801ea3172c541da83bb0732068c8c584c89f6b18d41d68fb50825474e0ce83af08a9103e208840f034618ec1dd51d1838e129a79ccf390661473e32f91caa39b0dc42a383baa397071c71451c9833a11528e3c489090a2d428e2c4851609470e31986290b713e461da83b70c6a3e42795c13d1e55174e2e985d70991470629f8e1ea37f02941dd51bd890a2d228ddc5030a0a1132377c50509910e4e01583930dde0d5a8dcc5530c893a0e32f8e82a36f197c24f51b58a7e46ce3318556a363163c2db519f891612148cf51af875e438270ac0331c29091e306817520ee091c2964e77805e39da8d6c0670119469624584852349091e1238318a357183429643938916121c1c951a980c2019c70f51a78916121c27d8390872701741c951a58aa20f1a8d1c6731fa54686334849ea33f2c1c57e8b050cd21d5273bc16f1ced46762d084f6a337004c0f482569c3714fc70d86b2a333216c58283c115f93fe683e8ff91c3d465e2b985751629465619385910c890136038804ca31b01248c65193838e12828c8c58f0b71463e0078019011937e66fc81eea31b13b41bf518b8b2e10527d2c2cb1f4946267a68258a30f15ac2b38644a30b15842af864484ef06d432a8277043d05460d7830500f605428c1c5d105b5460672e85d90a220b628bfc5c508be178a723c09d1c8d45f634b86d1065945ee2c6858b099145e63318ef50b1615cc2dc517785623c5a8bac36f0ea6068c1dd517388460dbc1c6516184922966057854b22c111b632982a514b211b28b8c39b077941ae1b78fc48d8f06f4835860d02f1015e0bc807501cd015614f86c68003015c0008054a2df0dec87a916d89d2191235dcb110d7545ae74e8178a2d313541b251678cca10cc251516581da) (ReplayFast.packedGroup 6 0x90c29b81511f7e17a23adc79105e61e0a3acc01b001e03ba253c1c7084e129a346c65f1e8514de3c38537091207dc33cc1d703aa05446a587a68bd3122410d82488a6f075c0ea81511a961dac0ea8d0e84eb1ec43ae83c10f5905460a887a70cf21da424481d503ee09d40ea87691902463c3b485370a36121e12287c884eb2abc6c341518cf214dc3b481d703aa487c16987990262054413a87a10eda06c42318fdd228a3c2a13ac48703ae075416a862905a604c490f85370bd2115c76a875b08d209d22f4c1d703aa0b4c098868d00ea121c0a885370c9e048c16a85c3243e19e449585e9048a1de22f4c64f1e7a17a40dc874d0eee1b648aa832f05461dea346c68d090f1da40a885370c9e075c0ea82d303220b5431485c30262487c33c8019001e02243ac8c810da21ccc2f48457094a121c3adc77508b61dda243c5e9243609d623187d682a3075c0ea82d3024604c43cc921f0cf214dc3b4875b09120c8400c81d3001e1ebc3cf8771090e118c3b3875d0112487403d8151192e09d464f47678d1a075c0ea82d3026244a2346c6790ed212e426181d50d1a455a33cc5370ed21d6c0eb81d505f60c143c791fb0ee114de3b4875b03ae07543da853705c20be43d491fb0ef914de3b48489098e075c25c81d50f3a14dc3d481f71b0209343d18d890fb215e229bd123053a1d6c3da848903ae075416981310efa06c419686cf243e1f6c24387990f460b542e186790ece0c8415c87e50caa161c3518537048a1f8a33cc4890ed21d6c0ea87b50cf21ea417081f70f021e8c3ec84c7097215e46c4478189121da43ad81d50f6a19e43d482e103ee075c6c0824d0f3919e63ad87b5036a122404c80b30ed20c840eb801903a60754007921f05a61e6409887db02461e8c044877d090e0be403d8c97193e09cc13a8679065909e636786b50dae0c8404c81b5095e09e40c747598c9e3e4c78887588ed31dfc3ad87850f1a1e6c86687690f123c44368873303ae074c84a91fd245a1e043c58d8f243e1e0a3c4cf110dae1a6c0d8877f24861e0c90f878b1f5a1e22866c75b0f1a1e6c8668783247e1dfc921d243055a1e02921c1d724830934690523fa19a1e0c3ad878d0f361e140eb81d30efe42546c791fd0f01363e14f8d8ea19b075c0ea91fa8f371e140eb81d50f360bf416981310ed1425626381d7097243323ecc1d703a60abc8fe479b8fb21e12041c02b01051e660eb81d303aa0b54169863321291d6e12082b304861e643ad879a8f330acc26381d7097237f420785788eb73a343ad83c50f310f3609383cc8edf071475d476b8ed648fc3c182ff0edd48fe17382e90ed11dae3bf879105da1daa695ccdf04c634aa91ec1d3245548ee2109096a473415491bd183061d1f6617287828ef348dc3bc87e31fba1f6291bc657246e1df43ed8129125548de28d87691fba1e2a3c7c7850f6a0bbc3d244898f1e08e43b0878f091208ec3e444898f1e1224624c3c30f851226057854b189110ee244843a8917162424552358cba1d52919c2450a5548c62e78612a45f131c25c857ea45b118c7db522b857207ca325c40507011796325851b0bc9487e09e921e8a8b151411a461b8696070c0768f1b1eb2021405f45ed96720efc5a545eb8bda186c2f5522986963c240438f5ca44f152c8744e89861a3a22912c2d705a6481e2878270a40b04c490382d90ada48128a4c5a90b5e1912255c4ab0a392ca659888f508c62ca26d4c3ef07ce36a274ac30b02f50d66016835894af0f1440440c5805a03141acca5706b133f674a914919f9488e1f483dd1b9948860d981b1035e214a90fc1d703aa176c16d521d836206bc3ae521b88d217a290cc455089e173c2405175a2ea1d5290bcf0902ed48567cf844c869b16241a652138c0e14ba908c6630b71449e8938c64a41f18d4309520d8cce198c12446a18c9a12620a8c0990d4205423dcc3070e211bf615282768d6f0fc437e86b686970d2c3dc4cbb80f632ea905c587054241e2904c587054616927dcc65f09493bae31986129c5f3ee47178eeaa3cf171c0dc91e689170d34244848a8cff00ec33f46758cea014a850c4090b390d361e590a086970d2c1a68388a40f0c1c8fd52058c52096c1548710a11f423c38b4dcb87c2372a676c3dd19d9480e0dd81770336046a8a9c2b922a53d8e7b18f929f6f171432785e685e33edc178520180f624aa8ffc1a10c8947f62c88294a3f704c41694c438b22310a67eccfd07ce37728fcc5b923ef18cc3085149883245228fac30d081d3c760df830d1d750fe62978556879b038478e40f381e60f341fc5167838e459a30ccd430c3235b28f9c53f076938860578e20a3e308ec10351ef8ad60f4a8f6cf2f058205e28f5c1bb0f9d42be0dd90aea3d311ac48251e785ca3dba8f2c4d30a55478e2d7866ea3c333841328d2ca3bf19142239162a3bb18042fa8644a3b717dc7de51d9884e3a027dcc2e51f71082e28782cb0415475e28085030c8942b687390aca3ab196c2df4995902226544da51118cca44428e3c63b0c5a16fa1cec0a9073936ae6d58d51099a353a8e2c5730aea1322155c667055536e66e18ceb07da36e28dec50f05ad469e01583569a53163c2094cdd99ba099469440a5814a027c1d151a5899e137c816439d873a387a832c53f2209001e1b0800706bd)))) (q (q (ReplayFast.packedGroup 6 0x241430482ff179a1f0c611418597ee10e45fd412b830612340ee8055025608fc14e848d0c7a0a949088b60825712340ee848f16ae18dc31784570c2604ac16e849116a2120c31e818f031a061407a8a710a6a0c341858acd15560cb42e48aa48a6b12340ee849116a2063c07a8a710c6e18bc22b861300aa149429187c7034e18f4121823b055a3cd45db81eb061e0a5c6ff84c8831f12340ee848f16ae18dc31784570c26063c095c129025624141858aaa831f077424686370c5e115c30982dd00aa14d4566818f036a09144384535861a1eca11fc2431599063e18d848d09262cf4241832d0dae3fb40c789dd013608fc43841dd80aa115c24787b30fbe077448188bd13b63f4429a49db8c6e18bc2478493206e0e7c7bb860e920719043178557033206847c3905702f122f62cf82b91812307c5d78355186522ae122919883bb0a740ee8f1d0305077614e80550c7a123c0ee88bd08b22b1c152829f169a22ac53648bd853a18f42478acb054a0a7c5ad8a6f1157484488b85ed83b203a20eeca2d08b228a202ac0550307123424781478fbe22f45ab40558f6607740a3849300aa060c22c85ec8307123c0c18b468a6b123c5fd8bef20ba2fda0c1c48f092611644ed8b5880ab12345af8acd0cae12344c48493167a14d42478b5709222d4431e903d169228bc1e582f3184a0c2c55585c900aa060c538907313b9077624688ab091e2d5c0ee88bd96c6117c5a441dd828e037422b86370c5e3a2418681dd0c2522ae247849311560efc59d8459167122ae2478b5908b22d2a3efcaaf08ca11645ae4463891a123c22ec45d16c62d5c231890488bb1174485845b1205051e22b81a10332051c0bc87b2828f2f2c0a38457091a1f7c45588bd16de303245ec48d091e115c0a387df11563a8c45e848f08ca2aa2557cb4f1553116c5a349db877e2cea45ec493077e2d0a22ec45d08d22d72455c6370c5e12442478a010c1d1f7e24788ab0fbe310424787df117a0fbc3a78c2a917b123424991369157123c2498e73091a30dc1f29136828f051c60947df88720f945a347d5945e28c41df8a268f67123c3d987c98f92119c45547c99206116447f43db898212d429541478a5a123c2498e7308ae190431b81ab092206640d084d30c1214ac0bd84c10a0e408c16c83db179603a40ec82350f92308c60c81470fa91f263e4863703420b643e1843908ba306c3eac8d9115a07dc45e47c98c6e068416c848f1206261c55489db028e07dc60b47c3891a123c5ab89050872051c61247c1807200ec34747bf801240923d9c48d120a12345e88b488f4f108476b478787b2158c2e586128ee30d841af800909620dfa3b0c46f1da91d7e8a38d048c4b15548dc44c387820f0c5c443f9827a176c79d82d70a22393c795427588ae3cc2007c7870f661d7c31282750a7e054425c84c3001e0c2c1fc400f8912003c0fb87a6801f1ecc3af8761001e463c0ea8c9c8ebf19ac3af47618f6609d43aa87610c4a003c5578151061612240ea87870f4e07dc05a8c688ebf18a432e87708c4b05443d9824306320c3c261801904ea487c0ea81d72306067429f875e84f3189413c47b7842235d23d9c7b3053a448a3d9c00f0912086c0a88249066e34ea3cbccfb19e633ba3acc3370491003e0a887b30912086c3cb922f0c1609240a8801b001e0c3438e80ef22a61d623d9c79704ea054426386631d621d523cbc4c7097215f23acc7590f811d7e1d28e1e8eb31d7c1e287be84eb1d843ac8bb10f2e1ecc12182748f673dfc3db47978faa1f043d983c11ef61f7a3accbb10f921d6419587610f8619a47878aaf1ed21dc23acc7970ec2006400780890ee607540eb832b02a20c641879183032219743ac87c38f860f043e3475982a21d64252860b0f8a1e1c070807b18f92ec6624876080af067c0cb805696671e0408c4b15808e2f12495c435205d1f963d481788fc718a47b447db82623a523eccfe5074a143430a47d783763b340bb47bd815a007a1e6c5c707991eee04280870f011ed60338031011a135428292328f6314e488547af80c6435a30dd109231a041a27bc63b0c5a16e227ac0eb0c3512a627b84a909e91eb601280528dd713948b641df8dd6077a21dc43b06990d2e1a591c48de30d2c37845d38696174a09bc34b026d1eae1a58c3e8a630d2c29847a986963d723d2c34b22f11e8e1a5917a8f430d2c8b2479f8696465a3cec34b21051e6e1a590488f330d2c58a479386963d623c8c34b1e351e3e1a58b328f1b0d2c757478b86963bd23c4c34b1dbd1e161a58e8483030d2c0c047838696398a07fc34b01fd1e061a58e0e803f0d2c00f44c9869613223bfcf370bd519c60e98d0a86870d0c8d3802b0ce10c4e71683128efb1eec76987be8ef731fc1088d028ef3067c8ff47778c9e38ba3bac049231502ae05590be8ee341a40a84253898e094a3b6c43122310b1606a82c48ed70aa48cf439d8a860e723b4c34b04361224777476785422ec23aed101237d169e15285a6898b0c7c26242538b2a094a3adc4e71df919e6056910c8bd306c48694537898e006c75c8cfd0f7905463c3815103aa122433c81f71a1d05460eb81d502a2352c3c3853705c21e9a29bc7ab048217a429b82e105be1dfa29bc5370bd21e1417387928bd3075c0ea81511a9614dc3ad87a48a6f) (q (ReplayFast.packedGroup 6 0x2116447882f111a20ec135884495e311642328af0825704ac22c845b111d13de1a584f684ab095416d85db07a530ae25d8c2a90f321e41df8888992f0f9c65f4c898b9231b60698eb898d318140d64c4987da0fac6e84c478dd60dfa620c5990b2a132261fc21b09120ca40fd82c90f0206aa229c13708a530de2028ef0986714340d64c2b898216722d8c5ab0b6206b2613c59d0359309628384c89847183418c44c582521312610c1ad05b6120c2ce4c1f8906160260ec2c9061d306e164806d10f9306616481aa982f17dc30181ac982716b42da81ac981b296c1508ac0881b011c2064c0980d202c2601cd9f1b8e16846e14bff837605da5fdd0fd0f512fde29785cb09912fce58d90f911e12fbe3d185b897d7042c08881aa97cf1b7433b852e97c70e24203838e97bf167433b4bdb80ca48941014bd383b20db4241828d0dba13225e8c063216d2f3690c8478979706740ca817a978f05ac0af81aa881310242758291178b10d42ce491b891a394423b435986b20bec17c891a86b32b9418288e2800b0fb482d83590dca001434387ac977f39e40004bbd89a6484a5dcc1bb0e492ece26e84ce97631e043414baf8bf617025d6c03101191fb63f6830510d1133e267902c9713133c81591a6970f00e426f901496ff17340464b6da05e16f426987a296d71ea40d54b5d819a007a5adc0bd017606aa344c6891ffd2d663c1860e96870a8452f4b41854628ca401c80510060a8c4094ab5956a0f0c55f4a4d8906096a51cca4d14960efc51c444988921de258ac5d308a5125e24b8c2695ab32246ab82111a252abe68b8c8f042235b2555ca2314360efc51048f388d2116c4794aa9826a007a2ddc5bb0b16096a206c40d1f012a9603783a494df1e4c05f4a3f832a3cb24edc32701f606aa09dc017027638cc22a49b3857210cc3328da4933b06f423a491781fa06ec2f48116920702d463643998732175c8e483bc8947197c23784a2917b11ac2f548978ed208d2443c2250a2122060228041035521d60ce8e711c06150c1dd47f389221f3e0ab81aa8f8f33fc67c83e319e11f0e2e883090c251f0603681aa8f67164484e47a1837e04c418381768f1f25bc3c2d087160d1d1615c811c87430e8c1d0850d08a11d0e269893d11b6157c2b086250a5116fe2c784290b7d00a60148b148dd700a4375462580521892396c02922911c3e01491888dbf00a485646dd8052475a349c02923bd1a3e01491628d0700a48f5467780524772322c0291dfd19060148fe08c7b00a47c240cf8052033a31bc02921b5121601484848c5f00a489545ed80521c3a2f4c0290f41173601490e68b9300a48c345c18052461229ac02922dd130e0148df8892700a48ca449180524162247c0291765123601485c0890700a47a6447580521f3a231c0290f1d034e01480d2884b00a43a24397805217321aec0291d850d6e014878486ab00a471340c9805203220d6c0290c8906ae01481ac834f06c417a917d0bd106660dd8e990235039623a8ece818700a458a837e80bf199421291b080ab2d0443a83c116c100a6014829d034e066408b80dd06ba0d545de40298c8206ac31781990926039402f8bad177a00a45f780c3208a30241ae8bf317ee037402a8c0d017e2202014c0e517ce30240898bcb06a600a202ac0552066300a1aac0551fe900a60148bef099e401c7e88bfa80bf311c5fb805518062ee46048355175a2fbc013835b099e0d5c36e86df0ce6384c70e86771ff62eb41aa8be500be1a3c5ef8c0b00ca2f4c10d86b318190d6e26787c10e850a6e210841d14910686521841f147d03960d381991cf60392074c4bd0af9030e24884930e5a0e14258839680532eb40748c0918261f047e8802901862f8c5fd80e517fe00942d98faf09ae014c5f7868707ce1b9439b40e99c7a0392014c02917cd030e061826501cb0154601848d091e2f2c1ae8bdb1779030e12581a116da030c0148c2100aa300c3059050818706840618055180612342478c13152a3b1430580e917fe2fec1f08bad004a00e43d686830d262dfc07241a185362f2c02a8c03170e00a4610835d00aa300c5c3824b178e0154601802f02e618dc0d08337061e0b6c032809085372f3402a8c03091a123c1ae8bdb177d00a660980e9053a18f40d381d90532118c14e829b00aa300c609860b1d8a1234247847b179605040ba8263177a2fec5f180290aca15fc49e825909ae30341618bef17be0f9c108835a88c70a7431e81a703b20a646098055180638245c38be304c22faa14dcbe71796099c5f5423f89862daa0eec915122e0f143f9418f87822b520c2c9a508b626720c1c46508b226ca095c88708ca225a02ac1dd091a28bc02a84570c6e18bc095860f030504ae247849114020154246848f03ba2d5c4c4812b177a06148278c0d04222f7a095c48d091e07745ab84931ce6061202ac1dd00aa04ac269818f0f66118c246829b047e29c2231c63703423ecc1a482da8537069c31e85ed053508fe246898915560b9c1268c1d0c12090c188418f825612340ee898900aa18dc0d08565031e0374826823b047e118c482860905fe0d7416c8f55177d08fe02a823b08ae06640d081831d623ba47aa817c831f04ac2b2848f092239f422b81990342063c758817a831f04ac2478493206a12340ee898908c6) (ReplayFast.packedGroup 6 0x1e5e6798dcb0f2d2da667f8c4894eb2da47cb8a74922313044885065960a12b455948fb85ee0bd447d4b11a19a0e02175ca9905d62bda35dcb110d762892646cd6720ca32325bcc5570eaa43a2562d1351aa5275e42483c3158922864eb881c831f21340c78ade91072284441889d07862de2441c3bf078a220a832c2131a81324e6408c92934b41942ab42fd9176282c46382fd146922be8f08d4886b30d644d2896105fa22ba866ce930dd5430611a90bf8a96441285bc04d07713ce643e823492bf0f044af46fd83361bf20b6c3b91de105860b681610355150e1db91bf0a86244a5d1c16902ba06aa5bdc25d125a17b2450c8a117460f045bd4d7d81a23ce2606ce410a590dd61ba87828f8f35f460687c6889330cc1cf40d38892034a856d1030aca3cf606a80d11e7a09626e9cc33074916e632d85b89a0334046e9509d869611ea737c92d0b8130ce2848c3296bf441c1d3487390e62d7a59fca43095a2832286c5090a1a304a344c4fd0d1121ce737887307822cfa84dca3714860efc52250958aea0d6a843c6072009421619385910db9420e518882d078a28ba6f4d0830a21340668083ef1bd13fde32d8bee9c270c9c7094cc19982050c67d425f859a3fdc12f50839f8a38922cbc02b0b2d2d7e4388b3d07862d7a839c6330c5216da52bc98b14ae26222b8c63b0c6a15c43cc44ff89fe2c12834cc2b0359416e1f18ddc91df23bc47a5059969221b41e28b4aa027196c8094911896a14a23fcc9110ff20f0448f50518f320eea827c6350775390626985fb0dba14aa691cd2319aa099469e4991933e20341e089908dfb064c0bb43cd85d60f321f3c41d0df903161f380c491d7065472047ab82a21eaa2f4c1bb0bd1229e46c88a6917723ac45d47518caa48220d9c1b30ea10e662a183988f8719843e147618cbe1d823d3c6530f4d02ae07c80aa9f0315b47c050498a4a148c122800f09910d760ec835c9ec706bc7b1476785d21d9a823c3072409148617c9200863f0c7c290446d837211b2822c1bb22d540f64248cef159933fe1f48cfe99e32d2459c83c110d931266e78c4919e140de87f864d15f5373614b90c901fd355e0a8879117fd30361f28d571b9915be2b784e30e952fd63248bf488ab3afc22a4a6b981a0a7c535503396c228bc1528acc9e7303540d54c35883e2d223c9c1510f2523e600b8139186909ae462826b11f12ed617b88d78c9e3ce2467cbb51a81223e4478b3084d7235c47d826b119d40be24a902e8d1f231450482fd1449034e069868ea05f1c342328467121540b64ad897d054a24c2815c58f23a93bbe32e81d906da074c7774cf999f206b245dc8bb218225b235ec2f70d79409632e8614a02b158c06d50138f463a542f781ac8bbb04cc2ee499d863226741885003887e11da76fc1b1043d26c64b98979084225f24d5c5d11dbd269e31a86148bbb067c3bc81310bb922ee17b82f51175268e32a832e9337266c4d189b7083a269a4d1c9b1083626aa4cdc9a31336267a800c03117a13ffe91b83189ff712c43734ff5822e1eec88f4fed9f1a0f5c742435d86da0d724d8c4211337107c4cd48b992d622e44d181a713613f860ae8b5a9fbb1bac7314fd1888611da68bc38d008e04624d6c45f135904de09b844e991f323c1068d169f77066c03980fe9f5b0544914817a85db0bb446148d985c20be446c4f8587ae33f27a1cf4317d53e0616780d504bd3da616c8135149a0b527aec5db214d088600b8076813b02741104f599e1238ca7aac25b20cd39ce7848e6b024239ca5abcf8701cd1f263e48b57169211844824f4f87121bac86e4f4d9c361acc00883828aef17042bb4f438f5e3c222cbc02d18f10dd62cb83749e7b0c940d54b29899a2ca26d2c65d0aae18d48234b2989be3b12479c02f09211a9e59488f321f223ea231c04708c636941c14047808e03f41c141e189be1a9c0f04f2d8c56400278dc4bb07053c2e5598a1911da2bfc0d38b029a3731641078c5c8d971b2c68c4c93a2ae324c1068d1a955318f40368aa89d473a8c3ce4d039a06083c682434380f20d0a77fca2f095a282a77ec50f03593bde64882111a313bd600583a295a734e464182111a192a4e07e859c91833bd4460494f929e2a4c1778ad29deb0be418282ed15353bbe0f58ed69dbf197430848eb85e60bfc18088ea9daf148c29287831c253b4e2fb85030a5d3b3e58189d5160a2acc7dd8a9c9d8b404c0004ec398823c92758c03322d13abe03682089d4700bc08e4cff989233fa3d7c02f0f5d17562ea82da9833306431e4e958f4616da3c5c65d0f1606b2744cef70b7216440f74531810a14c2165c50f05953a162ed90848bbb1b742ee4e7d8cce16fa73dc5c11f4d39e60ae85cd0dbe00240464e7380520e0a3c5c6eb0702164c3c542cb85960812550c5c91d71223e5508a67111e2882206c40d075e06aa3d9c6670f6539c61d786de9cc700a41c04e3d8b8215f4258859c9c6706f40bc4e2f86ba130a713d00304b531a62fc8c689c3b148c32e85250bee384e62081ac9c1f18cc16382969bf310ac6164da5885604626c7c02906f936261c4838f0852441260acc1515f1361e84d8c669aaf0fbc3e34d138a0617542644cf99e9e165c2644b4396862bd21bac37509dd33be1e08ac4993f117c57647f58fea014a447c26b165d))) (q (q (ReplayFast.packedGroup 6 0x27ec176892e9193197c23792308433232449a882f148a283488681af0cae0be410c513780f624ca119c233215108be11782489e732a9489b8ea081cb0f6c2968f3924ce00bc8d6907120623ba40728fbf24c2420a3cbc79714514986017808d00c2058c0b892611ade04244a98c290fe5499e79c902907b614b4072919f210527c64f88b3ea4c70ab4789519f915e497c156825a9e73498c07580ed03760f6c296800f1f7e09243b492651f66467c703920102fa17a409781e51e71467e931832920ae467c1c75265a0c6160407d8682a4c7487437e868317fe04bc43e81bb0a5a03947df8fef0492359c43952618376003c6fe925f20c603342c080ed0262276c3de8872a4bf34ec6a4826719c1472631591c8950f106c543525d836e20a2855c1b72155496e26a838e9a27344c16c5259a05e3b4292bc1ef03e549561c48fe903e5494e6be8256a4a339d4778823493af275c56743e19ac60f846705197832a465a927c3710a8e0ed2039c12f00e5493692682589c47140c1928e231ed2493619382870db9492e210841d16a1433e36a90ce9207240c65852499c3e0edc2a38380a3ff47fc51150b38dce0d74859524782aa05e286cc3b5076e010486c5245838e10c408c4b15a07204cc58a489588ca4262095c12b1129390e7218d5281a7100c20080d2a4371ef41dd4f5f864a095a6c7c4e91ebd215690d88548df71bec6c752438cbe3b5219cc3390cdd27ce2c389f2a437486c429523f84ae15b416c4b9f80d202c602180b0912b22544444b9b973e2e9422f8b9a912b227422f889486eb0dd467c52378ca61692919c0b50e0148be3e38afe9d2b199474a522d9b7222bc50e416d82da0e2262ac027005a315261acb4d186a2d12914c1bb0f222cca912c5fb244739bc2be521f98f638c47f44b159d7e40e425e8b1486b30d6483784e30f8d48760ce819502ed01de0358076a4370efc1e2884aa4270f0c56b520f875a0e228f4d1e903591ef605487bca41301041dd4dfb9bf62c1a902c3bb01523a82900c62d241d18de6be8636a3df2acc17a88ec9dd718ac77547f1877e1fc289fc58718013b6e89f903484430f4c75c82211db51106220862e9f9712047e591eea3ff20ac1e28a20a3fb059c08c51ef82262ffa8f5c1090355059e0b3815b035547a61ae854ca3af15b436a4acb959a116456542cf83560b3c679505b84b222ba6efc5cf23dd0dd631a83749b9f35bc8eb8d52956302d46424a4f8b923afa520ca4f1bbd116e523845b1481293e911905b1b9d28b622c8465149d1e5e5168459145d0bae3cb82eb05ee0b7c55847978f2e284a271cf3b1082138a6efcde71ba20f7c6ef44e385aa0b4c2b584e2973b0f145ce4c9f993e2bda8f0c58104b603dc08c51df90823cec3a551dd9e763e828ebc3e31ac524b612c892d0e1d243e3fc87f70786243a8e4c6330c7618fc67c4aa58a0a2a9279ecf3d04b533ae675814519612e3e1e28b8ea38b3e7c7b251b98f223b028d8c16316fd469e0b5815f0dbd38fe71f851e996710d41c74c9782e635ea541c65d0fc6184252eca5d13e20a9414f8a8295f7298c57d4b8d97162e3463ecb1317012b8e64b8c7c94bb27c452e82a115c5325e64b8cb2a33f03ac076815b0ed22faa8cbc19d03523f728cac401035944b65598b09054a286246cc8d9225a237a8c7c03909be1a128c5c87100f624125b1d02f23d22d8a8c4d02f10e12e7e2328459173d2d0e5a18a3314260a8c4fa51879062214c152889a93e328cc50682a313e146160348bea95d7259c4db82a312892a1e543829f15d5030e01481ab018602a400f517d805206ac034801e96872d0c14f82a5151545ee6208f16a2f306d435e498592662634404898512ba0f9c4c1516f95662bfc42d8b0916020f9c50c516d88ce12b2535ca6b22d91f0603487c0a2db28cc4f782a3141145ae08591658b9a3c828b1c0cd0bd9455e74285111e5545260068aa0a28f101468e469388021a4a837c8c120dd446e29d848ca11f17cc396453b848a003c29d853d09ed2b6e1e08ada8d43193484786a08fd3346c63241df836e1a8201fc1df007d1a3e3f4911b0fd50c0e181868e9dfb3f7c77e887ea28b01ac1d24e3f9c7e0d5a7ddc1a31f7544de03581aa975f2ebc2f786eb209126260b9887a930326244c083c11011253e4a7906e89570d5c25584cea11334e48448d2e8d0b1a142785135816a3282705c5c907a50a6e705829b1122107444d512b80120e02586c85f16360f04586429b8842106c44941a194660a6c0d051198582047209fc013027d443647f807b10d9442e0b8808ea21335f412d510780661242880c5f321f338f40d650e7838a19ac1a050df82de05443dd442583aa00bc0328fdf0f02109286dc33d059606b24cbc65b1f7907fe0ff8234834306845194813936e265c40940d381a606aa6b3c54b21b5345668a8d66a1b702bc11a4d1d835a1bac2ce413f802204fc44047b7992a1edc68e5089841e34324c7c98f1a7130168448ace92ab0cf419d82cb180a41f44aa81ad052230624c7c98f1a5d265e1e08996a1af134c1ed857ca1a7244449e50cd8452437a68acd15041e35026e5c24510551be603d86f899ff035416c4cf39afa0972388c6670e2133b63cc83b491f719445d0479794060b94528430391f62b0c18188dc87d733cc3cb83eb19d9) (ReplayFast.packedGroup 6 0x486487480a5149a12cc7f9404f848a0ae411c8e6b038604841598319133a02fc04f8f09022637c415680b3129645341c2804f1c9e410c18987c9155d013e18783190ba23ffc0278d591ae63c7c34387c90e5240646b646cda272205472c83f39172161c32885a50e7e1ce436686c107e63e5c07088b089e7106421b88ef188e448427984170362160c60045a78632106412280b31ffe42a411984bb098231a42c1859d07ea10ac20288ef224213cc5558d870b4d416e2a88d74955304345548640a0a3159406a50059c8639c24cec5ff1cde3d4a307c1751746267431886390c1d3f2e767896e9f173a3c6a9467b8c623e2a000c67b000130561718ebd06052a8e17982ff11b929a66a38551154649045344a8d853e0a945464b419da23052594c551165127de5a089f69ebf0c3c19282391bbe44247ff82710976130c0f94e719aa61c0463346a78d4e350a66ecddf0b01252e1228e70915333746a242e992960ba44544f1b840608140088f1a9e9b00541c04ef798f608d46b390f48df73c2473586fa9ce3048427f448da00a0f6c2464de3833e06746be910286273e341894ddf897a495a671cc7b03e5335e2668d748baf3e3475982090bae113260dc8af175f0bb46a44b8da47e47825c4c21319212b6677b8d70850313540e841878502061a027cc67009e356212fc1ab1afa097a0c3d0cb1f7a061a553c12f1c0630ac6e94a7d8b0e443a4efc1a11dfd257e3df81691ce22e8a48dce51050e1bba438c4e90705215642484ad10e1205649f84ad12891cbe4dc872f10291b9626d83828bbb023c0b58b7e80af0ae42ee805721ad17761c784310bb908861108eda8bbb0e3c2ee805703e23f3c15980e504920e2430185f70c1a1bac2158115021a044c73a81ab1836359c11f87c707b631b22eec38f00ae3ef415985dd06220c64192813104920e242158e750c81177602b80e4891b3fac2ce8e4085033fac1ed90c30b3a305a0e6c85515b20f149094057871e10ac15682b904860e3c21881cd0bba149429183890aaa154c0f8829d1c22015c2be8bbd0ac6335a02bc281091a17dc30680570f8d12362a788af1b1e393c526848d19c6378c814870f09be2b8c5c48bec85032b146ef82810c26015e7d6832500ad0a0620c84571dfd073615682b90399015e02b830e839b0a741c7841904860e241b48431039a177429285230aaa154c11d8515001e2b1c70881b505022ef40c08baf091a015c48d428184760e3c20c85dd048610c4514829d07120da40e68ac7036a154c08a8e1112be0b7419686d30e121b0c6b98d5318ce009c05a873701ce1b9460b86870b06014c01c803705020fec53e495f8aaa154c28a88af1b1e2934246902913be246e43689d913062a9c04c910d0c391f7e188905a8bbb0ae41c784311ebe3f5c7d38fe707120da41c784190aaa154c11d8243053a3844156842b022a16747a6891b12be28bc8288a2f1fce3f5c2ce870d171a17740bd8fcb0fbd257e256895f171a41463e38e4f07a622bc7e5cfed06212e365c681cc92bf12b4519895f04ee292248dc42b0832115c48d831104b23f2c45790291d72222a7afc38f08620e3c1c4842b048608ec5638fd71f4e3f9c2aa85531e9a3844156859d1ebe246c7f692609ebf0c4412c88af1415235e17d88d6839b07344264a4d9ebe29327e1c08f005e46c2227c3a1089d396649784ad126d257e41484ad106122163e487f89077257c4b341cd911220ec44281cd1cb13eb62e48d1c890b16642424da187ca36827bec35d03dd3d761c283b68d23497450940b9836a1a4405c4a2f945e28a42328a34846308c46044b9d96d2243c6fe8325090516be03590508a4f401429385af0b521b72516c45908ca2e7222dc45b145a294422f8a4a9daf418c6fe4c25864e3b5a5b4cfc324bd2a6e20c8b6892b3388486c43eb88320faa12fc06d04bd09561eb82548a172a6c4ac41ff815a3df2053c0a703fd08ce285823296bb075c5ae4c2183aa3092243c487001d118e231837e8ba70c9461044558ba6115271ec62b1c793b5e32e8ed6991f06f47d64bd383ae2f4a3f9c02f0fe51f6603387d8959704f47ae440d8c7e10324f8cacb158d095606b8254830f24440c3866f184d222e56289f090f306dc84c445b88b6290a2c9c5931d8d08fe445823f10f12c560f989959fd20e324c9cb15096a3afa487d25f0b0237f21b9c3732435202e4ca880b101e0f0c4c947f9991e350a3f8c7f9121e0f143fc87f1121d08fe1e2823ea27b44f462e52698f5205f2933c1e70469453e0f88d670491451e86681ac95370bcc1738301153533fe12d8cff04b1200649c8801078a24da45ac8b505fe0bd44b348b5916a0bcc4735091a12225a285bc0cd0b02475c12b4fbb91b2453a6fbcfbb052d36e685b8d668ffb1ff442446778c0217d48a3867699fb02bc12440e581ca3de42964a93a0ae3842072d0830a5a039410cc2b30edd0396072821920ae3844072421987b637f4918858081cb499c08e82b3217637dc74e80e51fd60f6c296851524d2086426a852b2106197c9228a930db9086610c8cfd1b72393c75e82eca4d3499c6fb83db0a5a22bc06a925b03a1499e93384312105499e21883db24be0acc156811504920ca44578873015e4422930c3d30f8d035612d825901aa3ada918c1f3148b078c12442ed914e)) (q (ReplayFast.packedGroup 6 0x2ec0e18677064e180a33bc42d0472013c05d81c303e607641b6865102161fca328c1f318f6070c122811721f646fc27f460381f61fcc93145a781b6070c897804f017607cc0ec836d1e85118626b836281b70ae415982ad021a013c03a84190386091406d80e716b611842bd8de30b4e352c27982e314d235122d3c0750832091416e8a95061e04f43e48d6b1ada15445a08b2c88c3036c23044f3918a24c45048a211dce2872230cdab069702cc7384253915e2aaa0c3d0d5009d036e797804f8832070c027911f017e3c240908ee30146037406d8f330862061c0ea81f52152144425d84b3098211544768b0113aa2bf457f8b031e9611841e586b6830f036c218804f0866061c88f8ee3038602fc0518e6b1e12090404a825318463dcc1228eb707b63b5c50c4253a4863dca0c3c0db0862013c219911f1dc6090416080b304a61d4c76a8e97030d094e1a5902d1a75076e0a88d1281b7013c88f8ee3038602fc05180a10242036c85484bb0966158c78390dc81b7094c0e180bf0146028404f804f223e3b8c0908e6b1e1209040f980db086a10ac04a909300662d747ff84c51bfa2eba06dc04f0386447c77180bf0142094c0f98241014639ac784824509e6074c0ed91c31d12036c32d8eed12220c6488944f38482094c0e180bf01460284027911f1dc604847358f09048a10dc04a81f3231a13cc66e828d16ca186c2718319063f180c18f44f39ffe13ca129c04f0832158c21a842b038602fc05180a1013e447c77181211cd63c2412081f3212600cc5ae8fff098a324c2b48dfd01d2130c1298f528ad30bb449a8937114a3b9449745638386252a279cdfd155513167ff82d28897368c6d48ce48877084c62e43f380de0e8a1dfc1d906da3c4c76684c2863f07641b686dd063d0d2e72191270e0230421a1c44b07490c7e30185f7182e08b48f44313820e445c21b426b89820e8a074c4b101d1076e26990d30e9217ec2f781db03e60d742d481d906960db436e41db886e3ebc2be8e391bbd036e7448997098503062bd8e6f0afa17c425890ed184d02562bd824509a639fc912406d80da0b348108cf2809f043408981c3055a0acc15c823903e202fc7848e6b009e02549228427018242a4119863d097612cc260850f07f216742be82d707a606b412d849b001a1aac91740c1884e3c2420c824501b6115c24d80c10af6421c75b868d192625344b9894112ea10ec4bb40c182a2070c05f80a1013e04847358f09048a09ac28a8f15006a007c06081db125a0fe475b847e83b7390c16988af01ea30544fe8a09118a288c3ca89ef13861d7c0fb86af03b60d0c6c2426b838604847358f09048a324c07a892d1d6e0bf46e3905b12f503d6457893081b73c240e184a5248618a43a982fd05b209ac6758dc4812b070c05f80a10242025406d90a9097643744a540db82a2070c05f809f0142044c04a8035003e04847358f09021a0a7412280f506260c7c45780db0af617f42f885631e9e15f421b90ed23290c7e727865101aa12f42b490dd22b90c4e22b841915563964215838921ba324c88284bd0cee3ef207ac151038602fc04f80a10226025401a801f02423c2408680f506263ebc80a857c862712c426990dd030f324c4b740f58386048412283131c9e47743e38885227102560e180bf013e02540908e6b1e12043414e8419048a0d4c27984570b4e061c35990a90c7a12cc260850f07f20b5c125825b001a0d9421583bf146628e407a84ad1186283c18f89ec877f13141df83f310290efe36688b505fe0bcc47083bf21211b366e4914b1229131689c84c5117212b417f88e2830f169c08981870ca23adc06a905f04ad1946337847b07f224b22d3c4d70af617f491144f3838602fc7358f09021a13cc854863d096613042878f230dcd13ce0e180bf012a04847358f09048a169c27984d71f5d13ce14e86510cde24b47a28e6909e519468ee824b06a6106475b861704ae00348b4842b0d9a1944469909a8ca3254c32888ca8d9b1fe436645a78386048408982450b4e15ec0c345a78386048473582450626135c91284f399264532189c1c3024209140c3c8af0fa9013e089810d05660a7418c804f248649142378f0a809f013c159830f063217440e180bf014204847358f09022637c411c810d05720ab414e81871d2e18147a783130586169a189ce6b061e0c642e88f09048a3ffc72784f2830f013c15981c3017e08e415c82ad0166061c85484b3098215f48024187861e0c642e881c3017e02840908e6b1e123ffc72783130f92252c7a785ff1add013e159830f0632070c05f81211cd63c2411c82b9055a091439f804f09aa3c54215818691a728e422c80f48ca32474328846708b20efc486465192421944469891fa1ee239a469c32f0da61afc39d826d0ea20384469491d923a23ba465cadd098a196419786d30d86232c1df8a7491972e0c7cb8a8081eb292451d89f51196271c5098f9701ea06c409490f2922b23bc72d8a6115f22ba4577831f11d123be48f8af3034e2e6245ccae1098a396c89944c595be24545c28b8114fe06c426248b1886e311c20bd1c9082d1cfe2e8810d022609149219245084e126c1af84b1096643b485485d2809f091415c82391cd6070c09082b30632267478480bf022637c4156804f0c0a169c23c809f1c9e) (ReplayFast.packedGroup 6 0x91405986c70a5902ce00d81c3017e027c78480a11aae028c12280b306860c2c3c78dd918ee41d46ea434386223c3c2398fca86532ccc7cc84bf1e990b4625883be847b18b431a8610809f006c0e1804f086a1d1407680eb030e006c21a874501d603b40e1923d14dd061e86f80cf8fe639343c940a587b63fac5ef404f8036070c0279123012a03b407584f514de03e43d7848e812b006c0e18ff4809f070c15982ad047207c402781091c22025400d80eb01da070c53784b91e0d013e00d81c3009e021c04280a50dce12e43dd8b3316b60e1487e84b6814b013c05d801b1bf2070c12280b3071e10c408686411fc21a0c5e3812d0266494c64783d50cf20294246914d0faa43bc1798358814b22bc3e3909a809f006c6fc81c3048a02fc88f8f091c66487492280db0036070c05f921d1e1238cc0908245014a24b4161830b009e11da052c1c3017e027c00d8f091c6604840528fb308ee176c0278207046641a2052c01b038602fc90e8f091c663a5c88f8121048a18f418886c70f6e4532027c5db013e006c74283d71eca029487484bb0ba5006e00d81a9038602fc0278bd92175025605d87f28037006c02781c3023e447c47588f30239006e00d80951e5e033c04a804f1c76006c0e182d11e323a740c3823c85a302540e180bb11e508f615c82b3009e38ec0e18f9902323a7407b8b8d182a48b42bd8e831646233c50c40cf812a006c797809505720acc0278e3b0036033c60e823d02122d6a11ec065009e0c64741830f0ba2070c7cc8b23219a0d2c6b440cf8566033c6f980cd01963ffa067c04f05660c641878e3b03863e6408c8e9d01ee460c8818f8515fd025616881c3009e02fc7848e3b047208f488f80cf02420ae4159801b048a30546a480950af6324c741897085a3013c15983191d06158c00dc04f071a0e3c0e18e3b0566006c01880bb0922046416880f704ae1b9c26b830f18350b4601882b3009e38ec0e181191e323a7407c823905a2131471a91e0819f42a48de863c8037013c0e180bf1e320e3c01980ef0036027c0508b5d1e12447c11c812105660e3412290571e0e12c42598e732152033c7ff8c930c5638a48a642ed8b7a47542bf42538dd60e0211ecf1923c2033426090a91719036e302833880df01bc1a18778818347bc50c404f809e02ec06d8fdf1e86030209ac04903e5030602780db00ca433417691bf018210b407e842b084e3b8c7ef80bb0386091411c82ad04e2306412f84b3098215f412940c1848204d402780db0182070c7668f130176061e11c827117b6130479e4135809e03040e1811701f23b3478980bb03863d7a060c04f01b601948668fdf0176190409a80c1055208f41948c2b04e103060e1926309e610c40e1804f0176036c03290cd1fbe190409a8463183a043417682391fde11047ea827121fa003409e84c10182061a279c04f01b63f7c05d864100ca433409a846305da312a231c04f01b602ec7ef82ed0062110608681d5038608e47f790fd15510d2e2ff90f885db013c06d80bb03860bb2194c065219a08f419f92070ef10bb686a823905a33f7c03282711f0612ec23141359fbe16b42da8c1305a23bf206dc13501b50ba655b8a6505462c7209acbd9009d036e06d8433084e013c05d8241026a3e1c0e1926300ea0914073902307b614b424692430ec2308c0c3d19f030d04d606d84330862013c09a81c3022e03e476692630472090405d81f31ebe377c1df8a6b1e7a03a484480f4826b070c931823901b610cc2188427009e02ec03a810d21aa3cbc0738b5b018204d20c3c1c30c5e0ca2060c2450ea603a476a83810a86030209ac04f01b610c40598f2f2009036e09a804f01b63e1c05d81c303e607641b6818711e60ba20c3c13503e607641b68239009e02ec0c3842d1e86070c7898650830f013c05d813503e607641b681c31e8644ba09ac04f01b63e1c03a811301ce04345ad8245055a0acc15c81350856123405d82ed038609140c380bb038609144578f8700ea039c1ed8c6d06532b1451442ed9f0e01d407381c30166308c18c830f0c1204f431787c70f9235ac6e88c75177e1cda09ac2b905660ab402780db022602ec20c813509e6070c12290d7115e061e1ed8f3c826b0acc02780db1f0e02cc18c86092009036e02780db026a061c17683890176070c174802f0216173406481f303a6012400f42ed86520c9c92a42e983863c4c11c9254830f013c09a80bb047207cc0ec836d1e8600c40e18ffb077d04d609a811301b610d402780bb0832070c05982ad056607c40c3857b215a352c1a582ed06b2229c46c82e885db0bb42b487e91a0a351c5948d4486b336ac691870118b90d2e0c3874f009d061e15982ad026a044c06d842b086a013c05d80750832070c0c380e70c820d2c22b83590882222a1acc07501ce070c45792531f02433a1a5c61706b235220c3c1350226036c02780bb048a061c7829023233e1f5209ac33705ba0a7406d8435009e02ec03a8419048a02cc18783250c8204f409a87c9030e36ac7388a951dfe35ac6b6855115c22d044774187a0c23d7209ac337061e0c9406d804f0176190409e8135063207c411c84350b4e36ac0c390dd01d20d2a2d3c10d0386173421a824501660e140189001133a43f400f87c91ae6319c6f58b290ce1036e06d85a7009e))))) (q (q (q (ReplayFast.packedGroup 6 0x7ac8bd45d590fe3abc0bb43999d3a2ffa100c39904021d122ddc1310fe9080615c8200887b3b1c42085d4840308040dd8131073203b42868e050b7a3a9474f88f8840306ec1928131073203b4286843d00ca01a40fd820112ca276c18585bd03e63ed4261450d8036003c3ce443d81d60e640988173081e143421e85bb0cfe03b40dd801b001e07ec3ce45bb826242dc169450d81da03ac1cc8131064a06ec00d800f222e276c44087690f7a302475286d4887b198c75282d71c1216ea1ccc433003610d4007839901d604c41928beb01da1ef48cc4399885a10cc21a8131064a06ec00d880d087a14341cc8fb308ee176c79591570736489c7e2872d182610349088dfa8733006c40685d91f8a4834219850d037620342ec888b08ee006c21a842d087a3cac1cc8131064a229c45282b11e25229e00d800f096a15942418bef07621902452c325086614340dd880d0bb2222c23b85db003610d4216843d1e563cf483683b118263b02445c131061611cc7748177230208ca2ecc50d085a10cc21a8131064a06ec2ec84770cb617447ee45d9901a10b409881bb064a10d473184bd18f6445c00d8433087a176c8e98f3c8a1b006c0dd8435086610b4406843d02620c940bc817b0b5a3e34183830b0bb2143463d8e63222e414a286c01b037610b421a888b1cba12ec28685091e261df63be81f291171efc92483b523e608ba2eccf8d1116176402682328bb3419c2ec86351cba0ed2445cf8d064a31ec7318db909763f9c13890670fc61b3221ec131064a0f5c7d9843d0b5a0f5475c85db1d0a3c3425e8e631bd110f61eb8325200611dc21e82db077208cc7318029097642a49244233876a08cc1db4885844a07ca406c433003610d48cc47f99f8a21723fad0ad05b51fce00d880c8fbf066c0cf8c188d8f141436347bb8aa234da18bc31724bd1ebe825925e814f13243c680a68f2b18ac1438a4c8f27181c5de8fd71fce14047e384d30e7e1cb23c0c7bf234e023a3becc7b1f8a0ca23bcd20520691d868a486e68e7f140c5fb4737a3a22c8a37dc77518f51b36124833703e51b1e26a852a8d57044435546b78b2216e2357c01b01d6022a355c01b22d51a3600d808e8d0700e43fa8c0a8cff006c12441218046133405a81208cef134471f467189fa13ec6c54651835a1cb47bb81808c8719742ab460f837618ba301c3b51c3e0e1478c45d38c5647da2d6c00f001a004c81487e48b4f169c814825c8b4f491c0bf456986be0d84258912a8ac712ec2598f7716b1150e0f282488a6f092411581f28a631e341244529816606aa041c7310105143e17089fc89eb18ec32192011c820d62279d1f50491139675c8a40898f04f47428517035505160bf8145115913167278f8d1f4112fe6ca8d971b3241746c944b783b20db40e99094891f2ad4423448d8a960922231d1010af5110628291e48807081c7ff43cf9f4a451a0e7c4fd039d0de601583cf1e910bc61788f1086b318b44d3434b876a0eec0d18f38868707543c08342868b03b407581d5003e1ea48c243438412081c3b4868286533fa490481ee850b2c1c42d83c315f9082e4bd8807078a25e20e4d13d1899070e28782068293381c75a863c828b05140a48cc0828b33a465481451b8106a60de9216834b0dfc2118382830f239448f409389ca024a090c551170d036e142806d0355033e59e8f4b13b902fe45b89688167100c63640a1868a19fa027c40b09d2159c2ce401b817e0284059801b01d6013c1b681d90c7218c40e1824503e6044c15c857b019e3f6486b8614819f15ec5fe8325033e0c8c0be84731e063f245f68be912a20f7c5fc40a1817e006c05080b3009e18e431880eb1fb2184c1928323129e30a205fc01b009e067c0598bff00ea18e419286430c620c9c19181c3048a42ec05180e71e5e0e1446a8f051ca646fc30887df0fa902ce027801b014201d404380b3009e06940d483230036028c30740b39c2e039a051c07516ad0286735804e813f05648f54095968629740d08421150d013e027801b038602cc04f809501da03ac0c380a0812b006c760811d012a12fc840409f8166013c00d81c3013e03b40758109019e028609090d114dd027e0e1804f0036027c04380b3010a0ca405185b30af63c3c21b80bb01420544298824506f213fa051c0a10386013c00d809f010e02cc0428329021a498c05d868324a622bc50c40a18386013c00d809f010e02cc04283430651027e059804f0036070c1228121017e447c7ac90d10142438490e8f190df6336425884bb09d22a54216842707fe31a406d88b10036070c05f921d013e028c1058121048a14a43db89708167006c0e180b3010e07241a580eb030d0d2e89180948393006c0598085010e072407590df0f5e3934089848f02a248a20e4c04f0166006c7978085010e070c0e48b331f321d1425c84c70afa14da1a1c10d1fc10726086801b0166021c0e181c902a22d6c7f78bfa839302cc7f0801a8167006c0e180bf223e027c05080b3224646e2059c01b038602fc04f8f090142355c090804f048a02cc08984f502e607243be40b3809e02cc0e1801b017e027c78480a11aae3d6478a8f19152a09141b08007001a158c7878471084e0f543c78de48167006c0e180bf013e3c240508d571eb23c6454a8337009e390c00d8f591e12) (q (ReplayFast.packedGroup 6 0x1443b0478180a21e023e0c0510f812aae0288e7888c70144231465180a21942307c0510c1d1e4e028879292ab01444aa43cf80a20f3a0a4c05102910d2e028834a84a7014412940db80a2036a1a2c0510689029602880a4813f014404f406d80a201b2554c051220d02ce02880b2954f01448fe4aa180a2494a4afc05112bd2a560288aa6950f01447d6425f80a2097a540c0511c39149e028852681a701440694a4f80a2293a0b3c05102cd18de02886368c7f014431f437580a20dd253fc05122c529d6028908e94df01447054a6980a22f1a51cc05116fd075602881d4818701440614a1b80a22c42507c0511a3928260288aa093fb0144679413f80a204fa4fac0511ba527be0288d7c82c301440b049ed80a22dea4eec051174527560288c328893014422449c380a230324dcc051182d26b60288cf8934f0144809499780a230622bbc0510aed25fe0288f4e92ef01447f0493d80a231a2495c0511cc522ae0288e7a910301445f5478b80a21e2a3fac051188d1ece0288e2e8b6301442d8474380a2304a396c05117711c9602888808e1f01445f346eb80a21d0a014c05100511b7e02886ea8c4b014431246dd80a21cb235bc0510e1d1a9e02886de8d3b014436e464580a21912320c0510c8118f6028863c8c5f014431745ed80a217b22e6c0510b99172602885c88b8301442e0453580a214d2261c0510985124602884908c6b0144392448380a2120a1cbc051072d0d6e028835a8193014406441ad80a206b20d5c051035515fe11390e28a53324c40544c780a2322225bc0510a510bc61f78ce08413082415c85b884130ae410440d581aa352a158c00b1c31082610481f28557103c1244209a3aa10cc21a801b001e08243cf885c841301448ea84b7211e103c0f3867e81170aac207897700a2022c15885910b7215d477685650036003c1cb87f4811715fc77684c7209600340098017209a1594155840f129e092c07d91170562164400d800f0c6a24ac49e88db041225e44a58d47011632044a688ad12b60bc44bf46358556103c4bb44c7898e15fe155840f1155131e77682510afe131c25984b10556103c10082fd1366445c15885910036003c52286631256394435344c780a20aac20782b1238e10d44d9820105fa445c2588635096603ec00d800f045a3eac34e8111040e131c353d09d0d4d1a7617e86351d9a0b64863869c8557006c35b82ab086a10cc3d982431bf51ece776856500361ecc88b82b10b22006c100831922362912155c2b10b224754155899c8f670c44187825d20c6182c4cb46b785621adc3d9899d863208041884997837616b24bcc1951fdd25de88b897180362912455c591222e0ac400d9211148913fe45584fe92cb06bc0d88849803621224a5c05103762daa1f6c3ed19c11eae0dd87aa9283014431586330c760b648b142339f8a1444119492d80361c0e01891ac8dd3041c7f4469d990a1a2e00d8eaa8d0332546a482131ae908364968d8d041a332a103c051040d13461308267199d0db63a984a4814744344c140818d3a1c0a02dcf53071101464a080a317762eac05a802306da00e402886810d1639ac3748f3f016a008c5ee805b181e02045f8820d17d1020e26882110106409a4a0c01b0dd124de2698b6d0f121cb249ac6571dbd083e66f820f1999247648e8d50925f13041d2492d841e084c64e46af883e45621f2c6af22820f946ee492198922a6c1f78de68bbb2f445ad85dc923f01343778eb2923b34441078d3c8877313421d8c6481ff02140ab80ff16b5245600d8a3322aa47fa486c4c90f061b7430a48f9a29a09144c048f380d61ef41d148ef910e2b623efc16b01662f1a3b8c01b20ed188e31d8622814f407c60f40198032029a355c19d0fbd039e07386aa8c730e143b8437381ce3f0a00ac01506e50b3e31c82ce884b006c21247958c761e52472c0a922e108c602082308f9f006c83841638a0e3be2044c02f0112058c07387ce91c706e400d90aa8957133425548d9a19237da349c5011c4518fe3498aa083ab07548be4325864a3da2191c32321b5188e31f8e3c84f3188c13c437380120dca46ac4c1249915b65788c9e859f15b416748d381ce4592467c5c517e920de14f88369197288450d8aab0782372a103c7c1040d23160a881bb24d116be15c85bc873f0e942d7839e9187331c67083e5197d22e66b78ce107ca358a45bd09f1d1922d632f8423184d22c600d80e4914f324468c820d1a892296280854c8823104c20884e906fd1f960dd87e48e8313543a0488b957a0f1455f470d96c61c32420c66913491cc6334855717ce129222fce81049108fe11f888308ca117c0958b7307862e62357d1411bcd1ab63988e448cf700c483841cf8d5a073a318c01b00ad16de0ce8e032491125e1ae8328820f38e45e9810688c331ec6b3915f1ded0a5631a903b1a490a4e77882948207040c14943278cc63a220e6c1cd11060bec405419f82e2185a0cbcf5106b20d6a073c0e700363f3a073d01d048a1ba412280e70c7218c431f910b022616dc58786131f0e2ff40cb8631094a091419283270646015c35d8497111d039e1938e0901ce40740cf801b05721abc7ec857b0cf63e1c02b40e780ea1184073419f9fbe067c191816f1ffd060e0c189ad1371203651989f90546285a3fac4c90bb3) (ReplayFast.packedGroup 6 0x40646ba40f984ae417c12c40c38ab20f4a01ec26b0042006c6fc8e9d180e2ffc07d80f90c1a17e4302803d096a0e344d29153141e42fc87d86cc807b09ac74e8bff00421b9c005830b03763c6460380fb154218142fc860d0c160c3407c8df90c5e047400d800f071a269436f8d170ae2180c5d382e9074900861f0802105820d7c5e180c2804309ac0dd803d004200cc0bc817f208a37e4766819d0262106421a83850c1e0a7443a83b711723ddc3048eaf061a0b74059801b00aa23e481e86551346449c56c8ad50da600ec39d8053155a468c33e44118fc6392201ec03d07c306ec00d80eb0b5900f61358e170dce13546bd887b0c86082430b84b5096202cc0dd801b001e0f6461783e1070a41140ac802907061ef404f8e1f03e6013401e8a57228623bc2d08ad287c302cc00d800f243621ca135c0b3018b11dc0dd80c520ae05e40bf8ecd02620cdc18840c5837609ac06280eb01da3c1c25884b3068604bc034835513b607cc44284c2818b09ac02680c5016611dc0dd801b02f205fc822819d0d563d7411d887284d703140598477037609ac1f08179208a0e1443a43e184d602cc23b81bb1e0e3c0c25884b3228a380c396888113b606ac08485bd03e6130c11b83e10306266c3898dac87c3450c4778ad30b422e6c6b7426b816611dc0dd801b001e09ac098817901d603b4781879b03561ef43db88f884d702cc23b81bb0036003c135817902fa03ac07683110f3606ac3de801b048621ca1a6c4350b7909ae059847704d63c0c0ac8c93030635ba135c19d018a02cc23b90451bf210d4307857b1171031605984770376006c160835f178616b4061c4b507b222e2059c3e101660d3406184270036031423881330f9a42bc38e8629222a1144033902904923ae47e2826a818b0f8406184270036104406283d52052030c21381bb07c210c4219834d082203143178a3f0036487419b916e88233c3c29640c589163c3c061842708620d3405983e1082205043c78f8b19c237940628dd48917030c2198f0f0af5117e7e2824888233cbc1b0835f000e3c546f8800b001a12cc1d283d50f1e32f46f08c731bb6375c05a83ab15dd0f86061824307c10dee00d916e822f0efc0f940b3818610c42138f0f037602cc238849b06f6045c49584b109d2151c398841105663c3c06184310166109c0dd847109360dec63d8db90cfd104620881a3069a3b02208c0c30862109c08b8c7b0c8207ca08bc0c30166109c23881bb09360d34219819b022e10441568a9488230d340cd81bb018610c4059849b084e3c3c238811718f60dec6dc819d23820df6159867e86f72c441bd853502623a4a059c0c30862109c0dd80b306fa18e48f6836106be06740978133001212cc1d2924886fb0d34061842708663c3c0dd837d02f242bc0ce862f082215ec3e3437d86fa105600d87be86fb030c218842706fa0e0425d85b7018610c4213837d021a06ec7c4871d003633f40d5441188622bfa059c1bb094a18a41a680c30862109c08b8a3f1d9a03e48408e991ffa12ec25e92490166114472e434d8186044c1a681591d1a0f8600d8431084e10cc8b7434d8186044c1a6801b086210cc21381731d1a45ba1a6c01b018603ac07688810ed21c747c48248866300240088b328187464c1a680ed01d60cc40b387690036030c7bf845e86630d34198817323250cc61a681091d1a0cc406185bd01f6068c0768f7f1e1e006c12483e10dce12d4932890f110a28cc8fd894f18050f861c780c2869b0d3406183e1066e30e21f0cf57069b472c061838f01863dfc00d811d1e3218b45eb9245069a19ec37e434d81863dfc00d811d1e3218b45eb829d057237e4124834d1e1e06ec1888c3f0062411422b84710b2610441f08d68882328a44c2886d168e2d3c563908b036a17145da434d81863c3c8a9857a85d3130457040c3a01211c417480fd01861052198c75323950ba68aa82e908220d3423884571e1e006c8ad832b14d60cc420e8b2710c2287c59081b505ee233a198ca331656219c59b82f7036a193c1988f371f6d0ba61a6832b08e2115c7878b17091e456c174848a891f0d3400d885f036a3c3c58f820113662a7c53288651439122e00d8b1f10be2c644b981b50b8a47443c288d688230d34195801b08220ae48b74411869a0cac7878aa6869b11c478784111436123c08e8c2d180e0a7407d8ab715722b0c55d8a5b069a122c2c4870515221ce410090791581123e2088a1b1e1e123c553ce05222215ec5358dae891f03ac076801b001e06ec0848aa70f7a286c8e8848e8823104450dc2b314352c46014837c943704740b98e8c8b2740e478c862e882311c42088a1b01fa105620a8be10b2630b250dcb11057243c2208c4711e1e06ec20890f10cca080450d80f900862a9a208c471018703f400d800f0376301c55380eb01da056c02187bd0186104425e8ec696232bc48aa90f0961f0ad43884afd88664742578c1bb1cc92bbe5f2803b1c6d2ba628c8b8a907720ec402490d9ea213bc4864ae1801e09243c68bd695bb08b41244ac598f208446664abf849215262a49266956b22b40d881af10090f961f28ce0916b1fbc47e83c3120d014602888b481ff014407f45dd80a21772486c051121924de02889368fbf01443ef435580a20d52398c0510e61065e02881968ec3))) (q (q (ReplayFast.packedGroup 6 0x6c00e4035910200d200ec12d003a069c826876b061d069e1848609003a17fc2b281a701160a74896842b03e6016c52281e91349069e304860b091200742ff82c31e620ab456988f90eaa295a00ec60900360072028c8ad12ba261c4998983064e069a00ec56507ba17fc2f981d7003a194436e84b106ee0a140288872803b1594244860b04b600640098fdb06120b0c2628e090bfe17cc09685df091a153c2a0801d1efa15d42428c1115b2165c1ef448d8c160f742ff8f3110e5121638988ad12ba261c49981a71305118e2028a0e87bb12147ed83090c1617fc2f981d7094a0f740ca848d0bfe17cc2ea86dd08c610141dd44858aca096c00b8fdb0612182c26285ff0be6075c1ee8dfb04920ee47e2906b0a9627d436e8d8e87bb14fc1bb86508033159400c825d0743003470b401989ae15940eb80190f12135c8d9857c81f307cc11d8f7c8033159400c80cd09ae17fc2f981d701f217542be86510b56047207cc5650612135c0eb85308033159412d801906120b0c26b856502aa182c2ff85f303ae03e41ee8249090a359c0f684c90926144c85a83a087bb135c30585ff0be615940eb87890926158c70940f9861203e200cc30909ae006407cc283051a0a2c1ee40198612135c2ff85f30aca075c00c84ab0dbe166407c84ee8957075c2b284d7099217cc2ff80190612182c12487890926158a00cc48500311226096808e87bf12ac8d28d08825b04b4185856504ba40a41ef445f844e080a1efc12d061641342b2860b04ba003400981d70fc90f762b281d70baa0a643c48adc825b15941ee825d025a41348148bfe87bb04c477483dd096606ec77c89db21590f760438fae863b17bc2fd80c7035a189426990c28333006c7e040c78abe134c2be80878aea021c2f7860902a2031c29187a30c4905fe7c3905702fd031e32d80870bde066430481510aea19442d8902b0ae606b42c68393206228042498c2119fe3ba478e86071e1e177c0a0831d1f0e031c1ee8d4d1a8625441ef8d5e87bb1e5c4f88953097e0a7c53683e907ba36ca063cd650f2e254c6de8db51b76031c6c8431d82a2381c18e41998ae615d40f68198810f0ae404341bd848a003c3c440878aea15cc043863b037a0bb20ccc01b09e5059670b800d2021021e78780870be606f42ea81990aea3cb42d88165073b006c439423980120044286416582ca48f4076850d073a1e8a114d1bf08bd066604385f30b6208a40de860b033108a604385f30aea15cc11481ed037a16c40b7811c8453021c0ae81690be6196c11485b109261ecc0f94229810e0c342b985750036003c07c41ed843612243c641bd810e17cc36e85a90b6614ec104415f845241f2043c201010d03e63c48248810f0ae404387d7010e0ae40a885730aea196c07c801b01da057c2f881ad0f1a1e24279415f82a2065c46281ed03e503e6043863b1ea23c3c00d80eb01da03e2043c08702e23d4429a8208810f48ac15c80871e3a05442ba865b0a6a092456e81e70f06194408e4087857215cc0de80bb13fa08e431c8239010a021c0de85a90c5e37341ac815f0eb518e632d91d51d4a3d442c8815f0f6518be0a885750cb616a4328835b0be207b4647431d837619445e7857c8203040418e462782021a7a307c1010c4d181608086a48bf3040435145d58bfe17cc0d6434383761f041a145b796ba37322d6c1bb1d9a05e22b3cc970ba5110e076894a873f03ec4a5419f82de067a193c95d053e250a12cca9b189224841788cfa82c309143a080570a0a3f9c7eb85b707120e3c0f980490aaa0c9c1cf891302c218942218e5308ed05860f98405186e16741d782590356058424e8480864f08ec193439f848a003c3a08057071207cc0248243058a1d04282838f07123f9c86e83af073e22047018318873f00d43f28318858b09143a0838900ae07cc2a98fd7048615541c7808f1fca39840b4815d075e06ac2048e51062108862a98525048a003c28289b90f4617dc4d68a810c1a090c11d82c50a2208845438fe9073e3a1481d830e873f141412283a500160044373825300ae07ca110c9b90c1a141411085671db60eec0ce8e2d22890886122800f0a0a14942fb860d150226e4162823b048626b41cf822111ca0eec0ce81951c5a293c50485ad08050b163d189ad0906363c1eb82c508a20e7a2dbc4d31649156600d880e8a6b122c3318245001e15cc2ba87890aad122e122800f0916156429a85730a46164e2f789368b131a7429745718ac218922acc48b0a6a151e33185ab0d3a16cc2698245001e15cc3c489a68a6b1bac245c48b2455123e1578a4c891708ec331824503e21efc74443e18e5a03b43de42e9840215ea167c6070a590a260b780e684d709147f2903f011d097e31982cf052d0966148828903e505de2e38a9681eb14b44e185b8808b11d44fe403d808a07a412f40218166006c1358021007a0b041af8bc31e2a12cc25a80f50c0a46643aa8dfa81eb06ec90e81771df63abc64981bb13fa03d201ec02104d602cc00d803d01d603b4781905702e608f407cc00f0c8621cc52b87bd1c3e2e9c649403d804206ec01e8435070a096490e817710ea3d743eb829d03763bec20c84570166006c00782b324c603e477f88af1eee1e4c47c85d5192509666f8802104d6182c3068c671ab235cc72586870e52) (ReplayFast.packedGroup 6 0x18343008607022246440d086070c0204448c8801b1e1e013c306860701ca37ea088c04f02220d44787801b086a37ea1a8c111003610d47554111809e183430381110343006c0728eaa8223183430388b1078d013e0278f1d1e1e148c292860d02a217d431291c91882154c30383eb0c02115c5ce89de809f109420685230a4a18340a885f50c4a4724620860707d6180402781108287118c1c441118aa60444699805f173a0682088c5530286415c3a48e530216044423c838912fe474c1a889130355050e668821f0286367a027c40d0a46149430681510bea18948e48c410aa60fac300804f0ec20e22212c2450c0e109421c86071942148c292860d02a217d431291c90c02154c2398a6f1e3a3c3c20c8607048a115c022910b24be339c59f4439881a148c292860d02a217d431291c90c0e0fac1228d3300be3284885925f034110960478ca0881b148c292860d02a217d431291c907d6103439b8d32881b148c292860d02a217d431291c90c0e0fac12283c707ef023c7558ca0878f3c3c21b43ab91c6488447343818af6338219cc62b0c6618ec36a85ec859f455442e4257889636a46d041c195a605bc844402d805a41ea0bdcac519bd03fe2a78df115aa449c56c803b09ba335c34240d78d8e44ec1da40bd8b6a0ce2048c0d72161021612b91d704b501160188e170089012e0d682c70bd901161c080851e5e00c40038df51f0e12cc25c8e5d0d1a01140b78091009602f40898dfc817b05bc0ab90b70226250407f80891e2d012e0cf84310095024677c84248097116c0b78619009609143ae87d48097420c8f988f8808b02146fa84b31cba3cbc1c0868d059e2f2c7ae8f870c2e3b2425c84b50062001c02280bd02f61ea402583350756001c7c38df5010a12cc04840bd8c2e02f40e090710757116c30c88f8808b2f2c76488af03760112167c68d010a37d42598e5d096a0e047978031000e0b3c0d18f5d1ade05740b482cf034612dc45c8e5d168e2ce46ae8439075635521c0c0851e5e0e042188478870302146fa84b31cba3e1c0188e17000e05d41c084771b4a08f41da839c870302146fa84b31f0e00c470b80070123125472e8d751ae602446ae83ab1ab102ee63883ab18dd02462a883c70dea19cc6ac8be518cd021600d8085006202440d185dc81231c0c042868d1e0a1f7c2388f871e5e3d747b287e310e5021679780910062001c6fa8f87096a12e404287030f7e40a47c881371e1a3ae43f1842310e5021609980bb017a021425b903b209e113a048c0312252023c04890d520c202ec05e806308a604dc2b584b6859f25dc0b48a38800f0e141c082cf0dee001c78a8de487030e141ff856886c301c42eb804c859f0e14797835f06c2001c258800907020ffc6458c611ac202d42a88b07048a216a02fd25b071a0e3c8e8913b059e3a0412483f700be46ac24f865f0a590fde296865f0c0e127a02fc2cf0d8e0ee400780e50cca3a5402f90730dbe141c92842cf9d063dca0c2c52d059e18340724183830606144cf4347868e2f921fac42b17890f9e00d800f096212ec2ec43df8aaa08821eec113115d0e860478eab06320c0c658808f1d560c641818c4f195a32a42a783dd194a13741d084a909e2167c26683df195d0e8601d87230e4e19cc2ad83f71fa6329c1fa83a087bf3f5c7d343dd847615ec6218fe924550e863d68cd31eb632c21bbc5ab0baa15cc2ba878c855f00ac0138c4c852738e41c184e90525031e7a880c71dd50a1e2f885fd0359040e0f48102843f087c482828706ee237c1d082af120209143f788c707ce23fa10fc37711be0e84157890111da1db4468821f083a23fa10fc2af12020f741d0865500361fbc0da821f0da623b4218870917523c9a1eec3dd06ee237a1eec3a1054a231a109cc7f1a12084c68243a187420a1c121890905720f7c1ee88fd11be0e844848773236a22b41f5890b05f649621f5c7a50a46149425e85931fed0f7e1ee88fd12120ae448484191886198c75288ed0f9603e21eec2450fde0f041d0c90922aa24121bbc3a106ee24121d0c243050f0a1c48343779ef623b21b2c24b0ddd0abe476842b055e0e32193c2b71cf90abe00d87ef055e24141b783c111f90abe21391d1055e45cc47642af803622d2143c01b078a1fba129cc3524962d5420d8b60849b0ee42308071079e3acc164840c822f08ec08b41e589261d0c7be81f283af299450e8a9f049a34b20d3c1e50bd1022608581110b9a003c073808900821e4201ec041007905160af85ed002e117c4f740d99a063422028cc8d0289007600e8051071e00742b284d701b20e8412d40d98aca15f42c882af05d9014606c808b01b215d430585f30c12159412d800d06ca3f6c2ff8013003a393c8368d2904a60c2416184c51c12021c00d849f091201441f5897315aa3fc45f9885f197623c2028d14300a1036600e860b0bfe18242b281d701b23f6c262830b06120a1c2b1801b0912069c24242878aca15f406c860b1c9e382426b83eb15fd036606c85d5050e0a340f941a7a2860b0c8218ef9067627f206cc6090036122409680d9003a159430581a7209a097406886c9061d069e31d82c30612069c56e8f34834f14fc39b91a12286260206cc59b0baa00747cd8e310e96182c2b280d907b23a9c1d685f30bfe1fd400890e8803b)) (q (ReplayFast.packedGroup 6 0x3406184d71e06059470b8a3f00161d5c07f8bcd0af6197430a85630032100a07fcb790746130425040c385a210ac140824301f200240618de905aa03fc38684811fda253c18a8d4281ff37a432e875516f201ac44080ff11f10b5614084790f9235ba061c2d103e610ac20c8281048608ec07c8245001247cc0619219179a1f2410f88f9207a33c46638ee72315030e3f18f2d07ae030c7928f290cba2a0c1cb8f7d0022100a168c0f9071a4462140c23b050207ca160ce6d1f250a067bf81c705820b441af425d848a0b048cc8a3f0ead03e6003824504ba047407c82c084bb001c8e840f981f208ec0f9838d1fd20024796811d22b6385479240f9801a37ec439838d06de094c0068fb11a66420c15082a501f239543fe903281f320e453883c514e5003607c8435001903e607c8f03023903e61a6800d801a2f0c02282c11be2001c1af84cb0b3e319c6b987211ab100365e185bc80130974140855509aa153c243800d07d614bc84285030dce002407c400d84ba0a042aa84d5001a16ac2a38588801b0974140848b07be09142aa855309aa415c373800b001a08ec24786b3115e20b449981c9016a325212ec3df0502091478a855509aa090c11d82d520ae1b9c6fa800b0d660d7412e852f0d2623544a788af120620b212ec24504761354373800b0d66415c0f8829d0486153c24385550aa6148c1ba82e104ba172c2418613115e115c7bf89de85c3121c192425d801a261412e88af141627fc1708d4886bb0a0426a85550aa617042be42d5850215542a982d50b8215ec82485ef06ba07ca16ac2810476090c1ef82450aaa154c26a851520ae1b9c6fa925f0012002c41689331416271451486b303e602640e481b5016a18744ff84e311861c3c3198f7d051a0b521efc28106930f7c26a83490a9e121c2318ed30c4a1b9c00683f503e50f7e14082430a9e121c78a846309aa3b4c31283df0aaa154c291860d0c1226b43d190570dce37d4004800d141211c436f8603070511c60f9829d0d520b7412291f3071a10644c2843100aa40f46788655065e230c01086d723161f2438d81b90931118e26a8ed30c4a15542a982430476118c54090b288c713ac26a8ed306921b9c00481ef051a419a1fac79506a10a0626a8f0707ea006c26a83db050204741598f1915c110be73a82bc87eb14b400d84d507ea118c217835e88c7135400786c7000e0f6c676887287eb13541af801b09aa430c1fa89c3137203921fac6c709aa006c007800707b633b42318feb03e6041c52283f488c7006c00784d51fd61cfc363800707b633b4861828105662b843a18195050a21cc0c28fb888bf0194872444f802e019444b43258ba2384c192444b906e211a21ccb43078a10e221ecedd0b2a418a21cc43914c228541508af888732a344fb440986663a2c47d43ad8c66383c53f829685db0abc62f8023190d0b1600783eb09e509ae25884bd0b1a0bb212cc4d70aca06f2123c2470aba39dc3da83ad0aaa08841628259075a15541108fe7048a023c162826b235e42044ee426b875a09140478555044240a413582c50aa6122c7f28247081218942238f60881318cc31f903a875b1ed421c83890a0a14ac21c925b07b614b473b8e61048e0ebc1d689b90036023c0b487db13ba0c34204916088731ed473b855d048e10e412cc25915fd10e629685f707b63fac7308fe5048e10e421e83b10896066c0c984b708a1112e73083b113ba1a3221ec229237e0c3404744399cc246bc84083ad13ba26e486a864a87bf141429783df0a5510a61bf8429070510966fd91f323311036105906b10150e1e32783871f6d0fde6f48c92878f1204655430599a634bc1318d20847335140e9cb891ae105460e2834102a2074c11c862d21ce3a3400d83050f3908e60058ea283a708e40e99202860b46a442e4239860a08e46a04305838a3994746840f164508e68738e8d0ede006c11c90e71d1a090600d820a847308e43f683c511ea0c145984239966a0c1447b41d3846e07141a08e55081e1dbc2bd80eb21ce3a3400d8e6704722c8c6998dc303a63674696888f04c220ac1e28a2283a7377c12d413f8e12189a083c241046e041c27388a4820f08dc0f88107027e135492a83c6827f04fc0f883c6827f08dc0838fe903e23c7433081d3061218342fb89b906760d747be8009027e0fdc29583db237616742008bd487ef26e42fb860d0b7e162c77941d383e21dba083c1f10cc207a40f581a903a612cc2608503210a041c1c183c707ee016c30943f783e207ac0f48383078e0cec9318293a0ae0e220e9c8a503a617dc3b741d383a619840d68e13051a13541498389078f22dc42e40a7814e14b45499055078d029e29685550aa6044c00d800f2326043c54980ed01d63ac437583f7066e056404f831102c61ef415680a71d0a2c3421e8a4087ef14b454983c78dd6090c8078d4886a30cdc83341a98c1a05441f38111035218343b7801b0c0207442958249148a1a742a28edd033a250451f41a98c1a1dbc00d8525246104462a98c24809f181c0d4804f00360fda027c607022216f4027860d116106a630381110b7a34cc027860d06a203941c78f8720ae06a21a8cf0f15e22c8a088c457083204447878f1d20ca006c027860d0c0e10d407241118c0e04443468ca08343006c6fd4111809e) (ReplayFast.packedGroup 6 0x2b0c43482a5012908460e08465041a211c4e881df036e1c5435086b50c4212ba106c1b90d79070655e917910c504ae074841900b602cc519812b163a2b045978b3705ee3c02095c043052604aa0abc0ed037637f44628eb5233504ae074812b01d603b405981bb0036003c32287bd00a904ae519804301d2042c05581f30056016c2bd8dfd0cfe1f8c01e83f31b9100f60dd803d068903a602181bb1cca0e34074402b80b615ec0158d3a818b02cc0dd801b1636290c5c58adf111244c463e40bb8036213404ad13518d501660218d33021607cc02d80eb01da02cc0dd801b001e1ef4440894b08ea04cc0f4875700b22e3c4224059895a28b4095402b83e6010c02d857b01da02cc00d800f012a38140f480890f220d141cf805900d600ac08f80bb0189047e5288af7054a2e9205dc02b0036003c07580ed012a07cc0f4839f0f7a016c05d88a316f902ee00d805b03e602547028419001e03ac07681e9073e1ef401580b307ea040c05d879100d601641a2808901f615ec06e81bb02820a945618859038244c40db811f2132115c2b689932429040e51e83c1106502ee5238b91054a2b92015c01b001e07cc04a81e90f2203b41cf806b01d61ef402c8e05068a022420c804300b615ec06e80b30282040c05d83f50056070408f8157112a14620abc1b9036e215a08fc515023d00ae00d800f01d603b40f4839f0f7a1e4402c834503c600ac0f483450112106400d81c1001e07a43c8805901ba05040ab8961100a119443c41c18a2a1eda0abc5151d1e1edc1bc402b8112106428a80dd02820a940dc802b146e11947689099041a047e7478378805706e4152841903b2037400d83c10222205c23291e7212e426438a802b0d6a08443d840bb8036003c07580ed012a07cc0f4839f0f7a078c0ec805b016606ec8c380bb1466288451d8a13138e43fc89885391c8e0c6c52486b50d721614367860f0bc23e4a05dc0b30036461c02d804303e6076404a8e0503c602240f48345001e1e4402c80eb01da0e7c3de806b020615ec05d8b7715ea279472382f70c9e0b0205dc2a515ae02d405d4111905e2234152884c820715ec062c671196a33246298cb909c20d1a04ac04300b6037405981bb003629ac4128a5d168644c40db83f5012a01cc232909906a60e22039c80d15f60a7c1528a8e808706ec0219131020607ca021c04303e601cc0858d330166094a021c0e9018a042c088837500e60f5476e8f1707061654021926480e703ac076801b001e01240398ef08223031408581f3034e3fa2062c05b01da06ec00d800f22b61e7452e811103e602cc7788fe90772019c1cd80c482230e3c074c0b3086e2c8c8ad80e8820731ec07e80eb01da006c0078049231a01ce3de844280b7006c007807301f607cc0f484430036003c07580ed0f7a1da40dd80731c0a040c89883751de208c41248ee90cba044408f82d500b5047e07585671e4a17b44c4823c820703ac07680b30036003c189843703d21ea41a283e11dd2186a039c073023e07cc05984370216069c7f48157033a056c0ac8133018e3d847e4810282af3fa408581bb0036003c440872509861e4425884bb097a01ac20b90311d8d047e03980b30376399459180e994d634ca039c0e9083202cc0dd9131012a07cc21f8419037644c4059801b1336092444281c111d606ec076850d063a055c1ff807281d306ec059801b023e042c0f98089034e09247f480e90a4a3c1c1c440e9849219740b287550c7a03a422681730821113664988f881d303a426181590899069e00d800f034d11360748249098619740ad8f6a823f07cc21f8d33023e1c4a21fc23b1329047e0dd811f11d603b400d8249110a10fc0b78d1521ae055a21fc01b001e450c3cd83ff8d8e0e3a1eac0eb01da006c00787bd0cf2252a055c01b001e02ac2f442ab80360aaa081c1bb0036003c076812f0f3a1ea4099813102b203ac059856f07aa040c21683ff084a2d7c1dd920114d61aec6cf41578036055c0b788810b7a0392201c41902390fd632c903687e70b7436a850a85ab12d416a4089803602221f5c1a312f10f9e112895480df275403743df8016113a0b2c30b02c901b60c886aa802b06740364013802600521bac2ad07cd0d7e0ae895e86bb05a455540a5814a14b21a6c2dd18290846108868881a7034c263409f821e027a036c19100d90ce60428339176d0b462aa85530b920f641688a08864b2934146804a851f0a3c0d542f999c234b41318d3a85c3157c2b842d58982159476142d1887e100431242818f7634e212ed1371059085e67b855119e9020604083f082cb3ecc122812d1355053e83185a681ff002402b40f985f201ec10b4019848a00640228703050203e4061c38d0849006600c80f90502097200cc2d108320a04121823b01f20914004835308561f8c00c81230322066c0ce8ecd0eae03747818f07096612d410383f31d7e030c10f82d5244204f42268fbb08ae053c67890a30d31030e766819d02b249946498dfd1265006600482d10fc607cc2158281047603e42a78487048a00640dd80ff1e26030c32e87b281ff00cc783888101d612cc25a87bd11e6429c0108cf0818706ec0f9842b147e3b042d683bf0eae03dc23b84b1097612f43738ef5214d006600482d10fc610ac1408243047603e42a78487048a)))) (q (q (q (ReplayFast.packedGroup 6 0x5fc7508057010a3b3c0394085816606648e0805280ef010c0dd801b005604241b9814902fa04cc75a82b302260ae407580b300ee324c03980c70cba1e1c209898480e7253c2bd807280ef0df401540738306371202dc04300560424156811301d603b40dd83430c7a130409891e105ad0166021802b02120ae407580ed0c2e0d640cc81f11eee0d0c44b4043816600ac08982b302e6006c00780eb01da027c3de81590376010c029810903aa1da41568f0320ae1b9c25a91e100b209243f1906680b310440cc4053871e13fa021c02b02e603ac076809f0ed2014c053804300d6006c00787bd05660ab41be85110fc63d541a884c1098a0e9a029c01b001e00ac04f804300d61e4407580ed0f7a1da40ac8173022606ec0cc80770c86104408290110529010e01581130166006c061402b805608dc029802b008605448ad8b148087014c0dd804322b607cc01e8fe909621b82021c02b060e05cc0298fbf008615ec07581bb22b639940f98f9d007a3fa425e838b09ca075a029c1f300a6016401581bb068218ac0858fbf008615ec12180b3003602247f4805b0b02243c6ce863d1002324c7de80e5098602447b0405b80a600ac02c808902163efc021857b048602cc0dd801b097a130448884c3040e324c0ad8157100101660dd802b068218ac7df824301d603b4059801b001e3c5c5db8f2501120d141cf90470f7a418c488852880a7042c015830700a6016421e829880b3014c00d800f01d603b40dd86450f7a00ac08583070c7a05640b781731f7e010c2bd824301661c943c8806b067a27b446c8fa3047e35ba029c02b0036003c07580ed037619143de82430166217489880ed03761914015830702b205cc7df801b001e07cc19e84c30e4a1d6c3d98791149e3a4c0358136808700ac12180eb01da02cc0dd801b001e103c02184350c8a1ef442e40438056022c2078237037609ac02c402b8056010c02985af0376006c7328885016608ec02d8f03071d016e23087f88087016c01580430036471c8d9824880b700ac02185af003601cc46d800f16da434a02cc159098607ca021c10b003600ac0398043040202cc0dd894f01160c4431e8b691f6a07cc37584c30112056c0998c930306350a021c02b0036010c02c805b086a2894039c0870b720b142b3405b80b2010c0158201037616bc135904d010e3bb44fc88db007a2724503893b129e0c4410281f71aee36041398d8280b3010c01580b30036014c2d7808714a220cc1e2823b14a5014e08581a703e5010e0158043086a167c48a80530056010c21684350bbe080407580b30036003c33185ed1dda016425884bb1f6a2fba02cc77d1195014e0158043086a167c05989150a7e232a021c0430bbe00ac100801b0b5e236c029894f238e193402d85c713f6209c02c83c50bd6281428a91b280b7471c326800f0bce016441483c5142a2db48d940598e9a1b640dc833280a702cc51740438bbe02cc509864f0056080450185c705d6006c4188f930da21ccc51785e6807b3a6c261402b81d603b405981bb0036003c02d804303e6076401580e90832042c055812b21fe00f40298059144220c450989c7226229242c28277168607a41cf87a90f220d143de806b147602742e185c50b8e292c5018e8504a2429a02cc41903b202cc00d8059141a20a434889c108ca425c04c82bf0d421c5416e85c30c4217142e386b5142227ec11181331ed9016620c80b300b228bc2564059837210640ec80eb01da006c00782a300b206743de8041181201cc088846523ce0afc350882705ba3dd2039c073078228da039c1b908ca479c84b82bf0d421c5416e85c30c421ad436a84af137d0166085841901da02cc0dd801b001e22044a58475026607a44f5845b0eed014e01e80b300b603a4085841903e603ac076801b001e294450b81030f7a01644a581e900e500f6059805b0256010c074810b015607cc0448419005607642bd80eb01da06ec00d800f038244c401e808500a6216404a8a6303d20e7c3de8ada80a7006c059805b01d210640f98089025606ec0ec802b0086042c05581c1226200f4042857b054a369c6358db1194200ec01180530cfa19cc2368fd2810b2bdc44e811f04ee2e5a01ec1bb003602cc02d81f303b200ac07484190112010c08580ab02560704898857b007a02141528d3a810b03a420c80c50166016c09590ff0086042c055802b03e6076407580ed0036003c4e98ae70b0a02140f4839f0f521e441a287bd00d62b5c29c80bb0e8e45fc57691c51f3e429c1eb84c1096a3b0a05dc9d3064217e408085c515322bb47428dff159502162c28b4314be423483c403d825606ec00d80b300b607cc0ec802b01d210640448043021602ac0e0913121fe083405d8465007a213c2c28085106a2094846920a810b006c40c832101d603b400781e9073e1ea43c883450f7a01ac4258539010a178c3998604810b170c2e285c710a20844421403d803602cc02d81f3005603a420c8043021602ac095820d0176119487f857b01d603b406e800f036e077c15f86a10e320b7430f85c30dfe1cec2d283f104c20f24696803d010a0ce436a839f0f2205dc035813a817702cc02d80e903e602242bd80eb01da006c00780bb14ba07a41cf87bd031d08468538dff1d0907062bd8231038208441068ab68463) (ReplayFast.packedGroup 6 0x294084906f08ba3712124c05304ae14fc0f98eef0491095e02981f3049a149461b86e30c490936126825180120e3a126c221047609348c6921f0df6386c8ef424d8476094402981f318f6093490f425186920e3a126c40b00a6463429f89b904862bc418c4137a31a14fc121823b035a04dc37d424984763fa211fc4ed00a6154c2aa823b0dd106960d28f41032a4702118c7751de1041e12481070d9908be029811c844727347238a7a8443014c0f94211860a134466882651a3d083e00d82ce801b0ae400641d183a235a2106c2fd0262253a0fdc1fb079d082e1ec83e484031dec68441f7884621020f4c06503bf006c79040e78056039a0edc03301d507668d982592035075e00d875883ab268c369873b0ea107461f68d528393263c2d08238838334ac69c41b38f3e0d6a0d8c02b1ffd069e2bc906f0ac20b5a0c7c1b50372203a0c1c08f191905fe21c882482ef083c669417384ae3342016c02d19a900ee01d867482cf2774534861682b7244c8a2864082a300ac1cc40a580563b02029c0a5001218c402940d780561eaa061cea71e1a0c3a052c0c302a218c400d84d5001e02941ed8feb227621cc0e8873f01ae453c19f82b5054e283a061c15100360294439836f01850566296831d011d055e0158bd882a3006c6fd80a582a2134c29681571192006c26a82b31e1e197c25a82b9038e0ab479891cb084e044c05283d302b20f741178f3c82b3023c0748ae31451055e296860d1ecd054600d852d1e1e07447f583db02ae056431882b315c206740a881db05c5056678a805f8862017a0abc52d07b6074432f860d24861c74252819515c10546047814d9d5632120a4cf3b154a0b4a09dc5df070103fe01587d681fb196c8fc40a39452006c436898315fe05245a5814d169233c40db853f04862b1c17986591bde1b5c38d80a301fa126422b8151027603fc5a686430fc62d3c0a3857b04763c345898511168a1edc1b7809082a3028c0a68b4902922d2c1218ac713060bcc6f786d30d862bfc00c81bb005632cc0f9913124c607645a28a6d14ba395a07ec0a3029a03f2051c98302922d2c00d814d04862b1c1798b49011e028c0a8902f06320f1a0a8caff029a2d240a48b4b003633c429f8243158e260c1798def0dae1a6c10f886d0df22d1c3e2865d0476190c2e7800901fe14942918e1324a905360a48b4b1efe2bfa0a4c01b10da260c57f854f20b2052410f808f05fe0534729865f0ea60c64481414d9ef62bfa0a4c01b0a9e02cc82c409181220e3207ec419025e106412980fd020104ee07f9059236a33c2038c02b1bf101a60348071077904de163831080a704dc0298f1519c2153c0168e431ae6319c0f8918f1a1504de09b82b9063a0b847d34137826e006c04785230a4a0ae4121800f01823aac2a98c85137247248b741378aaa0ae409b8553115504de12182fd06323522084ca810631014e09b852506c6044c087801b0056042446982430e92030400d8eab0cba47440078553190a183418785f704423a9c3c5834b00a504de089801b0056090c1d041338cd61d52097c02b0e8904ae059808e823f2d4c43783c516a1046e0158e2a822312cc260850519d904060158c0681db10ac1eb40eb819a00ac07740bf934203b44da9155137602fc4d4841d016622b400d881101d6023c4bd84311ca61d4c66240ed8036125452b40bf934203b44da91d9017e45544dd40bf92d2006c40880b3115a06bc08289bd017e11ac78886d3070e1afc4d7810112720c6407082a506ca09b2082c427239d03b64d08111115a119c082896901da046c4dd82a51271046e0458947053e24e2082c11b020a047c10489ba823f041449c8467003620440db87a70e2e1a5c74889570612086208dc5830b36163c4a389bb0f4e108438c873b12720a8491b411180361254082840d033104164de810508ca2682082c9a1137a044408288ad023604ac4dd8421023d04ae24a80fd00360d3c405411f88560a740d9871f0db23c447338968820b22b44de89a1023604144b483271376108486289388237006c24a820a8223006c40881b702220a740768969056e0aa44dd89470e7a2682088c1bb0056006c24a80fd023610ac105410588d203b2080c8ad137a25a432781b112ae0f3449c40ed895a03b44d4841b134103b625680ed137610844d040ed892a163c4bd801b1f2a202a075c07b131503a612e821e818b0cec12440c381ae0e2205dd08b130502ae1268fc4814f2abc0bd83ef182102061e58080813f00ac7b840818102053204ec065079d025600d81910336234c766408d80360232048c045071102260159152810b00ac2d64077803640f2039ccd7231d016e0598acc80b300ac8224057883e2ab476c86ae8087006c0078330805703ac07680b3003600ac15c811302120acc02180591fb2059c3b4805b00e623341b380571c860bb403b81c9114e07c4124875f0a9e463a03bc9b11ad1016e07580ed0056042402c81670ed206ec3e081c300b501ce01582b301d603b4084805902ce1da400d8249001e1ef47ec804301661f8c02d844c80b3010c01582b302120ae405981bb00360dcc75a8e0102fa04bc0998077034e08ec04280590af61a04039408590fa14b427a823480ef06ec021801b005604241b9817d026604bc7008eb50566044c15c80b300ee)) (q (ReplayFast.packedGroup 6 0x65a1aec01b06b90e6600d85368727006c2a1414f8036053a1c3c01b17ad0e0600d914e86bf006c1af437f803633c21bcc01b14f90dd600d918886e7006c52b436780361ff21b2c01b13ad0d8e00d908286b7006c34743538036200a1a8c01b13090d3e00d8ea88697006c4504055803601521a4c01b1105077600d81dc868f006c3f84345801e11521a1c00f09ed0cfe00789168673006c910433580361a9a198c01b20510c9e00787a28643003c3cf431d8036458218dc00f0f3106060078180862b003c3c1431380361d92185c01b0ec50c1600d8830803f003c00f42f780362012175c01b103d0b8e00d87e685c3006c3ff42df8036208a16dc01b10390b5e00d881885ab006c44d42d38036206a168c01b10c50b3e00d8890858f006c449429b80360a6a162c01b11310b0600d886a857f006c41f42b780362082154c01b10590a8e00d87ea8533006c3fd429580361fda149c01b113d09de00d884e84eb006c42942738036215a136c01b1011099600d889c848b006c43b400f8036003a10ac77f20810816013852683871f047c182330386465a101cb0711160f1414f8a6683ab146c0b8c083160d05ae19a81f282bf31742669232811f26640478245004e197411d817502d61d543c0815f021a36941c7416b8cba3c3c0b1415f811e05d40af8f0f02e205ac897808f047605c408e80d9008a49520afc0270a6a2a0a047c027011e0d64321408f82be17cc32e8245011e3c3c0ea8203048a1efc013823b0dbe058c3aa838f06ba101c1c142038cba09140478f0f0122058a0eac74f02bf009c20841118caa07544d186d30e762ab4542883d078229da06cc0fb014902b62c2841d1791020e11d8083015a036416e80b304da0914132832b225a057c36b871b02c619745828b0b022206d491d8afe8223177c08840d984ca2c22056c083048a0994136832b225a0b7418c865d02c62bfc10f8eab02be1b5c34d80ad0173038450c40ad84ea054a041c26d0656009c041900f018202b40b282f30a1d020e041826504da0cac89680270a9e351405c82032112055c0f887e919a60364012918f099a351a101c24504ca09b4195912d02be1b4435880b9010601d40fa821482bf268c19681b510cd02e6041807504ca09b4195912d048a201c4be89250caa026405c8d2f004e35140ab81f119a600946a380011a0a095c69e40ad92620cac013900f04060302041c027015a324c498826d0656057c041900f04070b7c0b2894c8107057c0a080ad004e153c6878d47000232140418d3c82bf009c0568c9304da0cac2a780c11a1e351c00084fd05da19dc69e40ad84da0cac05680c1040609b419580c104ca44b469740ad815a057a101cd450a9e00040f882ed1a7a469468240ad816604c428884ff238202b40548d5682bf009c122851102be08141018ff90aae12ec008837f0cd21092136c243156509ae08991d084cb198c57e816284c3009c796425f9f660c2c096861684b3101443842578aa24692090cfd10db903960158eca800f350c6a080011a7a0fa4051400181ca09646a284cd000e350462e8ab10aa204846978001233904866a28259190a3174090825684bb006c7d842598e9e352212bc1f11a09001e0038045190903960048d46800f001c004807518ba2ac46a28d3f0046351c2669016818f009c029801b011e056406385b901c9046e00d811a84ab009c321424d8f5e0842081c10314a109260139174847f259c4b5873d12c1079641d881313221cbc52a86d30dae1cec38d923b0ea225120dcc205072e0c520d2c0270fc5058e013875509fd05860138754829b003c2298f0d1fc505262af85c10baa0cf4188413d804e14b2088c8671056218c434885f05ee06e421084651d59042600d885a804f009c08480090711009e0888555239604441218669048a003c79880b30d161e4c04780270aa605242378fd7060604f418a8cb0829304443348f31016611fc2fa8053009e148c2928245001e455412185531c2629aa013c027029240d2013c1110cd23cc40848de9048a02cc04780090d16090c2a7846f06060c640138ca4827b19a4753813d1ca23cac24e8401096e0b440b18254804f3cec1718cad189e328c0138bb28293042429f877923e50446088810909fe14fc1dd81a300a60292088c245001e04240888fd7084a3f9c1c9808f1d5612043868cc68223042427f853f048a10943bc80530cba07cc0848fc5048a003c088853f0a4a173c7098496821309240a48053049a04247f3838503e6012602490dc82930424029918d03e504de2158ef08213014c0f9824d021231ec202824900a608ec2aa8243047e18947f484d3026e05242769081048a497c1f5825f0376023c17e80e91961052627690810a7e09141d6837300560bf40a641098aaa0dc41248245001e042439f84d302923dfc38684811add052602981492382068c05241498a7e09240848245001e0dc439f84d302c2140c31982430492014c6a4894f1ca2397407f410980a607cc11d8fe90a7e386c1218249035a0a3408484d303ca05840a481a483cb47040ce82db20ce06964a78d488213014c12681f304763fa429f81ad051a386c124852f0a0a47040ce82db05221f2c0f282430aee04247bf80a50901042612682490a5e14148e0819d1fae0dc43e5853f048a003c02986f1034a) (ReplayFast.packedGroup 6 0x21c3198208810f021c15c81f300e6459c00487490ae615d432d8615003a3bb47be81ed046e221436e80e881ab16a410440738ae615d40c28073001a32ca039c0d50be2181c305865b0362124c2d8840f22aa286458380731b3506c62b985750636083a06ac60b0ae615d406a81ed037a0aaa06ac60b081e15d42f8865b035a0c9c2c686dd0b62124c3058573010e3eec06a81fd03623a6c75e41b19c4e07ca0d4c00d071d067e2b98575030b06f412a40578ca6015a007c575001d05e600e905082cf04440b341478856051a02fc05f001105ae02981a882cb04440cf4163916e00220acc027204905560138e48828700ac5ff41358222397a099c11104bd04ae0138164809f014c027411782220c343308e5e82233c3c0044107862e0be207ac35d0d19036e25e8f5481b3036c141823481a7455400440cd80560472063c339018d032632a86591741031e47180d30755012e064858100960554147404b867a012a01ec251143203640668053018e009c6fe867f03e6031419e8053004e3a6c72a87b323b600f206cc25100a6221411b8053019a031c06c8dfd05f203a674d81b081b316f45198e9b023a00ac1a68fff180503363758607236e0362063c027018e033412d89110012088406380cd04b612f4029865f149a071c116803c819b033411740c780a6009c0f98e5512e10026004813d018e1824013805301d2065475d839881d3045c09e80c7004e0364088844101ea014c1c48e1f026a0962063c11701b210d406c8009027a045c08880f50c6618ac01383db00a6031c78e867f0732221415e8142818f03a40638c9481d3014c0f98027022e061445880d9001204f408880f50c6618ac1ed812b020e03a41c48497051a0be47e68dcf014504ae0f986330c56078c0a140f5804e014c07a89c3137222c2088c117004e44ec31d89c31fd6014c280813d068622c40f9831f241e06141de87c30e6a0cec11680c707b603641c49255076627f414b88d9033600d2063c117027a1a340888505048e397423980c68223045c013813d00a61a3478e867f044208ac77080ed01b2011420a8feb01220ee421481111161045e01381a081db009c0ac40d9804e09440d04089860a0994180808901b2090c13a8319133a193c197802b05aa1b4c39d82ad057e1d4420c8c2d053503660768089060a099418082d50c92090c13a8319065e036401586d3057e1cec201875081db0224121899c81130224182826506023522044c02701da402c873827501124034844816b131d03c60008d3c81db090c18c82e90621022618280ed06560b4421a811d0112037414a833905ea0cb436986bf04dd03b614f808b057d027e4a7831119a501ce10183d480a301cc028842b049101ce013923480a33dfc0b180270a7e3cb43f1813300a2047451f8ecd0eae47341c281f3022e06ec240823b065236ac18c8f2505fa03b4669845108ba36dc6df812b200d01460288027026606d47bf81630a9e0ab411d81f1116601cc6d581d702f203c44a7820d07f211dc04f41798a9e058c0138133116636ac0eb802d022a0a747bf8311026201840bc8457073e319c6b981d9816a463c64d40f1805a03c20ebc02d06320bf4078cd4518ba463c6bc407383e20144459853f02c6180c4968027047614446f88073026646d41a84073804e153c8938ad900e60802028c29d004e14fc2ab864702661f8c0da8f7f02c646d478c838f071a47044968369055a08ec288914300a2040402c815101e2115c16e9067102a2634125858704fe1b14360870b0d9e3c9c197896280a3009c18c848100a106d67bf8027236a094a0b1c027236a0584334865d0cd6058c015870d090215ec17e8dc482c70584335865d00560c620a6ce970c1645542404147838a0acc732412b99b634d41338d428103087c50c8b0102122c0c07081af02520202069c1b5052902f61ac83ba813b3c3c346402d98aa00b2030c06103e21a340298175013a097c19b831d1e1e0e7204ec68d0166027403080bd00c2075c19b868d02ea05a4069839c822327742a48be30705034e2a58381015e0ee40698360813b02741c7806103ae07c419b868d02ea00c41ee87cf07be0e043168e8707390276030812b034101860478415066e1a340ba816900a63d043f18f2d00c2198c8d981630eaa027429e90670122362421481d880c3014c3f1868d02ea05a47a0808f066e00ac1568111008a00c41ee892d0f9e01848e081470b760c420a3c031125a05341988df506fe12d410541118d1a05d4047854f03e200ac2bd8111028e31540518d01234a35fa0a3c2f101450446047857b0d1a05d46e8808f01060e3c04880530fc61a340ba81691e8208ec0a38f0d021a0d7a00dc01b0221097e00d825e8207006c08141e5803607921f0c01b157d041e00d8106829b006c0a641b380361cba0c7c01b031d060e00d8182801f003c0d943dd80362eb20bfc01b02fd02c600d80b0823f006c08f412b803604aa0acc01b02b10f6600d9186818b006c06243d7803610920e6c01b03990f5600d844a87a7006c22f43ab80360eaa1e7c01b107503a600d80e8879b006c48c4185803606121bbc00f06ed0f260078bb0825b006c09643c780362ad21dec01b15b90eee007890c875b006c57443a7803615fa1d0c01b173d0a1600d8284873f006c42a4197801e))) (q (q (ReplayFast.packedGroup 6 0x61600181cc82d3000c204416180060df20aec0030331056e001822882b3000c1de41558006090209dc003050904de00189708257000c1cc412980060e4a093c0032115042e00183808213000c1b940938006024a081c00303410406001836281f3000c1a440f580060772073c0030739038e001834681bb000c18e40db80062dba067c00304b9030e001854c8183000c33f40b7800619ba058c00316e9029e0018b928133000c544409180062782047c003058902260018af28107000c4f3407f80060a4a032c003139d017600188be80a3000c4e5404780061f8201cc0030fb900c60018ba08053000c4914027800628c2011c00316cd008600189e8803317f4237800f00323ddc0ad40199d0238a40ca8003009a0e048a883868023003474b40078d1a01844ee840719c5000e12180831efe020c00c838f0022000c03880388007020c00c838d071e014400881a504c23bc479a8003000e00e40808151008e03dc06d40078106014400c838d071e1a340808047096237d2001c08300a200641c68ef1071e08ec78d83a100060f4c03280310791000e1308f350032004411d800302a20fe417e847b000d000e0418051004e08ec00c838d074207cc15c80030022008c2a7806d06320d5402c81011be23a5c0238cd709b607647624019810600a41c48021003101263568394805300840f9808300a204da010c083086a000c14e84190106014400880270476008c2a78f7f116610ac01482ad0042335c125804900ba0bcc03f86db065a02dc044407f8da61b3c35f86b500fe023c8c7802504d1023e36986c31f2e09ec892827d0312278c13c82c680ff0784111801b075a4294545405d831e0792014c4190106014400881a504763dfc21a88b308560084014829d02260454156810d009222bc83389970f82081c1d380b109661b9c1c44049820628cc4f9801b18020bec0c74029804e008c66b808300063dfc02880110476153c0f99093005200e618c82fd000100a60a0802b03760be41df810309b604ec2788d2d004a1a5407140218106014403b40038052008400180830022009c02888f9224e319c46d8e17001647c2014c00300621f3c010808300a2009c01487e911f100a60d280110106014411d9067062203d4030851703e500867bf80828007020c7bf8003004e3192001cc5f01060e2402880230a9e000c0108257099e315c26d804880430abc08d8c548007009c6d5808300a2004411d80230a9e316427e80290042317468d81b3079e147c33b82e50e56000c0e7402985da449c618402186320e240ae816f02d200b40148335099e2f8c37240118a9e05c432e81610072095485e82550a7a14cc32e816104c20e5c013823b0046153c7bf834b00ee015432a802100ba07d483e91f10256002c00880c721ba385c11e8cd705ba0ccc36786b5043a07e426f80991d8a319a02ec08f004e324c30587b680433dfc12a853d0cba058404781a5004e05540ac837f003a01fc87490cd018601740158021014d01fe00580111c2e437202ecaaf1ffe1f240c8836c8047020c011805d00fe1054028802711f207dc048407f80fe0e3c041407f80ba008c346808300a2011438388f880bb03040118061004e017401887cf0d9635c202ecd4f0046009c6d5868d018200ac030802d01060e3c11d8243011e017415d8dec80bb35142a786cb04e213e402d835705f61472011c0830046014401ccf7f11f1008e64880c101ba07c404180511c4a033c0a08c631ab6341c02e8039016a008c03f40cf819e09b464880b518c5033e121821f12ca016c06081f104c2009c11d808300a20a7456c823903a607d428881b9065a1b5c36786d10d361ad435880e700f603e46288cb7193213ec01c81091efe033a084c07b07821be459d83911d4e1bcc22b86870f5a054a073c2db1e960b0206ec02715b10306041805103e600641c7842b212501ae03580b08157020407380ab022603741598b0701660a740e3810901fa0302084c21f00b624d436986bf14322c240938129153a2c0c2518b0b188a092c18c86ee81cf0ae404040c180b6087c58381090182195c7b140ab84d602067998081048645541bd40819e6645540408e8106f502068aa8f3301021c741bd408181ce042c20c8f330166115c24d828515fe02ac237868b010102ae8aa8f33038e15ec09e837b1d1a02ac4b781c30f6d03f622b919280b7035402d8f791565016e559805b1efe035202dc0d5092a03f402d821e81fb2acc0c28ad101fa2b24051841d027a050406a8849086225743468c0500f6330a07ec0fd159e129c06a40fd81aa153c07e8364830b455406a40fda2e62aca01fcf27007e395a06acacd10922acc677805106cd034e2a580af110a0af205ec02b00c20472043c2a311ce0f041e288dd11c201444744073801e16f2034c2b9001e034c07e400f801e0ad4043811d033e0352007c07322ce003c00480730cb601a430a82b91d4901a60078087033e04741bb867e801f067c2b985750b52003c2ea81ed0cfd003e2d9800900e615d432d8615036a01cc004865b0c2a17442ba819706b2067c00785b3010e15cc05e81eb0d6e08443ea400f801201cc2b985750cb60c840c285b314ea1b742e8800f036a02f403482251e8d06d637181f2801f06140cf85b30b52003c0d8c39907c106163a28087833e) (ReplayFast.packedGroup 6 0x124c2ca8ef90966403464a810718ce02d41a28375000d008e00b800f09da0024002800301ce040c1dc836f03e203147f483bf011603ec05287b71d2e15ec7ad8aaf0d521f2200bc009000a324c11280c1038a0894060800501ce00240f880031d760d0431686671c3e3be48068680801f003c11980e6801f003c00480051925003e00180e707ae38844ac83b7076a493c0ff81f1018a02a431d83bf071200cc2db400788fa35ba002c00f002e008c0258289000e018c19b80ed06621a343b8904b1e3a00140138cd11a6234d40e083ef0175001e060822b0046012c00b80030d1a27740038be302d9001e0038e210275012e0f881570239008e0f88022808308440134023804601fc3464023802e000c06081290d1a0cfc05983b902da13fa00bc1f102ae011408e400f83e2003c0ab809c801f07c400180170182056409581e7044a1a340b7817513ba003c06880c30c52047402280d7001e144c26c90b90129005e0f88157147e07c40ab800f06760cf40318237002e06ac145875b0c6d005e0f881571d99003e17c8026800b0a74011400380c2000c0078f03027600141c7400f800607c408e800581ce10c409d400380c2035c44380030d1a03640028017046e078c18c8019001e05fa00bc88700061a3406b8061000a0ea400b8ad509da01040f880c500d60efc781868d01ae30446d58ad51fd2030419e85c1018a449c0258e390df63d6c1c788811e4a02040a681230b062abc10f80a318761c0408f807b07c6025c01b81af07fa2f0409f401781ae449c00b8ad88083018406b888700061a348938ad90a12139c116805301260ea456a801797ca1bb43438f8f02f63c0c1768e4a8007000c0ac850909ce08b402981bf1c06130c1d889da800700140f88061000604ac11580411e3a0cf400b86331efa16442bd4017802e000c0ca8061000a07c4095833d0b820c1c0a7822b00823c740d182971f6a07ba001c00503e20184443806900ce05bc4ee8085026e000c31986290be627d42ed83108007000c04685ff023a02cc0cb408d8b8206b408e85a921410216002806913ba105411b833d010a18cc1488f7c810b001419e81f11e3a019c00b806113ea06b422380851d4a15ea042c06103e23c7405c857a80d3005c0f88084802f00140f880610c16033405981211d2d00160f8806101ae221c3f48c9300ce0234346892d005e05046d5891d02ee001468a80a5147e039405981bb1d9a18d407d80cf002e45dc0cb815900061b7403481ac819f035c649908900461a3205cc5b3001e035c198868d125a055c031904b004e008c0e08173024d01860f880db00ce0234017809d017204dc03080268173036c033808d005e1a3405c811c80c3019c046802f06621dc403080ce81b7035c44387b681b307c456940d78012034e00c813c819f0be412d84c5125d030e013832505f1008e05c807f02ea3c74013815700c608142bd915501460cc482581c10186036c2328023078a0912061ccdb04c6349a05cc04500fe05d40ab8063004e0be43a580958f8e028a035c3af00d501fe78e81570e2202e2031c063060e1a32031c2b300c604c43dc862905b2046c031823702621ee431482d904e22c3c03f900d0139018e159809503be07a403180c305b1025620782b3013a0254061c62907a102e62bd809da4be009a04ad02300fe027411b807f0172025416c40b9a01a09c204ec2a72206403411b8fa880ff006433083090ba20024308868d00ab04b47d9402780aa009a037c00b206101561548101143201547bd8a0a80ab455451980b30cae0cac1e18019146a2864513821f05fa45cc7888a2b0da61b4439d87330146161445e841d0aa2168a029c22d018500a676e8f17003a35ea00cc1c70cbe129423780191e1e041472980ab0052027467040299402028c0b8809d16062c041e582168033014c0b1865f1e62183400c4013805201ec03f400b822201541868661022e01bc2e9823d089227d4009800b00ce035a037c055002e04441868f5106b2045c33081bf0fb201bc0be40558172015478780e681732e9c0998eb280ab02e4060854b02b60dc4835810b085e033402a8085086a363c49e80fe80ab042c0678f0f0056015205cc0b901a6033e0968017019e3ecc2f98eb302160392069c92d0222136205cc0c10a96056c1b883150172033e060854b02b60dc4835800f025a005c7d98eb3021610bc07285ff0292283a05cc0c1015e059c0c9854b125a02e41c780cf01b2034a067c193033602bc5508641110a3ba205cc1651e1e02e43b888af020102e60b28f0f0222185c030805585f2040200dc05500ee0a74156801a80d317042ce404f83aa2c2a026c21b018100d605f82e1078a249a00fc0e308d603e200cc05f027a013c034816b14d5005e2fe860b003204d43468019001e3ddc2fe860b026a111400b85f10c0e01341d180b9050e17040c084d702860ebc08180cf0212004c1b78c93141e3acc48f824f1236007c0e480350305050e1fb81088173489c10c80c0813b087c05c80a2809b0e6c0734019801e3ddc30589131cba005c0a18478802f182c303800f08de3c3c0268019013a3ddc48983a51d6e005c1588c93049a24ca040ce530101000e00181b08193000c06441978006478a0bfc00302fd047e001811e8177000c05d40c58006031205fc003017d)) (q (ReplayFast.packedGroup 6 0x10c40038108803b10c421a801d00560294020809d01ee440a00ec007017e10641e388ad005a00c401440118022001c00a8019084e02cc1e3902d12b625f44b98975060602b200ac00702a900460038022801f23ac0e38490801b35140788d4702be3212005c001018207cc00181e3017e002c013800d086a2522006c0010501002e00081f3000603040f1800d00e61c4c442811d01d2002c01780ea801b009c00081f3133a030400181e3017e00044a482808017316c69b8d391a1a320c3dd84cd00910006159800b000200d2005c0010016004c00c82b9060615ec6a4400b806e004c000c2b3001a0004059800b02110036000800d0056009c0dd807100863c6405e80c1025e003c1c5803900223ddc2bd805510fd00460e880a2801f046407d874f1e0a4784457400d871e0004059807102a20164006801104a635a2000c2b30002002c20c829d086210d406382ad017e22b401083c500590006159800f02ae0e3c007803301d600540078001021e003400e8aa9033a3af47dd401d80020d6c2bd8c95016a319a00ac00f002a076c1c74015871e003c019810f01de12440659239044e0302007c38f0e8a3a7401d84d7003a000400a800f1f7500ee0b081f10d1a37c410d8d7318ce1a0c685403983e2430200bc885002d007618c80c1003a0c3a01bc0190631001e0058006805302fc01b8029127d00de05f8029047e25b200dc01b12dd00d6059801280630f14575401d803a17fc26b8031230607ec0fe8180806306440ce8aa91d3900860108966805b0bdc2ac835322da1fca014c18f078a00864db913f1289005e0608005002e455401a4017800a008400b89271ef62492010c0190069005e0148017078a0082014c2b7002e0b7c4ec8027084200a416b82a5005a0b8c25682d308b201bc175402d884241fa014c00505c1005e16d8017018200144944017818200a40db802b002e0f1405f80650b8e0bbc7b789d8805300a41e2805c8053030401383c508d206dc0418171028e024402b82a100a21dac00f8e54804b35a400f809c804710cc0aa401f803e02ac081401f8016006e2188108800f001c060401586d6069a009c0c1000e0552007cfaf1d79002e2188435000a030410d80d70006005400580b7001e00ac0dd88b3004e0c444a7809f1a8a22bc6e48c5d004a1a0c0a28d02801f002c00280c1002a004c21888c1001e038a005c0050182005400984310016009c00f80e2802b000c0f9842b086210d400280c10832043408a8015001611d40578185003500560028027002a10c400f80e3004e044c06080031ace02bc0118641059a22ba00fc2ff001d00562188005000607cc459800b002a0b74011800f0216038a00ac435000a000c0f98f77004e22cc2e8800b08560ab43118115022610c4060821b1f56190485681391a9622a4866804b050e011400a82f305fe021a00accd31a86003c69e83ef01e9001611b81610009002e0ae800700160ee400c80e68027000c52c400f8146004c06084190006003c7738113004e038466980231ace01da007c013018e003c0608007002a10d42158113055a2bd40138a5f01c21d9c6708cd315320c64305802319b63fb40c340158182001c0638015053a086c20c832d0da61c24361801f086a10ac1568031172a2a2c1e1803e803f0304003829d083210ac15690eb1801005614e841904ea10d421582ad05aa0de46004013818e03040038419002a004c13a843508560b54167858507b22f22009c0d5006e003c06380150146030400384190786195c19986d30dae1c2434d8013086a10ac5bb8b710b0a007c0c5818d0a4244740a5401f8b0a1f443e980c706661b5c34d86d30e761c2406b80031c1a00b422b801f0ea200a453c4037801e031c00a80a30182001c20c80d70006011c0478089007210d42158169019200c405386d30dae1614384873b0d36004c058809b1c1a00b422b801f0ea20264014cf3500523d42016c0f30a42054c0c4812501be00ec1fd40158146106477380770027030400188851acd003e05180c1000e087c03d8431018e10d4007842b00fa01e420c8015005a004c773805a805b09dc77382ce802b087c03a80d70226009c070817b0046334a009c585011e09d4189830b1d161b4c38480f300260f6462d40138cea028401b83fa801f1064009834f079a003c1e28ee70531003e1e28272800f08dc003805b05f6003a003c05b000e003e00a8b0a800f05c4007802d0b3e44b4003821501fa040a016c04f002b00640814007801e167c8968419000e2acc00c8b0b001e05c417d89a30da61b4439d8733005a41e2003c003000e13fc6b380af002a03741648640800f000c4428006805b187c2f24015844e086c11b80050c82043408a8113002a009c454800300960114016805318ba1a0c682405395460b9c17984751521012e06b8003087637c43418212804703041138c1d0c81005e03187a0801f040c8aa8b08800f359c27f400583e6000e0f88003003245542bd8003000a001c00c804f1ae9001e0698002800b001c02f8004800f000c11280c10cda072c74682cb00da1db43d94005800600143db80191879000e0078017004608940f880c11fd20f9c16180030c763c92001c00f002e008c11280c107ce0b0c1188fe903e238e40138309060e0cf403682cb09da001400183231c3e) (ReplayFast.packedGroup 2 0x20014000810900363a02000c027000602cc00c88bb0632001c01e8001023a0034017800e800700240008011002600040668e9b0016013401381f3002e000c09b81a9129234bc45d8eb71f75004600480150016007c20c804d03e6005c0128041026e05e400e40078022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26887 : (runProg 6 (evenMask 217) (s26887,get4 s26887 0) p26887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 40] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h40 h58 h68 h76 h82 h84 h86 h88 h90 h102 h104 h106 h116
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26887 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4785 u86 86) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1069,(R (R Z5525 u90 90) u106 106),Z1069,Z1069⟩,⟨Z2218,(R (R Z6218 u18 18) u82 82),Z2218,Z2218⟩,Z3217⟩,⟨⟨(R Z270 u38 38),Z4880,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1366,(R Z5635 u106 106),Z1366,Z1366⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z6902 u18 18) u82 82),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3353⟩,⟨⟨(R u79 Z551 79),(R (R Z5159 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1518,(R (R (R Z5755 u36 36) u38 38) u102 102),Z1518,Z1518⟩,⟨(R u113 Z2727 113),(R (R Z7171 u58 58) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3713⟩,⟨⟨Z723,(R (R (R Z5382 u38 38) u86 86) u102 102),Z723,Z723⟩,⟨Z1815,(R Z5839 u106 106),Z1815,Z1815⟩,⟨(R (R Z3017 u90 90) u106 106),Z7412,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,(R Z4262 u86 86)⟩⟩,⟨⟨⟨Z35,Z4811,Z35,Z35⟩,⟨(R Z1154 u24 24),(R (R Z5547 u36 36) u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2254,(R Z6492 u58 58),Z2254,Z2254⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z331 79),Z4902,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1398,(R Z5668 u36 36),Z1398,Z1398⟩,⟨(R Z2502 u104 104),(R Z6981 u58 58),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3462⟩,⟨⟨(R u76 (R Z617 u68 68) 76),Z5188,(R u76 (R Z617 u68 68) 76),(R u76 (R Z617 u68 68) 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5774 u36 36),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2778 u38 38),(R (R Z7216 u18 18) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3774⟩,⟨⟨(R u79 Z750 79),(R (R Z5400 u86 86) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1919 u102 102),Z5869,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3091,Z7646,Z3091,Z3091⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4836,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5567 u90 90) u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2328,(R Z6672 u58 58),Z2328,Z2328⟩,(R u127 Z3260 127)⟩,⟨⟨Z406,(R Z5103 u90 90),Z406,Z406⟩,⟨Z1471,(R Z5715 u36 36),Z1471,Z1471⟩,⟨(R u113 Z2534 113),Z7027,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3572⟩,⟨⟨Z671,(R (R Z5342 u36 36) u86 86),Z671,Z671⟩,⟨Z1655,(R (R Z5794 u38 38) u102 102),Z1655,Z1655⟩,⟨(R u127 Z2841 127),(R (R Z7243 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3864⟩,⟨⟨(R u79 Z788 79),(R Z5420 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 Z2039 40),Z6077,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z3123 u116 116),Z7723,(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R Z4578 u36 36)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4862 u36 36),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1289,Z5605,Z1289,Z1289⟩,⟨Z2355,(R (R (R Z6758 u18 18) u68 68) u82 82),Z2355,Z2355⟩,(R u127 Z3294 127)⟩,⟨⟨Z478,Z5140,Z478,Z478⟩,⟨Z1502,(R Z5735 u106 106),Z1502,Z1502⟩,⟨(R u49 Z2609 49),(R (R (R Z7052 u18 18) u58 58) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3635⟩,⟨⟨Z707,(R (R Z5366 u86 86) u106 106),Z707,Z707⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5812 u38 38) u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2943 113),(R (R (R Z7280 u18 18) u82 82) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4014 u38 38) u102 102)⟩,⟨⟨(R Z941 u20 20),Z5496,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2140,(R (R Z6182 u18 18) u82 82),Z2140,Z2140⟩,⟨Z3186,(R Z7840 u116 116),Z3186,Z3186⟩,Z4711⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4790 u38 38) u86 86) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1074 u86 86),(R (R Z5532 u36 36) u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2225,(R (R (R Z6224 u18 18) u82 82) u116 116),Z2225,Z2225⟩,Z3221⟩,⟨⟨(R Z294 u86 86),(R Z4885 u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1377,Z5647,Z1377,Z1377⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6908 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3372⟩,⟨⟨(R u76 Z594 76),(R (R Z5163 u38 38) u102 102),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1530,(R (R (R Z5759 u36 36) u38 38) u102 102),Z1530,Z1530⟩,⟨(R u113 Z2738 113),(R (R Z7186 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3719⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5386 u38 38) u86 86) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5847 u106 106),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z3037 63),(R Z7443 u58 58),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4286 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4815 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1159 88),(R (R (R (R Z5552 u38 38) u90 90) u102 102) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2276,(R Z6530 u58 58),Z2276,Z2276⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z341 79),(R Z5077 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u76 Z1426 76),(R (R Z5675 u38 38) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2509 49),Z6987,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3505⟩,⟨⟨(R u15 Z622 15),(R Z5325 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5779 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2801 u86 86),(R (R (R Z7224 u18 18) u82 82) u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3800⟩,⟨⟨(R u79 Z754 79),(R Z5405 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1977,(R Z5960 u68 68),Z1977,Z1977⟩,⟨Z3100,Z7674,Z3100,Z3100⟩,Z4510⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4850 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5573 u90 90),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2340,Z6695,Z2340,Z2340⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z434 65),(R (R Z5108 u90 90) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1481,(R (R Z5719 u38 38) u102 102),Z1481,Z1481⟩,⟨(R u113 Z2540 113),(R (R Z7035 u58 58) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3589⟩,⟨⟨Z691,(R Z5350 u86 86),Z691,Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5798 u38 38) u102 102) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2850 127),(R (R (R Z7247 u18 18) u58 58) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3874⟩,⟨⟨(R u79 Z793 79),(R Z5430 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2083,(R (R Z6102 u18 18) u82 82),Z2083,Z2083⟩,⟨(R u63 Z3140 63),(R Z7732 u58 58),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4610 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4867 u36 36),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1309 u18 18),(R Z5614 u36 36),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2364,(R (R Z6792 u58 58) u68 68),Z2364,Z2364⟩,(R u127 Z3298 127)⟩,⟨⟨Z484,Z5145,Z484,Z484⟩,⟨Z1506,Z5740,Z1506,Z1506⟩,⟨(R u113 Z2634 113),Z7123,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3644⟩,⟨⟨Z711,(R Z5370 u86 86),Z711,Z711⟩,⟨Z1765,(R Z5817 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2953 113),(R (R (R Z7286 u18 18) u58 58) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4126 u86 86)⟩,⟨⟨(R u84 Z951 84),Z5507,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2147,(R (R Z6190 u18 18) u82 82),Z2147,Z2147⟩,⟨Z3201,(R (R Z7850 u58 58) u116 116),Z3201,Z3201⟩,(R Z4754 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4796 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1086,(R Z5537 u90 90),Z1086,Z1086⟩,⟨Z2237,(R (R (R Z6231 u18 18) u58 58) u82 82),Z2237,Z2237⟩,Z3225⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4890,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1387,(R Z5653 u36 36),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6914 u18 18) u82 82) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3397⟩,⟨⟨(R u76 Z604 76),Z5169,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5764 u36 36),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2745 113),(R (R Z7192 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3746⟩,⟨⟨(R u79 Z742 79),(R (R Z5390 u86 86) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1892 u38 38),(R Z5852 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z3051 127),Z7583,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4374 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4822 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1167,(R (R (R Z5556 u38 38) u90 90) u102 102),Z1167,Z1167⟩,⟨(R u76 Z2286 76),(R Z6568 u58 58),(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u127 Z3252 127)⟩,⟨⟨Z349,(R Z5082 u86 86),Z349,Z349⟩,⟨(R u76 Z1430 76),Z5704,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2525 113),(R Z6991 u58 58),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3528⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5330 u36 36) u86 86) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1629,(R Z5785 u36 36),Z1629,Z1629⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z7228 u18 18) u82 82),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3817⟩,⟨⟨(R u15 Z761 15),(R Z5410 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2019,(R Z6000 u68 68),Z2019,Z2019⟩,⟨Z3110,(R (R Z7686 u58 58) u116 116),Z3110,Z3110⟩,Z4538⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4854,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1274,(R Z5583 u90 90),Z1274,Z1274⟩,⟨Z2344,(R (R Z6728 u68 68) u116 116),Z2344,Z2344⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z446 65),(R (R Z5118 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1493,(R (R Z5723 u38 38) u102 102),Z1493,Z1493⟩,⟨(R u49 Z2547 49),(R (R Z7041 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3615⟩,⟨⟨Z695,(R (R Z5356 u86 86) u106 106),Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5803 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u40 Z2871 40),(R (R Z7255 u18 18) u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3881⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5454 u36 36),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2122,Z6148,Z2122,Z2122⟩,⟨(R u127 Z3154 127),(R Z7765 u58 58),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4633⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4872 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,(R (R Z5621 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2378,(R (R Z6862 u58 58) u68 68),Z2378,Z2378⟩,Z3317⟩,⟨⟨Z512,(R (R Z5150 u36 36) u106 106),Z512,Z512⟩,⟨Z1510,Z5746,Z1510,Z1510⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z7136 u58 58),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3663⟩,⟨⟨Z715,(R (R Z5374 u36 36) u86 86),Z715,Z715⟩,⟨Z1797,Z5824,Z1797,Z1797⟩,⟨Z2961,(R (R (R Z7290 u18 18) u82 82) u116 116),Z2961,Z2961⟩,Z4146⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5514 u90 90) u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2159 u58 58),(R (R Z6198 u18 18) u82 82),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3209,Z4760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4802,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R (R (R Z5542 u36 36) u38 38) u90 90) u102 102),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2242,Z6320,Z2242,Z2242⟩,Z3229⟩,⟨⟨(R u15 Z308 15),Z4898,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1392,Z5659,Z1392,Z1392⟩,⟨Z2477,(R Z6929 u116 116),Z2477,Z2477⟩,Z3454⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R Z5176 u106 106),(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5769 u36 36) u106 106),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2766,(R (R (R Z7199 u18 18) u82 82) u116 116),Z2766,Z2766⟩,Z3760⟩,⟨⟨(R u79 Z746 79),(R Z5396 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1911,Z5863,Z1911,Z1911⟩,⟨(R u127 Z3062 127),Z7639,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4406 u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4829 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5561 u90 90),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2300,Z6623,Z2300,Z2300⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z374 u24 24),(R Z5086 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5711 u36 36),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u113 Z2529 113),(R Z7015 u58 58),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3540⟩,⟨⟨(R u79 Z658 79),(R (R Z5337 u86 86) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1645,(R (R (R Z5789 u38 38) u102 102) u106 106),Z1645,Z1645⟩,⟨(R u63 Z2826 63),(R (R Z7236 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3858⟩,⟨⟨(R u15 Z768 15),(R Z5414 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2027 u104 104),(R (R Z6028 u58 58) u68 68),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3119 u116 116),(R Z7696 u58 58),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R (R (R Z4556 u36 36) u38 38) u102 102)⟩⟩,⟨⟨⟨Z194,Z4858,Z194,Z194⟩,⟨(R Z1283 u90 90),Z5597,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2349,(R (R (R Z6749 u18 18) u68 68) u82 82),Z2349,Z2349⟩,(R u63 Z3274 63)⟩,⟨⟨(R u65 Z452 65),(R (R Z5129 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1497,Z5729,Z1497,Z1497⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z7048 u18 18) u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3619⟩,⟨⟨Z703,(R Z5362 u86 86),Z703,Z703⟩,⟨(R Z1736 u36 36),(R (R Z5808 u38 38) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2912,(R (R (R Z7264 u18 18) u58 58) u82 82),Z2912,Z2912⟩,Z3978⟩,⟨⟨Z917,(R (R (R Z5474 u38 38) u102 102) u106 106),Z917,Z917⟩,⟨(R Z2134 u106 106),(R (R Z6170 u18 18) u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3165 127),(R Z7796 u58 58),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4698⟩⟩,⟨⟨⟨Z255,(R Z4876 u106 106),Z255,Z255⟩,⟨Z1361,Z5628,Z1361,Z1361⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z6884 u18 18) u82 82),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3325⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5155 u36 36),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1514,Z5750,Z1514,Z1514⟩,⟨Z2700,(R Z7162 u58 58),Z2700,Z2700⟩,Z3697⟩,⟨⟨Z719,(R (R Z5378 u36 36) u86 86),Z719,Z719⟩,⟨Z1809,Z5834,Z1809,Z1809⟩,⟨(R Z3013 u90 90),(R Z7352 u58 58),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4178⟩,⟨⟨Z1048,(R Z5520 u90 90),Z1048,Z1048⟩,⟨Z2212,(R (R Z6210 u18 18) u82 82),Z2212,Z2212⟩,Z3213,Z4765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4786 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1070 u86 86),(R Z5528 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2219,(R (R Z6220 u18 18) u82 82),Z2219,Z2219⟩,Z3218⟩,⟨⟨(R Z272 u38 38),Z4882,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1369,(R Z5636 u106 106),Z1369,Z1369⟩,⟨Z2401,(R (R Z6905 u18 18) u82 82),Z2401,Z2401⟩,Z3355⟩,⟨⟨(R u79 Z555 79),(R (R Z5160 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1519,(R (R (R Z5756 u36 36) u38 38) u102 102),Z1519,Z1519⟩,⟨(R u113 Z2731 113),(R (R Z7173 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3715⟩,⟨⟨(R u15 Z726 15),(R (R (R (R Z5383 u38 38) u86 86) u102 102) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1817,(R Z5840 u106 106),Z1817,Z1817⟩,⟨Z3018,Z7423,Z3018,Z3018⟩,(R Z4266 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4812,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1155,(R (R Z5548 u36 36) u90 90),Z1155,Z1155⟩,⟨Z2273,Z6504,Z2273,Z2273⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z334 79),Z4903,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1401,(R Z5669 u36 36),Z1401,Z1401⟩,⟨Z2503,Z6982,Z2503,Z2503⟩,Z3463⟩,⟨⟨Z618,Z5190,Z618,Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5775 u36 36),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2781,(R (R Z7217 u18 18) u82 82),Z2781,Z2781⟩,Z3793⟩,⟨⟨(R u79 Z751 79),(R (R Z5401 u86 86) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1920 u102 102),Z5870,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z3092 u58 58),Z7648,(R Z3092 u58 58),(R Z3092 u58 58)⟩,Z4466⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4838,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5568 u90 90) u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2329,(R Z6679 u116 116),Z2329,Z2329⟩,(R u127 Z3261 127)⟩,⟨⟨(R u1 Z414 1),(R Z5104 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1478,(R Z5716 u36 36),Z1478,Z1478⟩,⟨(R u113 Z2536 113),Z7029,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3575⟩,⟨⟨Z688,(R (R (R Z5343 u38 38) u86 86) u102 102),Z688,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5795 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2846 127),(R (R Z7244 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3866⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5421 u36 36) u90 90),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u40 Z2040 40),Z6095,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3124,(R Z7726 u58 58),Z3124,Z3124⟩,(R (R Z4590 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4864 u36 36),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1291,Z5607,Z1291,Z1291⟩,⟨Z2358,(R (R (R (R Z6761 u18 18) u68 68) u82 82) u116 116),Z2358,Z2358⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z480 u12 12),(R Z5141 u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1503,(R Z5736 u106 106),Z1503,Z1503⟩,⟨(R u49 Z2610 49),(R Z7067 u58 58),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3637⟩,⟨⟨Z708,(R Z5367 u86 86),Z708,Z708⟩,⟨(R Z1761 u102 102),(R (R Z5813 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2946 113),(R (R (R Z7282 u18 18) u58 58) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4033⟩,⟨⟨(R u84 Z948 84),Z5497,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2141,(R (R Z6184 u18 18) u82 82),Z2141,Z2141⟩,⟨(R Z3198 u58 58),(R (R Z7841 u58 58) u116 116),(R Z3198 u58 58),(R Z3198 u58 58)⟩,Z4726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4791 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1075,(R (R (R Z5533 u38 38) u90 90) u102 102),Z1075,Z1075⟩,⟨Z2229,(R (R Z6226 u18 18) u82 82),Z2229,Z2229⟩,Z3222⟩,⟨⟨(R Z295 u102 102),(R Z4886 u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1381,Z5648,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6911 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3375⟩,⟨⟨(R u76 Z595 76),(R (R Z5164 u38 38) u102 102),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1536,(R (R (R Z5760 u36 36) u38 38) u102 102),Z1536,Z1536⟩,⟨(R u113 Z2739 113),(R (R (R Z7187 u18 18) u58 58) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3722⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5387 u38 38) u86 86) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5848 u106 106),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u127 Z3045 127),(R Z7467 u58 58),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4294 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4816 u36 36) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1161 88),(R (R (R Z5553 u38 38) u90 90) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u76 Z2277 76),Z6548,(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z343 79),(R (R Z5078 u36 36) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1427,(R (R Z5676 u38 38) u102 102),Z1427,Z1427⟩,⟨(R u49 Z2514 49),Z6988,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3506⟩,⟨⟨(R u15 Z634 15),(R (R Z5327 u86 86) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1606,(R Z5781 u36 36),Z1606,Z1606⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z7225 u18 18) u82 82),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3810⟩,⟨⟨(R u79 Z755 79),(R Z5406 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1978 40),(R (R (R Z5962 u18 18) u68 68) u82 82),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3101,(R Z7677 u58 58),Z3101,Z3101⟩,(R (R Z4518 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4851,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1235,(R Z5577 u90 90),Z1235,Z1235⟩,⟨Z2341,(R Z6700 u58 58),Z2341,Z2341⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z437 65),(R Z5111 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1482,(R (R Z5720 u38 38) u102 102),Z1482,Z1482⟩,⟨Z2541,(R Z7036 u58 58),Z2541,Z2541⟩,Z3591⟩,⟨⟨Z692,(R Z5352 u86 86),Z692,Z692⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5799 u38 38) u102 102) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2852 127),(R (R Z7251 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3875⟩,⟨⟨(R u79 Z794 79),Z5440,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2084,(R (R Z6104 u18 18) u82 82),Z2084,Z2084⟩,⟨(R u127 Z3151 127),Z7755,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4614 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4868 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1310 u18 18) u58 58),(R Z5615 u36 36),(R (R Z1310 u18 18) u58 58),(R (R Z1310 u18 18) u58 58)⟩,⟨Z2367,(R (R Z6828 u58 58) u68 68),Z2367,Z2367⟩,(R u127 Z3299 127)⟩,⟨⟨(R u76 Z486 76),Z5147,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1507,Z5741,Z1507,Z1507⟩,⟨(R u113 Z2635 113),(R Z7127 u58 58),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3649⟩,⟨⟨Z712,(R Z5371 u86 86),Z712,Z712⟩,⟨(R Z1788 u36 36),(R Z5819 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2955 113),(R (R (R Z7287 u18 18) u82 82) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4134 u90 90)⟩,⟨⟨(R u84 Z952 84),(R Z5509 u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2149,(R (R Z6192 u18 18) u82 82),Z2149,Z2149⟩,⟨(R Z3202 u58 58),(R Z7851 u58 58),(R Z3202 u58 58),(R Z3202 u58 58)⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4797 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1096,(R Z5538 u90 90),Z1096,Z1096⟩,⟨Z2238,(R (R (R Z6232 u18 18) u58 58) u82 82),Z2238,Z2238⟩,Z3226⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4892,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1388,(R (R Z5654 u38 38) u102 102),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6915 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3417⟩,⟨⟨(R u76 Z607 76),(R Z5173 u106 106),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R Z1549 u90 90),(R Z5765 u36 36),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2750,(R (R Z7193 u18 18) u82 82),Z2750,Z2750⟩,Z3756⟩,⟨⟨(R u79 Z743 79),(R Z5393 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1893 u38 38),Z5857,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3056 127),Z7633,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4378 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4825 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1171,(R (R (R Z5557 u38 38) u90 90) u102 102),Z1171,Z1171⟩,⟨(R u76 Z2287 76),Z6580,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u127 Z3253 127)⟩,⟨⟨Z353,(R Z5083 u86 86),Z353,Z353⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R (R Z5708 u36 36) u38 38) u102 102),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u113 Z2526 113),(R Z7000 u58 58),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3531⟩,⟨⟨(R u79 Z648 79),(R (R (R (R Z5331 u38 38) u86 86) u90 90) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1630 u24 24),(R Z5786 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2806,(R (R Z7233 u18 18) u82 82),Z2806,Z2806⟩,Z3823⟩,⟨⟨(R u15 Z762 15),(R Z5411 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2022,(R Z6008 u68 68),Z2022,Z2022⟩,⟨Z3113,Z7691,Z3113,Z3113⟩,Z4542⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4855,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1277,(R Z5585 u90 90),Z1277,Z1277⟩,⟨Z2345,(R (R Z6730 u58 58) u68 68),Z2345,Z2345⟩,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z447 65),Z5123,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1494,(R (R Z5724 u38 38) u102 102),Z1494,Z1494⟩,⟨(R u113 Z2572 113),(R (R Z7042 u18 18) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3616⟩,⟨⟨Z696,(R Z5358 u86 86),Z696,Z696⟩,⟨Z1712,(R (R Z5804 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u88 Z2889 88),(R (R (R Z7256 u18 18) u58 58) u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3882⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5460,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2130 u106 106),Z6156,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3162 127),(R (R Z7767 u58 58) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4635⟩⟩,⟨⟨⟨Z244,(R (R Z4873 u38 38) u102 102),Z244,Z244⟩,⟨Z1343,(R (R Z5622 u38 38) u102 102),Z1343,Z1343⟩,⟨Z2384,(R Z6872 u68 68),Z2384,Z2384⟩,Z3318⟩,⟨⟨(R u15 Z525 15),(R Z5152 u36 36),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1511,Z5747,Z1511,Z1511⟩,⟨(R (R Z2671 u20 20) u36 36),Z7159,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3670⟩,⟨⟨Z716,(R (R (R Z5375 u36 36) u86 86) u106 106),Z716,Z716⟩,⟨Z1798,Z5828,Z1798,Z1798⟩,⟨Z2992,(R (R (R (R Z7291 u18 18) u58 58) u82 82) u116 116),Z2992,Z2992⟩,(R (R Z4154 u38 38) u102 102)⟩,⟨⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R Z5515 u90 90),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116)⟩,⟨(R Z2162 u58 58),(R (R Z6200 u18 18) u82 82),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3210,(R Z4761 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4803 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,(R (R Z5543 u36 36) u90 90),Z1129,Z1129⟩,⟨Z2243,Z6328,Z2243,Z2243⟩,(R u63 Z3232 63)⟩,⟨⟨(R u15 Z309 15),Z4899,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1393,Z5662,Z1393,Z1393⟩,⟨Z2492,(R Z6931 u58 58),Z2492,Z2492⟩,Z3456⟩,⟨⟨(R u76 Z614 76),(R Z5177 u106 106),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5770 u36 36) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2768,(R (R Z7200 u18 18) u82 82),Z2768,Z2768⟩,Z3762⟩,⟨⟨(R u79 Z747 79),(R (R Z5397 u86 86) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1912,Z5864,Z1912,Z1912⟩,⟨(R u127 Z3063 127),(R Z7640 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4410 u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4831 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5562 u90 90),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2318,(R Z6628 u58 58),Z2318,Z2318⟩,(R u127 Z3257 127)⟩,⟨⟨(R u88 Z382 88),(R Z5087 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1452,(R Z5712 u36 36),Z1452,Z1452⟩,⟨(R u113 Z2530 113),Z7023,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3543⟩,⟨⟨(R u79 Z659 79),(R (R Z5339 u86 86) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u88 Z1646 88),(R (R Z5791 u38 38) u102 102),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u127 Z2834 127),(R (R (R Z7237 u18 18) u58 58) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3860⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5415 u86 86),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z2028 u104 104),(R (R Z6034 u18 18) u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3120,Z7707,Z3120,Z3120⟩,(R Z4558 u36 36)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4859 u36 36) u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1285 u90 90),(R Z5598 u36 36),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2351,(R (R (R Z6752 u18 18) u68 68) u82 82),Z2351,Z2351⟩,(R u127 Z3291 127)⟩,⟨⟨Z455,Z5137,Z455,Z455⟩,⟨Z1499,Z5731,Z1499,Z1499⟩,⟨Z2594,(R (R Z7049 u18 18) u82 82),Z2594,Z2594⟩,Z3620⟩,⟨⟨Z704,(R (R Z5363 u36 36) u86 86),Z704,Z704⟩,⟨(R Z1737 u38 38),(R (R Z5809 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2927 49),(R (R (R Z7269 u18 18) u82 82) u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R Z3994 u90 90)⟩,⟨⟨Z934,(R (R Z5476 u38 38) u102 102),Z934,Z934⟩,⟨Z2135,(R (R Z6172 u18 18) u82 82),Z2135,Z2135⟩,⟨(R u127 Z3166 127),Z7806,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4706⟩⟩,⟨⟨⟨Z261,Z4877,Z261,Z261⟩,⟨Z1362,Z5631,Z1362,Z1362⟩,⟨(R Z2397 u106 106),Z6896,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3328⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5156 u36 36),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1515,Z5752,Z1515,Z1515⟩,⟨(R u49 Z2706 49),Z7163,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3701⟩,⟨⟨Z720,(R (R Z5379 u36 36) u86 86),Z720,Z720⟩,⟨Z1812,Z5836,Z1812,Z1812⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7361 u58 58),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z4182⟩,⟨⟨Z1063,(R Z5521 u90 90),Z1063,Z1063⟩,⟨Z2214,(R (R Z6212 u18 18) u82 82),Z2214,Z2214⟩,Z3214,Z4766⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4788 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1071 u86 86),(R Z5529 u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2223,(R (R (R Z6222 u18 18) u82 82) u116 116),Z2223,Z2223⟩,Z3219⟩,⟨⟨Z275,(R Z4883 u106 106),Z275,Z275⟩,⟨Z1370,Z5639,Z1370,Z1370⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6906 u18 18) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3357⟩,⟨⟨(R u79 Z556 79),(R (R Z5161 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1520,(R (R (R Z5757 u36 36) u38 38) u102 102),Z1520,Z1520⟩,⟨(R u113 Z2732 113),(R (R Z7177 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3716⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5384 u38 38) u86 86) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1846,(R Z5843 u106 106),Z1846,Z1846⟩,⟨(R u63 Z3024 63),Z7434,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4270 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4813 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1156 88),(R (R Z5550 u36 36) u90 90),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2274,Z6512,Z2274,Z2274⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z335 79),(R (R Z5074 u86 86) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1407,(R Z5671 u36 36),Z1407,Z1407⟩,⟨(R Z2504 u104 104),Z6983,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3465⟩,⟨⟨(R u15 Z620 15),(R (R Z5317 u36 36) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5777 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2790,(R (R Z7222 u18 18) u82 82),Z2790,Z2790⟩,Z3794⟩,⟨⟨(R u79 Z752 79),(R (R Z5402 u86 86) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1922 u102 102),Z5871,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z3094 u58 58),(R Z7651 u58 58),(R Z3094 u58 58),(R Z3094 u58 58)⟩,Z4470⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4842 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5569 u90 90) u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2330,Z6683,Z2330,Z2330⟩,(R u127 Z3263 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5105 u36 36) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1479,(R (R Z5717 u38 38) u102 102),Z1479,Z1479⟩,⟨(R u113 Z2537 113),(R Z7030 u58 58),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3578⟩,⟨⟨Z689,(R Z5348 u86 86),Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5796 u38 38) u102 102) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2847 127),(R (R (R Z7245 u18 18) u82 82) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3868⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z5422 u38 38) u90 90) u102 102),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u40 Z2050 40),Z6096,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u63 Z3127 63),(R Z7729 u58 58),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R (R Z4594 u38 38) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4865 u36 36),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1294,(R (R Z5610 u36 36) u106 106),Z1294,Z1294⟩,⟨Z2360,(R (R (R Z6762 u18 18) u68 68) u82 82),Z2360,Z2360⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z481 u12 12),Z5143,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1504,(R Z5737 u106 106),Z1504,Z1504⟩,⟨(R u113 Z2632 113),Z7114,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3641⟩,⟨⟨Z709,(R Z5368 u86 86),Z709,Z709⟩,⟨(R Z1762 u106 106),(R (R Z5814 u38 38) u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2947 113),(R (R Z7283 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4035⟩,⟨⟨(R u84 Z949 84),Z5504,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2143,(R (R Z6186 u18 18) u82 82),Z2143,Z2143⟩,⟨(R Z3199 u58 58),(R Z7842 u58 58),(R Z3199 u58 58),(R Z3199 u58 58)⟩,Z4730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4792 u86 86) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1084,(R (R Z5535 u90 90) u106 106),Z1084,Z1084⟩,⟨Z2235,(R (R Z6228 u18 18) u82 82),Z2235,Z2235⟩,Z3223⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4887 u106 106),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1382,Z5650,Z1382,Z1382⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6912 u18 18) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3378⟩,⟨⟨(R u76 Z601 76),Z5167,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1542,(R (R Z5761 u36 36) u106 106),Z1542,Z1542⟩,⟨(R u113 Z2743 113),(R (R Z7190 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3735⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5388 u38 38) u86 86) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5849 u106 106),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z3049 127),(R Z7488 u58 58),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4310 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4817 u38 38) u90 90) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1162 88),(R (R (R Z5554 u38 38) u90 90) u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u76 Z2278 76),(R Z6559 u116 116),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5079 u38 38) u86 86) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5678 u38 38) u102 102),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u49 Z2518 49),(R Z6989 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3517⟩,⟨⟨(R u79 Z645 79),(R (R Z5328 u86 86) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1627 u24 24),(R Z5783 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R (R Z7226 u18 18) u58 58) u82 82),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3813⟩,⟨⟨(R u79 Z757 79),(R Z5408 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2015,(R (R (R Z5964 u18 18) u68 68) u82 82),Z2015,Z2015⟩,⟨Z3107,Z7678,Z3107,Z3107⟩,Z4522⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4852 u106 106),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1236,(R Z5578 u90 90),Z1236,Z1236⟩,⟨Z2342,(R (R (R Z6714 u18 18) u68 68) u82 82),Z2342,Z2342⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z440 65),(R Z5114 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1490,(R (R Z5721 u38 38) u102 102),Z1490,Z1490⟩,⟨(R u49 Z2542 49),(R (R Z7038 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3613⟩,⟨⟨Z693,(R (R Z5353 u36 36) u86 86),Z693,Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5800 u38 38) u102 102) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2855,(R (R Z7253 u18 18) u82 82),Z2855,Z2855⟩,Z3879⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5442,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2087,Z6128,Z2087,Z2087⟩,⟨(R u127 Z3152 127),(R Z7758 u58 58),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4615 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1311 u58 58),(R (R (R Z5618 u38 38) u102 102) u106 106),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R Z2373 u38 38),(R (R Z6838 u58 58) u68 68),(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u76 Z496 76),(R (R (R Z5148 u36 36) u38 38) u102 102),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1508,Z5743,Z1508,Z1508⟩,⟨(R u113 Z2636 113),Z7131,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3651⟩,⟨⟨Z713,(R Z5372 u86 86),Z713,Z713⟩,⟨(R Z1789 u36 36),(R Z5820 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2956 113),(R (R Z7288 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4138⟩,⟨⟨(R u84 Z953 84),(R Z5510 u90 90),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2151,(R (R Z6194 u18 18) u82 82),Z2151,Z2151⟩,⟨(R Z3203 u58 58),(R (R Z7852 u58 58) u116 116),(R Z3203 u58 58),(R Z3203 u58 58)⟩,(R Z4758 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4798 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z5539 u90 90),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2240,Z6306,Z2240,Z2240⟩,Z3227⟩,⟨⟨Z300,Z4894,Z300,Z300⟩,⟨Z1389,(R Z5656 u106 106),Z1389,Z1389⟩,⟨Z2454,(R (R (R Z6916 u18 18) u58 58) u82 82),Z2454,Z2454⟩,Z3420⟩,⟨⟨(R u76 Z610 76),(R Z5174 u106 106),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R Z1550 u86 86),(R Z5766 u36 36),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2753,(R (R Z7197 u18 18) u82 82),Z2753,Z2753⟩,Z3758⟩,⟨⟨(R u79 Z744 79),(R Z5394 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1894 u38 38),Z5858,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3057 127),Z7635,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4381 u36 36) u90 90)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4827,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1181,(R (R (R Z5558 u38 38) u90 90) u102 102),Z1181,Z1181⟩,⟨(R u76 Z2288 76),(R Z6600 u58 58),(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u40 Z366 40),(R Z5084 u86 86),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u84 Z1438 84),(R Z5709 u36 36),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u113 Z2527 113),(R Z7008 u58 58),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3536⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5333 u86 86) u90 90) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1631 u24 24),(R Z5787 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z2814 63),(R (R Z7234 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3830⟩,⟨⟨(R u15 Z766 15),(R Z5412 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2024 u104 104),(R Z6016 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3116,Z7692,Z3116,Z3116⟩,Z4550⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4856,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1280,Z5587,Z1280,Z1280⟩,⟨Z2347,(R (R (R Z6731 u18 18) u68 68) u82 82),Z2347,Z2347⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z449 65),Z5127,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1495,(R Z5725 u106 106),Z1495,Z1495⟩,⟨(R u113 Z2573 113),(R (R Z7043 u18 18) u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3617⟩,⟨⟨Z697,(R Z5359 u86 86),Z697,Z697⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5805 u38 38) u102 102),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u88 Z2900 88),(R (R Z7259 u18 18) u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3884⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5464 u36 36) u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2131 u106 106),Z6163,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3163 127),(R Z7768 u58 58),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4638⟩⟩,⟨⟨⟨Z247,(R (R Z4874 u38 38) u102 102),Z247,Z247⟩,⟨Z1355,(R Z5625 u106 106),Z1355,Z1355⟩,⟨Z2390,(R (R Z6880 u58 58) u68 68),Z2390,Z2390⟩,Z3319⟩,⟨⟨(R u15 Z531 15),(R Z5153 u36 36),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1512,Z5748,Z1512,Z1512⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z7160 u116 116),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3689⟩,⟨⟨Z717,(R (R Z5376 u36 36) u86 86),Z717,Z717⟩,⟨Z1799,Z5832,Z1799,Z1799⟩,⟨Z3002,(R (R (R Z7292 u18 18) u58 58) u82 82),Z3002,Z3002⟩,Z4170⟩,⟨⟨Z1023,(R Z5517 u90 90),Z1023,Z1023⟩,⟨Z2189,(R (R Z6203 u18 18) u82 82),Z2189,Z2189⟩,Z3211,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4804 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1151 u24 24),(R (R (R Z5544 u36 36) u90 90) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2245,Z6408,Z2245,Z2245⟩,(R u63 Z3234 63)⟩,⟨⟨(R u15 Z320 15),Z4900,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1394,(R (R (R Z5663 u36 36) u38 38) u102 102),Z1394,Z1394⟩,⟨Z2493,(R Z6945 u58 58),Z2493,Z2493⟩,Z3458⟩,⟨⟨(R u76 (R Z615 u68 68) 76),Z5184,(R u76 (R Z615 u68 68) 76),(R u76 (R Z615 u68 68) 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5772 u36 36) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2774 u38 38),(R (R (R Z7201 u18 18) u58 58) u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3763⟩,⟨⟨(R u79 Z748 79),(R (R Z5398 u86 86) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1913,Z5867,Z1913,Z1913⟩,⟨Z3068,Z7641,Z3068,Z3068⟩,(R Z4418 u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4832,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1216 88),(R Z5565 u90 90),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2326,(R Z6663 u116 116),Z2326,Z2326⟩,(R u127 Z3258 127)⟩,⟨⟨(R u88 Z393 88),(R (R Z5093 u38 38) u102 102),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1468,(R Z5713 u36 36),Z1468,Z1468⟩,⟨(R u113 Z2531 113),Z7025,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3563⟩,⟨⟨(R u79 Z660 79),(R Z5340 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u88 Z1647 88),(R (R Z5792 u38 38) u102 102),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u127 Z2837 127),(R (R Z7238 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3861⟩,⟨⟨(R u79 Z786 79),(R Z5416 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2029,(R (R Z6036 u18 18) u82 82),Z2029,Z2029⟩,⟨(R Z3121 u116 116),Z7718,(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R Z4562 u36 36) u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4860 u36 36),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1286 u90 90),(R Z5601 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2352,(R (R (R Z6753 u18 18) u68 68) u82 82),Z2352,Z2352⟩,(R u127 Z3292 127)⟩,⟨⟨Z459,(R Z5138 u36 36),Z459,Z459⟩,⟨Z1500,(R Z5733 u106 106),Z1500,Z1500⟩,⟨(R u49 Z2597 49),(R (R (R Z7050 u18 18) u82 82) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3632⟩,⟨⟨Z705,(R (R (R Z5364 u38 38) u86 86) u102 102),Z705,Z705⟩,⟨Z1754,(R (R Z5810 u38 38) u102 102),Z1754,Z1754⟩,⟨(R u49 Z2932 49),(R (R (R Z7271 u18 18) u58 58) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4006⟩,⟨⟨(R Z939 u20 20),(R (R Z5477 u38 38) u102 102),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2137,(R (R Z6174 u18 18) u82 82),Z2137,Z2137⟩,⟨Z3175,(R Z7836 u58 58),Z3175,Z3175⟩,Z4709⟩⟩,⟨⟨⟨Z264,Z4878,Z264,Z264⟩,⟨Z1363,(R Z5632 u106 106),Z1363,Z1363⟩,⟨(R Z2398 u102 102),(R Z6900 u58 58),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3351⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5157 u38 38) u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1516,(R (R (R Z5753 u36 36) u38 38) u102 102),Z1516,Z1516⟩,⟨(R u49 Z2707 49),(R Z7166 u58 58),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3708⟩,⟨⟨Z721,(R (R Z5380 u36 36) u86 86),Z721,Z721⟩,⟨Z1813,Z5837,Z1813,Z1813⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7387 u58 58),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z4186⟩,⟨⟨Z1064,(R (R Z5522 u36 36) u90 90),Z1064,Z1064⟩,⟨Z2215,(R (R Z6214 u18 18) u82 82),Z2215,Z2215⟩,Z3215,Z4767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4789 u36 36) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1072 u86 86),(R Z5531 u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2224,(R (R (R Z6223 u18 18) u82 82) u116 116),Z2224,Z2224⟩,Z3220⟩,⟨⟨Z284,(R Z4884 u106 106),Z284,Z284⟩,⟨Z1371,Z5641,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6907 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3359⟩,⟨⟨(R u79 Z557 79),(R (R Z5162 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1529,(R (R (R Z5758 u36 36) u38 38) u102 102),Z1529,Z1529⟩,⟨(R u113 Z2733 113),(R (R (R Z7185 u18 18) u82 82) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3718⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5385 u38 38) u86 86) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5845 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u63 Z3025 63),Z7442,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R (R Z4278 u38 38) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4814 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1158 88),(R (R (R Z5551 u38 38) u90 90) u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u76 Z2275 76),Z6518,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z340 79),(R Z5076 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u84 Z1425 84),(R (R (R Z5673 u38 38) u102 102) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2505 u104 104),Z6986,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3498⟩,⟨⟨(R u15 Z621 15),(R Z5323 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5778 u36 36),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2800 u102 102),(R (R Z7223 u18 18) u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3799⟩,⟨⟨(R u79 Z753 79),(R Z5404 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1923,(R Z5956 u68 68),Z1923,Z1923⟩,⟨Z3096,(R Z7659 u58 58),Z3096,Z3096⟩,(R (R Z4478 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4849 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1228 88),(R (R Z5571 u90 90) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2338,(R Z6688 u58 58),Z2338,Z2338⟩,Z3264⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1480,(R (R (R Z5718 u38 38) u102 102) u106 106),Z1480,Z1480⟩,⟨(R u113 Z2538 113),(R Z7033 u58 58),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3579⟩,⟨⟨Z690,(R Z5349 u86 86),Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5797 u38 38) u102 102) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2849 127),(R (R Z7246 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3873⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5427 u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z6100 u58 58),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u63 Z3128 63),(R (R Z7731 u58 58) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4606 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4866 u36 36),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1300,(R Z5613 u36 36),Z1300,Z1300⟩,⟨Z2361,(R (R (R (R Z6763 u18 18) u58 58) u68 68) u82 82),Z2361,Z2361⟩,(R u127 Z3297 127)⟩,⟨⟨(R Z483 u12 12),Z5144,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1505,Z5739,Z1505,Z1505⟩,⟨(R u113 Z2633 113),(R Z7117 u58 58),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3642⟩,⟨⟨Z710,(R Z5369 u86 86),Z710,Z710⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5815 u38 38) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2952 113),(R (R Z7285 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4046⟩,⟨⟨(R u84 Z950 84),Z5506,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2145,(R (R Z6188 u18 18) u82 82),Z2145,Z2145⟩,⟨(R Z3200 u58 58),(R Z7845 u58 58),(R Z3200 u58 58),(R Z3200 u58 58)⟩,Z4753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4795 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1085,(R Z5536 u90 90),Z1085,Z1085⟩,⟨Z2236,(R (R (R Z6230 u18 18) u58 58) u82 82),Z2236,Z2236⟩,Z3224⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4888 u106 106),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1383,Z5652,Z1383,Z1383⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6913 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3380⟩,⟨⟨(R u76 Z603 76),Z5168,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5762 u36 36),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2744 113),(R (R Z7191 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3745⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5851 u106 106),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z3050 127),Z7567,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4334 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4819 u90 90) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1165 88),(R (R (R Z5555 u38 38) u90 90) u102 102),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2285,Z6563,Z2285,Z2285⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z346 79),(R (R Z5081 u86 86) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u84 Z1429 84),(R (R Z5679 u38 38) u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2524 49),Z6990,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3527⟩,⟨⟨(R u79 Z646 79),(R (R Z5329 u86 86) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1628 u24 24),(R Z5784 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7227 u18 18) u82 82),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3816⟩,⟨⟨(R u15 Z760 15),(R Z5409 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2016,(R Z5984 u68 68),Z2016,Z2016⟩,⟨Z3109,(R Z7681 u58 58),Z3109,Z3109⟩,Z4534⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4853,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1273,(R Z5580 u90 90),Z1273,Z1273⟩,⟨Z2343,(R Z6720 u68 68),Z2343,Z2343⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z441 65),(R Z5117 u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1492,(R (R Z5722 u38 38) u102 102),Z1492,Z1492⟩,⟨(R u49 Z2544 49),(R (R Z7040 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3614⟩,⟨⟨Z694,(R (R (R Z5354 u38 38) u86 86) u102 102),Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5801 u38 38) u102 102) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2859,(R (R (R Z7254 u18 18) u82 82) u116 116),Z2859,Z2859⟩,Z3880⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5451,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2108,Z6140,Z2108,Z2108⟩,⟨(R u127 Z3153 127),(R Z7762 u58 58),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4616 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4870 u38 38) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1314 u18 18) u58 58),(R (R Z5620 u38 38) u102 102),(R (R Z1314 u18 18) u58 58),(R (R Z1314 u18 18) u58 58)⟩,⟨Z2377,(R (R Z6855 u58 58) u68 68),Z2377,Z2377⟩,Z3316⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5149 u36 36),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1509,Z5744,Z1509,Z1509⟩,⟨(R Z2645 u116 116),Z7133,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3661⟩,⟨⟨Z714,(R (R (R (R Z5373 u36 36) u38 38) u86 86) u102 102),Z714,Z714⟩,⟨Z1796,(R Z5821 u106 106),Z1796,Z1796⟩,⟨(R u113 Z2958 113),(R (R (R Z7289 u18 18) u58 58) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4142⟩,⟨⟨Z969,(R (R Z5511 u36 36) u90 90),Z969,Z969⟩,⟨Z2154,(R (R Z6196 u18 18) u82 82),Z2154,Z2154⟩,Z3208,(R (R Z4759 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4799 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1100 u24 24),(R Z5541 u90 90),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2241,Z6308,Z2241,Z2241⟩,Z3228⟩,⟨⟨(R u15 Z305 15),Z4897,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1390,Z5658,Z1390,Z1390⟩,⟨(R u40 Z2465 40),Z6921,(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3452⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z5175 u106 106),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5768 u36 36) u106 106),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2757,(R (R Z7198 u18 18) u82 82),Z2757,Z2757⟩,Z3759⟩,⟨⟨(R u79 Z745 79),(R Z5395 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1896 u38 38),Z5859,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3061 127),Z7637,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R (R Z4386 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4828 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5559 u90 90) u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2289 u106 106),Z6608,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u40 Z371 40),(R Z5085 u86 86),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R u76 Z1439 76),(R (R Z5710 u36 36) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2528 113),(R Z7013 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3538⟩,⟨⟨(R u79 Z657 79),(R (R Z5336 u86 86) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u88 Z1643 88),(R Z5788 u36 36),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u63 Z2815 63),(R (R (R Z7235 u18 18) u82 82) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3854⟩,⟨⟨(R u15 Z767 15),(R Z5413 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2025 u104 104),(R Z6024 u68 68),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3118 u116 116),Z7693,(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R (R (R Z4554 u36 36) u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z4857,(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R Z1282 u90 90),(R Z5591 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2348,(R (R (R Z6748 u18 18) u68 68) u82 82),Z2348,Z2348⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z450 65),(R Z5128 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1496,Z5728,Z1496,Z1496⟩,⟨(R u113 Z2575 113),(R (R Z7047 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3618⟩,⟨⟨Z702,(R Z5360 u86 86),Z702,Z702⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5807 u38 38) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7263 u18 18) u82 82),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3886⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5473 u38 38) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2133 u106 106),(R Z6168 u58 58),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3164 127),Z7785,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4694⟩⟩,⟨⟨⟨Z250,(R (R Z4875 u38 38) u102 102),Z250,Z250⟩,⟨Z1356,Z5626,Z1356,Z1356⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6883 u58 58) u68 68),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3320⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5154 u36 36),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1513,Z5749,Z1513,Z1513⟩,⟨(R (R Z2673 u20 20) u36 36),Z7161,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3690⟩,⟨⟨Z718,(R (R Z5377 u36 36) u86 86),Z718,Z718⟩,⟨Z1808,Z5833,Z1808,Z1808⟩,⟨(R Z3012 u106 106),Z7296,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z4174⟩,⟨⟨Z1025,(R Z5518 u90 90),Z1025,Z1025⟩,⟨Z2191,(R (R Z6204 u18 18) u82 82),Z2191,Z2191⟩,Z3212,Z4764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4808,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1153 u24 24),(R (R Z5545 u36 36) u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2248,Z6456,Z2248,Z2248⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z328 79),Z4901,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1395,(R (R Z5665 u36 36) u106 106),Z1395,Z1395⟩,⟨(R Z2501 u104 104),Z6960,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3460⟩,⟨⟨(R u76 (R Z616 u68 68) 76),Z5187,(R u76 (R Z616 u68 68) 76),(R u76 (R Z616 u68 68) 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5773 u36 36) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2776 u38 38),(R (R Z7215 u18 18) u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3764⟩,⟨⟨(R u79 Z749 79),(R (R Z5399 u86 86) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1918 u102 102),Z5868,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z3071,(R Z7642 u58 58),Z3071,Z3071⟩,Z4426⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4834,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1218 88),(R (R Z5566 u90 90) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2327,Z6667,Z2327,Z2327⟩,(R u127 Z3259 127)⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z5099,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1470,(R Z5714 u36 36),Z1470,Z1470⟩,⟨(R u113 Z2533 113),(R Z7026 u58 58),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3566⟩,⟨⟨Z669,(R Z5341 u86 86),Z669,Z669⟩,⟨(R u88 Z1650 88),(R (R Z5793 u38 38) u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u127 Z2840 127),(R (R Z7239 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3863⟩,⟨⟨(R u79 Z787 79),(R Z5419 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 Z2038 40),Z6060,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z3122 u116 116),Z7719,(R Z3122 u116 116),(R Z3122 u116 116)⟩,(R Z4574 u36 36)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4861 u36 36) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1287,Z5604,Z1287,Z1287⟩,⟨Z2354,(R (R (R Z6754 u18 18) u68 68) u82 82),Z2354,Z2354⟩,(R u127 Z3293 127)⟩,⟨⟨Z477,(R (R Z5139 u38 38) u102 102),Z477,Z477⟩,⟨Z1501,(R Z5734 u106 106),Z1501,Z1501⟩,⟨(R u49 Z2598 49),(R (R Z7051 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3633⟩,⟨⟨Z706,(R Z5365 u86 86),Z706,Z706⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5811 u38 38) u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2940 113),(R (R Z7279 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4010 u36 36)⟩,⟨⟨(R Z940 u20 20),(R (R Z5479 u38 38) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2138,(R (R Z6176 u18 18) u82 82),Z2138,Z2138⟩,⟨Z3177,(R Z7839 u58 58),Z3177,Z3177⟩,Z4710⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4879,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1364,(R Z5634 u106 106),Z1364,Z1364⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z6901 u18 18) u82 82),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3352⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1517,(R (R (R (R Z5754 u36 36) u38 38) u102 102) u106 106),Z1517,Z1517⟩,⟨(R u49 Z2719 49),(R Z7169 u58 58),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3710⟩,⟨⟨Z722,(R (R Z5381 u36 36) u86 86),Z722,Z722⟩,⟨Z1814,(R Z5838 u106 106),Z1814,Z1814⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7394 u58 58),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,(R (R Z4258 u86 86) u90 90)⟩,⟨⟨Z1065,(R (R (R Z5523 u38 38) u90 90) u102 102),Z1065,Z1065⟩,⟨Z2217,(R (R Z6216 u18 18) u82 82),Z2217,Z2217⟩,Z3216,(R Z4784 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26887 ok26887)
