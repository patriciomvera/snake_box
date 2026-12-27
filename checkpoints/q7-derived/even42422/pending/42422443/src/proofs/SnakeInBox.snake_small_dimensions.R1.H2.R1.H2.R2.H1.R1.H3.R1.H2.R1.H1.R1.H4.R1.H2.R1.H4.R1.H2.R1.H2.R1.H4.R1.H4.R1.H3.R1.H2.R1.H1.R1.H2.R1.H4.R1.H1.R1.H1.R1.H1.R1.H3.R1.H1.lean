import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s29793 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 97861904072754) (lf 57349)) (node (lf 352291) (lf 954846689524023320) (lf 352291) (lf 352291)) (node (lf 44535388921869) (lf 122609640030216) (lf 44535388921869) (lf 44535388921869)) (node (lf 138554573168868) (lf 1044956066809085960) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 10403029131) (lf 963877532842246168) (lf 1062957271447371844) (lf 10403029131)) (node (lf 1053944578863022218) (lf 1134992876326453276) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327135158293) (lf 1004403883113906214) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926621122665) (lf 8560280119092047478796) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161240211) (lf 963875884313002048) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 927847081589604396) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369885) (lf 990896933730746424) (lf 8389369885) (lf 8389369885)) (node (lf 8658067521) (lf 129753378816036) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698111115) (lf 7896161305839299887120) (lf 14698111115) (lf 14698111115)) (node (lf 11806208975238779568160) (lf 954868679756578880) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257831) (lf 81367887151112) (lf 15638257831) (lf 15638257831)) (node (lf 3195187) (lf 990885382684377130) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1204359) (lf 3285391) (lf 8707854092572713254962) (lf 1204359)) (node (lf 30239724216359) (lf 8855401009271242670104) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625468941) (lf 1004411577950584844) (lf 59929625468941) (lf 59929625468941)) (node (lf 8855513644349823500462) (lf 738667310071709708) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 81000834017453136398098436) (lf 92369915838504) (lf 129750157590608) (lf 81000834017453136398098436)) (node (lf 61026049810471) (lf 954855485616783400) (lf 61026049810471) (lf 61026049810471)) (node (lf 120960574963860) (lf 945860936517435434) (lf 120960574963860) (lf 120960574963860)) (node (lf 16846315707) (lf 8560054943508725055508) (lf 16846315707) (lf 16846315707))) (node (node (lf 117108525703317) (lf 7822104113566684741648) (lf 117108525703317) (lf 117108525703317)) (node (lf 66524279021593) (lf 1080980466318344236) (lf 66524279021593) (lf 66524279021593)) (node (lf 1585337443753263136) (lf 1004413780866187334) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3318163) (lf 8117477209723059650596) (lf 3318163) (lf 3318163))) (node (node (lf 88521223348365) (lf 9297861658262689251352) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663171) (lf 963883575726948428) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044840) (lf 11408850952) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3408193) (lf 11946328114) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 945857082321141816) (lf 4630683653)) (node (lf 1384489) (lf 927827290380140572) (lf 1384489) (lf 1384489)) (node (lf 7583965263) (lf 122605479100436) (lf 7583965263) (lf 7583965263)) (node (lf 132507124990184) (lf 129751768203276) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13892722831) (lf 116559171977260) (lf 13892722831) (lf 13892722831)) (node (lf 12282388627) (lf 864783492532666408) (lf 12282388627) (lf 12282388627)) (node (lf 8120885273) (lf 1826896) (lf 8120885273) (lf 8120885273)) (node (lf 114852675792886373586534460) (lf 8560090972305744085012) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14429659287) (lf 7895963147455695224848) (lf 14429659287) (lf 14429659287)) (node (lf 32439015923739) (lf 954858784151928878) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 129757338239056) (lf 1990891) (lf 1990891)) (node (lf 3227925) (lf 107763280150566) (lf 3227925) (lf 3227925))) (node (node (lf 1319055) (lf 954846689523761176) (lf 1319055) (lf 1319055)) (node (lf 12027736550504384708614) (lf 7896161339924160348238) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 15838576648) (lf 16040960235) (lf 16040960235)) (node (lf 3293511) (lf 15838576700) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355901063) (lf 819744752043212816) (lf 120952453726268) (lf 13355901063)) (node (lf 101166412513444) (lf 7822257242551085383708) (lf 101166412513444) (lf 101166412513444)) (node (lf 118211795902611) (lf 1004400584444756004) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936103172250681444) (lf 990868890009960460) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 87970662170764) (lf 95668451344430) (lf 87970662170764) (lf 87970662170764)) (node (lf 11946721428) (lf 963862687287787560) (lf 11946721428) (lf 11946721428)) (node (lf 8191345281055680184474) (lf 945860937054306354) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 747687702123823140) (lf 2105583) (lf 2105583))) (node (node (lf 87971199107220) (lf 9297996761853464100880) (lf 87971199107220) (lf 87971199107220)) (node (lf 68723570860077) (lf 864793388137316410) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906709733) (lf 738667307118723080) (lf 15906709733) (lf 15906709733)) (node (lf 3309861) (lf 101166478721066) (lf 3309861) (lf 3309861))) (node (node (lf 270365) (lf 7822239225953552613400) (lf 270365) (lf 270365)) (node (lf 50033081294923) (lf 105012755791880) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722466349) (lf 120952453562376) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195219) (lf 14093533264) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 548869) (lf 3309923) (lf 1062947375842558002) (lf 548869)) (node (lf 1400995) (lf 83570937397272) (lf 1400995) (lf 1400995)) (node (lf 59929625469003) (lf 12818743304) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211023) (lf 129750157590536) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 1134996726496591896) (lf 8707854102468317904964) (lf 11476885643)) (node (lf 59926403964965) (lf 8855392004271011168284) (lf 59926403964965) (lf 59926403964965)) (node (lf 7852433477) (lf 122606687223846) (lf 7852433477) (lf 7852433477)) (node (lf 8121131065) (lf 1062926485658894348) (lf 8121131065) (lf 8121131065))) (node (node (lf 10182728842672787832836) (lf 138549404860492) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 1135012667535654956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766813) (lf 122609103093820) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056881) (lf 8117369123332002562084) (lf 1056881) (lf 1056881))) (node (node (lf 33537319477261) (lf 9298113855443775946768) (lf 33537319477261) (lf 33537319477261)) (node (lf 11806492703664705568800) (lf 8855365002464456196160) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781927) (lf 1062930883167813640) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 8707854088174666743850) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3506545) (lf 909828284765143096) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 1080947481506611224) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523139655) (lf 1044940126306500620) (lf 44535523139655) (lf 44535523139655)) (node (lf 70926084186193) (lf 93467883945996) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 702640716170477700) (lf 864783498371137576) (lf 1062977063193772136) (lf 702640716170477700)) (node (lf 11142328850567594819598) (lf 1134999473395957800) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 14966734898) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 107762072190996) (lf 2072701) (lf 2072701))) (node (node (lf 10537312389) (lf 9297843639466133225488) (lf 10537312389) (lf 10537312389)) (node (lf 12416639145) (lf 117655797940268) (lf 12416639145) (lf 12416639145)) (node (lf 876647) (lf 1004423676470984774) (lf 876647) (lf 876647)) (node (lf 3260681) (lf 1062939679261327396) (lf 3260681) (lf 3260681))) (node (node (lf 720662262378037388) (lf 756688305382555672) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953868503918561476612) (lf 981901273039798348) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15638257833) (lf 990885382684229640) (lf 15638257833) (lf 15638257833)) (node (lf 3522881) (lf 111063023042616) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 3473789) (lf 101162855039032) (lf 13221601413)) (node (lf 31338833174537) (lf 1080949679992438812) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436448785) (lf 1004413777510744084) (lf 5436448785) (lf 5436448785)) (node (lf 1990771) (lf 801717704855011340) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 10939727916) (lf 13892706439) (lf 13892706439)) (node (lf 16308920467) (lf 927833887450169384) (lf 16308920467) (lf 16308920467)) (node (lf 1549304248285167640) (lf 14967079004) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 140754468946156) (lf 81369229656084) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 14429642887) (lf 864770297587662864) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 7084387493895012302902) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 1044950575089516626) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 127554489745446) (lf 3375389) (lf 3375389))) (node (node (lf 1269903) (lf 83570937135128) (lf 1269903) (lf 1269903)) (node (lf 15503909063) (lf 1080977168320561230) (lf 15503909063) (lf 15503909063)) (node (lf 16040943819) (lf 891810587452260360) (lf 16040943819) (lf 16040943819)) (node (lf 3244363) (lf 120959433146436) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9739988966106397196292) (lf 1080953530431176720) (lf 990907372917112892) (lf 9739988966106397196292)) (node (lf 127555698237604) (lf 864776895462899740) (lf 127555698237604) (lf 127555698237604)) (node (lf 8043744303020015894674) (lf 891817740586237988) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724936103172250566740) (lf 8117450174931155845132) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3422724115) (lf 100066497495094) (lf 3422724115) (lf 3422724115)) (node (lf 30239992635415) (lf 1134999473396580392) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 1062954527366152242) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 93469494558756) (lf 2056431) (lf 2056431))) (node (node (lf 101165808427156) (lf 864770301345923088) (lf 101165808427156) (lf 101165808427156)) (node (lf 68723839311901) (lf 8855301948771138011194) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676901) (lf 828739301008310280) (lf 15906676901) (lf 15906676901)) (node (lf 3162411) (lf 111062083518506) (lf 3162411) (lf 3162411))) (node (node (lf 270353) (lf 7084387477402337886232) (lf 270353) (lf 270353)) (node (lf 129207314800843) (lf 122606686879752) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824881924623630630956) (lf 990899676335603720) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3178841) (lf 950352) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286739) (lf 3260777) (lf 909824986633027634) (lf 286739)) (node (lf 10773348923201055662114) (lf 8855364980474223640600) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 59928820162629) (lf 1004393985764278284) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194343) (lf 7231790286609372577804) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155085) (lf 819744752848519196) (lf 1062957271984472132) (lf 1155085)) (node (lf 33538124849165) (lf 9298140883638609985564) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132995510293) (lf 122606687518758) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615707) (lf 91269397528596) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182981046450943836164) (lf 1080981569252753494) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737953558553) (lf 119852807847980) (lf 35737953558553) (lf 35737953558553)) (node (lf 1135028616763703452) (lf 14966227004) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050817) (lf 990882084149493796) (lf 17249050817) (lf 17249050817))) (node (node (lf 51131384569869) (lf 9298239956233342550032) (lf 51131384569869) (lf 51131384569869)) (node (lf 140750441922720) (lf 954868682172563520) (lf 140750441922720) (lf 140750441922720)) (node (lf 66528037642343) (lf 90165322481672) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178809) (lf 107764085456946) (lf 3178809) (lf 3178809)))) (node (node (node (lf 872488965) (lf 3228021) (lf 101162854875192) (lf 872488965)) (node (lf 100616656707719) (lf 6862945485923151052828) (lf 100616656707719) (lf 100616656707719)) (node (lf 113813078204559) (lf 1004393986301149204) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510992464) (lf 9395732492) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 85771571798148) (lf 92367030345768) (lf 85771571798148) (lf 85771571798148)) (node (lf 1071961176664260774) (lf 819747496258879528) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108007568553951430) (lf 1826876) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329366077) (lf 115458653700116) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7822122132367603810436) (lf 7084252365015470014480) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107875993) (lf 131949449314348) (lf 101717107875993) (lf 101717107875993)) (node (lf 106994141370981130044981282) (lf 122608835002438) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260685) (lf 8707854084876131860516) (lf 3260685) (lf 3260685))) (node (node (lf 990878240020267148) (lf 756688308335345688) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15369674949) (lf 981902372551442508) (lf 15369674949) (lf 15369674949)) (node (lf 16175145129) (lf 12348489736) (lf 16175145129) (lf 16175145129)) (node (lf 3227973) (lf 12348981304) (lf 3227973) (lf 3227973)))) (node (node (node (lf 882795696851353733) (lf 3408255) (lf 107757508788284) (lf 882795696851353733)) (node (lf 57728185999397) (lf 6863008536317934354460) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728595) (lf 1062972117538930708) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 828739302619283468) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143082815497) (lf 819750800632234030) (lf 18143082815497) (lf 18143082815497)) (node (lf 12416606373) (lf 92367030419496) (lf 12416606373) (lf 12416606373)) (node (lf 51133398212635) (lf 15839518828) (lf 51133398212635) (lf 51133398212635)) (node (lf 140754468831452) (lf 8117450179329202356244) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 31337759285257) (lf 1080943082922672144) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998078634) (lf 7822284278442500816950) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047258181) (lf 1044956072647655516) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 882796790993616934) (lf 3522845) (lf 3522845))) (node (node (lf 1564823) (lf 783709903146827800) (lf 1564823) (lf 1564823)) (node (lf 15637995717) (lf 1080980466855444564) (lf 15637995717) (lf 15637995717)) (node (lf 15772246187) (lf 1044932977064558600) (lf 15772246187) (lf 15772246187)) (node (lf 3408207) (lf 13288210502) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9740061028098951421956) (lf 89620398571544) (lf 1062970465587003452) (lf 9740061028098951421956)) (node (lf 90068884532266470469812234) (lf 864776898415689756) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1744981) (lf 1004423674189283364) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 909804095912099852) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 1135007172595253302) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 100063611633708) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869853) (lf 882810542673657912) (lf 6241869853) (lf 6241869853)) (node (lf 2023647) (lf 101166076067876) (lf 2023647) (lf 2023647))) (node (node (lf 6107389979) (lf 963849490866470928) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 1135009369000869946) (lf 516155) (lf 516155)) (node (lf 7449944167) (lf 76971182751752) (lf 7449944167) (lf 7449944167)) (node (lf 3375405) (lf 11409457194) (lf 3375405) (lf 3375405))) (node (node (lf 12953329821) (lf 9297996766251510611992) (lf 12953329821) (lf 12953329821)) (node (lf 1053962173398212802) (lf 105015306240008) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 110016824881924623227781164) (lf 108859436351496) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3539291) (lf 129757136912476) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 1044932977064804402) (lf 1204357)) (node (lf 11342749829) (lf 8855392002071987912728) (lf 11342749829) (lf 11342749829)) (node (lf 59928820162573) (lf 860285394758287372) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943791) (lf 8707529812508821061644) (lf 16040943791) (lf 16040943791))) (node (node (lf 42334217707533) (lf 927831143905607708) (lf 990907372917112912) (lf 42334217707533)) (node (lf 11068532865973856059404) (lf 837761893560320040) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 121510330785941) (lf 860288695306485802) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599019) (lf 7453250299084138692628) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537312403) (lf 131952335061104) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136281) (lf 954876376337989676) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827031) (lf 1062972120760156228) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 7453376408669798318116) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280076) (lf 7084252369413516525592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 1080969471739166784) (lf 614467) (lf 614467)) (node (lf 13282196226605860044900) (lf 801731996492808200) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178813) (lf 115460666966066) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 8707746009480191049784) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 9297915703657241051164) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1071978770998018190) (lf 14966489108) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507192107241) (lf 9395896332) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301985295) (lf 102265520603180) (lf 5301985295) (lf 5301985295)) (node (lf 1466419) (lf 837761894768394280) (lf 1466419) (lf 1466419)) (node (lf 712789) (lf 13557555274) (lf 712789) (lf 712789)) (node (lf 114852675792889672658419772) (lf 9933062164) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838921751) (lf 9297861653864642740240) (lf 5838921751) (lf 5838921751)) (node (lf 864792845495894168) (lf 819750797746552878) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1876131) (lf 1004423676739420234) (lf 1876131) (lf 1876131)) (node (lf 3490065) (lf 765703200144965670) (lf 3490065) (lf 3490065))) (node (node (lf 221199) (lf 837753097467297816) (lf 221199) (lf 221199)) (node (lf 1630279) (lf 1135026961187029068) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 13556596744) (lf 8255283307) (lf 8255283307)) (node (lf 3162439) (lf 655420) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 734172510832263184) (lf 990900775847247932) (lf 4765048839)) (node (lf 101716168335525) (lf 819740902141902876) (lf 101716168335525) (lf 101716168335525)) (node (lf 102158438002440724053245970) (lf 1004396186398179364) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16309182643) (lf 882782497342455820) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389081661512712200) (lf 927837191689322542) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 101167016476820) (lf 927833890268758056) (lf 101167016476820) (lf 101167016476820)) (node (lf 121510733439179) (lf 1004410480989077554) (lf 121510733439179) (lf 121510733439179)) (node (lf 974959) (lf 8707773011286746021908) (lf 974959) (lf 974959))) (node (node (lf 3825410057) (lf 7600842263873569800208) (lf 3825410057) (lf 3825410057)) (node (lf 35738222026797) (lf 954863182198439990) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315693605) (lf 127556167565416) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 1062940778772955174) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627507527822) (lf 6863008534118911098904) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15570878660) (lf 1080981566367072342) (lf 15570878660) (lf 15570878660)) (node (lf 62129722712141) (lf 101160438923272) (lf 62129722712141) (lf 62129722712141)) (node (lf 3211601) (lf 120959835799626) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2885787659) (lf 837759151089598488) (lf 909834882237677636) (lf 2885787659)) (node (lf 129205167022219) (lf 963856087936237596) (lf 129205167022219) (lf 129205167022219)) (node (lf 5704933397) (lf 122606553301028) (lf 5704933397) (lf 5704933397)) (node (lf 16577781943) (lf 1044912086343876620) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 981886984287633466) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 1080966172666970156) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369941) (lf 909832140437930040) (lf 8389369941) (lf 8389369941)) (node (lf 9445859000902036996286) (lf 111061680865316) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698127515) (lf 7822347307946563190800) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 9298113878533520130106) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 76973598670856) (lf 6912794663) (lf 6912794663)) (node (lf 3408175) (lf 828755797709619242) (lf 3408175) (lf 3408175))) (node (node (lf 864779649611399312) (lf 8855301930079440338968) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 8634058124478159274122) (lf 122608700391432) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416036) (lf 129749620490248) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3440993) (lf 15838642284) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 945853783786094642) (lf 90117)) (node (lf 417827) (lf 963853888912982040) (lf 417827) (lf 417827)) (node (lf 51132458688581) (lf 122610311200776) (lf 51132458688581) (lf 51132458688581)) (node (lf 1957999) (lf 1062970465587003400) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 1080953530968047640) (lf 107759924805700) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 7896134290838605381660) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241820741) (lf 1004410480183771174) (lf 6241820741) (lf 6241820741)) (node (lf 8658034805) (lf 8707854071681992327180) (lf 8658034805) (lf 8658034805))) (node (node (lf 14161436819) (lf 1080969474624847936) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 954868679756480556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718491165) (lf 105015709433912) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658034801) (lf 11006804004) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698373275) (lf 8043735258429244735504) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705601592) (lf 1080969471202000960) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911047) (lf 882786895388639240) (lf 16040911047) (lf 16040911047)) (node (lf 3227955) (lf 1044928579018129450) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1335431) (lf 3375473) (lf 990889782341763122) (lf 1335431)) (node (lf 30239321546759) (lf 963853891194765336) (lf 30239321546759) (lf 30239321546759)) (node (lf 100344827939109294114947084) (lf 909832137485139980) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1974385) (lf 8560027917512914272268) (lf 1974385) (lf 1974385))) (node (node (lf 86321394720907) (lf 783718705078321192) (lf 990907374527807570) (lf 86321394720907)) (node (lf 11142112669538808283150) (lf 963862685005742120) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 117112082825364) (lf 1062972119015325738) (lf 117112082825364) (lf 117112082825364)) (node (lf 16846250203) (lf 97866467393556) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268876933) (lf 7895891089861657165840) (lf 10268876933) (lf 10268876933)) (node (lf 11511308765289750265880) (lf 116556286296108) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 843877) (lf 945864786217418822) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 909817292467552292) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682645) (lf 756688303235072024) (lf 121506840682645) (lf 121506840682645)) (node (lf 1728707) (lf 1080977167783411788) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860028456) (lf 828755793682972680) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3440961) (lf 12348522552) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 990893079265935416) (lf 4630814725)) (node (lf 31338833174565) (lf 954848888547016732) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436465169) (lf 1004410478975811604) (lf 5436465169) (lf 5436465169)) (node (lf 140753663541484) (lf 9396191244) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745222795) (lf 117658683621420) (lf 11745222795) (lf 11745222795)) (node (lf 16308953267) (lf 7822284270745919422504) (lf 16308953267) (lf 16308953267)) (node (lf 991317) (lf 14094426194) (lf 991317) (lf 991317)) (node (lf 139105067180253) (lf 828743699323617300) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12282159251) (lf 8855193839290336739344) (lf 12282159251) (lf 12282159251)) (node (lf 67623924949035) (lf 954858786567913518) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925283) (lf 14966227024) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 108862791794726) (lf 3277077) (lf 3277077))) (node (node (lf 1564833) (lf 963853888912719896) (lf 1564833) (lf 1564833)) (node (lf 14430101703) (lf 8855392031758801862734) (lf 14430101703) (lf 14430101703)) (node (lf 16846266603) (lf 950280) (lf 16846266603) (lf 16846266603)) (node (lf 3342663) (lf 950332) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13356032135) (lf 837759150552727568) (lf 127550328799292) (lf 13356032135)) (node (lf 1044936279962468516) (lf 8855274910680699322396) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 133605361361107) (lf 860288694903832612) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724936103172250681428) (lf 1044912086343712780) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10738606222) (lf 1135002774548742190) (lf 10738606222) (lf 10738606222)) (node (lf 12349374612) (lf 981877085797302312) (lf 12349374612) (lf 12349374612)) (node (lf 9224371956933029675162) (lf 1004418177570586674) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105567) (lf 7453232293481722200100) (lf 2105567) (lf 2105567))) (node (node (lf 828750302635278484) (lf 864770298393133072) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723570860061) (lf 7600923351756606799930) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241477) (lf 765688905285599240) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 11408998442) (lf 3326245) (lf 3326245))) (node (node (lf 4362346521) (lf 8855256894083166552088) (lf 4362346521) (lf 4362346521)) (node (lf 58829979623499) (lf 122605478772744) (lf 58829979623499) (lf 58829979623499)) (node (lf 59930162339885) (lf 129749620326408) (lf 59930162339885) (lf 59930162339885)) (node (lf 3277139) (lf 14764703824) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 90119) (lf 3342691) (lf 882803388868755506) (lf 90119)) (node (lf 1466531) (lf 1134990677303197720) (lf 1466531) (lf 1466531)) (node (lf 51132458688525) (lf 14966226952) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584210991) (lf 6272559594774731063308) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 756694358065217564) (lf 990899677946413124) (lf 13624369291)) (node (lf 33538124898317) (lf 954848890963263516) (lf 33538124898317) (lf 33538124898317)) (node (lf 5704818709) (lf 1004418176765280294) (lf 5704818709) (lf 5704818709)) (node (lf 8121032761) (lf 90169885884436) (lf 8121032761) (lf 8121032761))) (node (node (lf 83418980732527781374738436) (lf 981897979403911246) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 113254932774956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053717661) (lf 122609640030268) (lf 139103053717661) (lf 139103053717661)) (node (lf 8657969217) (lf 828752496758816804) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537050976269) (lf 963849493148254224) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115624272032) (lf 927847084408291392) (lf 106115624272032) (lf 106115624272032)) (node (lf 15503777959) (lf 81371645247496) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 8707908131370195288106) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3539313) (lf 101160438956088) (lf 1335443)) (node (lf 100617059377319) (lf 9298239960631389061144) (lf 100617059377319) (lf 100617059377319)) (node (lf 12322785372643846045710) (lf 1062972117002059788) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 70926084153425) (lf 8560054939110678544396) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 79174300680324) (lf 1080956280485314600) (lf 79174300680324) (lf 79174300680324)) (node (lf 96218744414351) (lf 783718699239850024) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839151175) (lf 12819300408) (lf 5839151175) (lf 5839151175)) (node (lf 68727732084829) (lf 108861583835156) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 117108525670533) (lf 6198808649475800924176) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416639129) (lf 1080983764853276716) (lf 12416639129) (lf 12416639129)) (node (lf 942183) (lf 1044943978019749958) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 90167738761252) (lf 3293449) (lf 3293449))) (node (node (lf 8117288054694580748428) (lf 7822176175558769311768) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953940561512599404548) (lf 1080980466318344268) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175145189) (lf 1062942977795899400) (lf 16175145189) (lf 16175145189)) (node (lf 3547567) (lf 12348686392) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3539325) (lf 945857084602859576) (lf 11074183301)) (node (lf 57728185999399) (lf 85769960390684) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843418129) (lf 122605479264276) (lf 62127843418129) (lf 62127843418129)) (node (lf 7852679251) (lf 8707664920497642422284) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892968591) (lf 13087211564) (lf 13892968591) (lf 13892968591)) (node (lf 133603213631667) (lf 963862685006004264) (lf 133603213631667) (lf 133603213631667)) (node (lf 1794139) (lf 15570821224) (lf 1794139) (lf 1794139)) (node (lf 140754468946140) (lf 81371645575188) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14429905047) (lf 79169937834000) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 8043618185729653817398) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 1062972121699680338) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 129753513033766) (lf 3391773) (lf 3391773))) (node (node (lf 1564827) (lf 1134990677302935576) (lf 1564827) (lf 1564827)) (node (lf 14430036103) (lf 1135020364117508174) (lf 14430036103) (lf 14430036103)) (node (lf 16040943787) (lf 97861903990792) (lf 16040943787) (lf 16040943787)) (node (lf 3391821) (lf 127556503011396) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740061023700435124228) (lf 1134996725959720976) (lf 1044950569250865212) (lf 9740061023700435124228)) (node (lf 1400875) (lf 7600923335263932383260) (lf 1400875) (lf 1400875)) (node (lf 8929188018558074372242) (lf 1004411579561197604) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 8560172032700990390284) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 927841589735833654) (lf 5570207763) (lf 5570207763)) (node (lf 65424633258023) (lf 95665565057068) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241869909) (lf 1062972119552196658) (lf 6241869909) (lf 6241869909)) (node (lf 2056415) (lf 765702101975515172) (lf 2056415) (lf 2056415))) (node (node (lf 1269787) (lf 9298023783451228373008) (lf 1269787) (lf 1269787)) (node (lf 68723570745373) (lf 864793391090106426) (lf 68723570745373) (lf 68723570745373)) (node (lf 15369543845) (lf 76969840574472) (lf 15369543845) (lf 15369543845)) (node (lf 3244331) (lf 11409162282) (lf 3244331) (lf 3244331))) (node (node (lf 532513) (lf 837753098675372056) (lf 532513) (lf 532513)) (node (lf 120410416439435) (lf 105014769303560) (lf 120410416439435) (lf 120410416439435)) (node (lf 110016382146554406048989228) (lf 1062957271447273480) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3211609) (lf 129756465823826) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 909824989048946738) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 927825094175735832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388872717) (lf 860280996711710732) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194319) (lf 7453151215494289850380) (lf 16175194319) (lf 16175194319))) (node (node (lf 15944059559947) (lf 837759151358033948) (lf 1044946171204337738) (lf 15944059559947)) (node (lf 59927477723173) (lf 1134992876326813724) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327672045589) (lf 12819185706) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615675) (lf 93468420816916) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182981046451145187332) (lf 117658683899990) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524816023607) (lf 131948912148524) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553297944732) (lf 1004411581708681284) (lf 138553297944732) (lf 138553297944732)) (node (lf 17248952513) (lf 7453367401470543560740) (lf 17248952513) (lf 17248952513))) (node (node (lf 85835946946058649289785356) (lf 702645107706527768) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1153027620231119008) (lf 9298113881832055013440) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 62129454243881) (lf 990882084149297160) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309881) (lf 108863597101106) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1409359877) (lf 3277173) (lf 7453367412465659838520) (lf 1409359877)) (node (lf 127005875314855) (lf 7084306414808068325404) (lf 127005875314855) (lf 127005875314855)) (node (lf 1071978770998051014) (lf 860280997248581652) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577380161132323242064) (lf 107761535320076) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1171471) (lf 1134999476013858856) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 819747499211669544) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 999917328870719638) (lf 13154902084) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329235005) (lf 120956211920916) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237015) (lf 702640711807500304) (lf 1237015) (lf 1237015)) (node (lf 12953526441) (lf 1135039055815114796) (lf 12953526441) (lf 12953526441)) (node (lf 1892581) (lf 122609103142986) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 8707908128071660404772) (lf 3293453) (lf 3293453))) (node (node (lf 990879889489035404) (lf 9297915701458217795608) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14295801989) (lf 117655797940300) (lf 14295801989) (lf 14295801989)) (node (lf 1080992019110461608) (lf 491528) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3260741) (lf 13153894460) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1105927) (lf 3506559) (lf 1044942872669356092) (lf 1105927)) (node (lf 57727112224777) (lf 7084369465202851627036) (lf 57727112224777) (lf 57727112224777)) (node (lf 63228026216531) (lf 122605479559188) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880243) (lf 8560117989505461846028) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361882121) (lf 837765199141748782) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416606357) (lf 1134999473396219944) (lf 12416606357) (lf 12416606357)) (node (lf 50033349713947) (lf 1564788) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056891) (lf 8707745989688981749780) (lf 1056891) (lf 1056891))) (node (node (lf 1677893641) (lf 79172890624016) (lf 1677893641) (lf 1677893641)) (node (lf 1126004372998078618) (lf 8855301946572114755638) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047258149) (lf 1062972122370768988) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 891803990382575654) (lf 3359007) (lf 3359007))) (node (node (lf 1826967) (lf 7822203197156533583896) (lf 1826967) (lf 1826967)) (node (lf 15570878660) (lf 9298239993616737894484) (lf 15570878660) (lf 15570878660)) (node (lf 9224444023324234301610) (lf 1062947375842476040) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457359) (lf 129755660517446) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1138699) (lf 107212584615960) (lf 120954064437308) (lf 1138699)) (node (lf 102816082649227) (lf 9298023790048298139676) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241820755) (lf 1044940127917113380) (lf 6241820755) (lf 6241820755)) (node (lf 16577880279) (lf 8117477196528920117260) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659219) (lf 864793393975787578) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 864793387331960876) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398229021) (lf 1004410481391730744) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023615) (lf 11006345252) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 1080943082922934288) (lf 10537361555) (lf 10537361555)) (node (lf 516151) (lf 7822347331036307374138) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 990868890009567240) (lf 7986815079) (lf 7986815079)) (node (lf 3391789) (lf 6789203553321033809962) (lf 3391789) (lf 3391789))) (node (node (lf 10805780625) (lf 864774696439644184) (lf 10805780625) (lf 10805780625)) (node (lf 981897982089117834) (lf 122607492284424) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104396091627) (lf 1062960569982205960) (lf 139104396091627) (lf 139104396091627)) (node (lf 3318163) (lf 14764900444) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3260781) (lf 97864320155698) (lf 1335429)) (node (lf 15369314469) (lf 954846691940007960) (lf 15369314469) (lf 15369314469)) (node (lf 59929625468997) (lf 860288693293219852) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040911055) (lf 6125057699778824273932) (lf 16040911055) (lf 16040911055))) (node (node (lf 42334217805837) (lf 1080953531236483100) (lf 1062970465587003472) (lf 42334217805837)) (node (lf 11068532865973856010252) (lf 864783491727196200) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 117112149942421) (lf 122606955495466) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599003) (lf 765693305882492948) (lf 16980599003) (lf 16980599003))) (node (node (lf 117108525670547) (lf 6715299469142098378768) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953443865) (lf 1080977167783411756) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827023) (lf 107764958265412) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 891802891542118436) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 702645109854011416) (lf 86322065875085) (lf 86322065875085)) (node (lf 680003) (lf 9298239982621621616704) (lf 680003) (lf 680003)) (node (lf 108807751488355205487820840) (lf 91264834125832) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3277117) (lf 120958225186866) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 882806689819557944) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 819740897712635932) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092016033906830) (lf 1004400583371014164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419347177) (lf 115458116829196) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731956875) (lf 105564055535660) (lf 9731956875) (lf 9731956875)) (node (lf 11289920813158002606098) (lf 7822257249148155150376) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5839167513) (lf 14966931530) (lf 5839167513) (lf 5839167513)) (node (lf 114852675792889672658288700) (lf 7231925398996240449556) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893331) (lf 756683905188560912) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 864786791067549742) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 1062960575552520266) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 97867675353126) (lf 3522833) (lf 3522833))) (node (node (lf 10551816850932691550222) (lf 864774695634173976) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 47834057990151) (lf 131949449314380) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742795) (lf 655368) (lf 7315742795) (lf 7315742795)) (node (lf 3211591) (lf 14093533244) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 756694357259911184) (lf 1044943972181000252) (lf 11208351879)) (node (lf 128104447402149) (lf 7084387479601361141788) (lf 128104447402149) (lf 128104447402149)) (node (lf 102158438020455122562727954) (lf 12819136548) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1126035163082014898) (lf 891789696731414540) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 87970662170764) (lf 954858789453594670) (lf 87970662170764) (lf 87970662170764)) (node (lf 12349489316) (lf 7896161319033439420456) (lf 12349489316) (lf 12349489316)) (node (lf 138003542139091) (lf 891817741525762098) (lf 138003542139091) (lf 138003542139091)) (node (lf 14093889000144529899582) (lf 8707854076080038838292) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 101715094462613) (lf 7084369458605781860368) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738222026781) (lf 100063611813942) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564549) (lf 129755190820972) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 945847188998209574) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 7084369463003828371480) (lf 1318945) (lf 1318945)) (node (lf 1900742) (lf 1135026961187274842) (lf 1900742) (lf 1900742)) (node (lf 59930564993069) (lf 1062950674377408520) (lf 59930564993069) (lf 59930564993069)) (node (lf 3244369) (lf 127556905664586) (lf 3244369) (lf 3244369)))) (node (node (node (lf 5033271307) (lf 864780748853870616) (lf 8117477227315245695044) (lf 5033271307)) (node (lf 837765199679471754) (lf 981870486714155036) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327672045651) (lf 12819152934) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577650871) (lf 1062926485121794060) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 1080966176089964602) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 102262634922028) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820701) (lf 122607895183416) (lf 6241820701) (lf 6241820701)) (node (lf 2105473) (lf 11006509092) (lf 2105473) (lf 2105473))) (node (node (lf 12550627475) (lf 7896134284241535614992) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 9298140900131284402234) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 765693303332175880) (lf 16040927463) (lf 16040927463)) (node (lf 3457327) (lf 882798990016872490) (lf 3457327) (lf 3457327))) (node (node (lf 1335331) (lf 864774699392434200) (lf 1335331) (lf 1335331)) (node (lf 44535388921925) (lf 108864469516296) (lf 44535388921925) (lf 44535388921925)) (node (lf 131957302051044) (lf 7785283592) (lf 131957302051044) (lf 131957302051044)) (node (lf 3473761) (lf 828760191998033970) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 990889780730888242) (lf 155653)) (node (lf 1351843) (lf 981868287690899480) (lf 1351843) (lf 1351843)) (node (lf 59928551710789) (lf 127556167467016) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211051) (lf 1062977062656868360) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624254603) (lf 89620399194136) (lf 8117513256112264724548) (lf 13624254603)) (node (lf 33538124898341) (lf 8855364982673246896156) (lf 33538124898341) (lf 33538124898341)) (node (lf 7852499029) (lf 1004411579695415334) (lf 7852499029) (lf 7852499029)) (node (lf 8121131113) (lf 8707908114877520871436) (lf 8121131113) (lf 8121131113))) (node (node (lf 7748434236364146507923) (lf 105564055994432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 1080969471201902636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766869) (lf 122607895478328) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056889) (lf 7453286336677250744356) (lf 1056889) (lf 1056889))) (node (node (lf 8043618171440365453450) (lf 8855391997673941401616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96718788228421268288241696) (lf 105561169952832) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 945837291111350280) (lf 16040911015) (lf 16040911015)) (node (lf 3277107) (lf 7453367404769078444074) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1204363) (lf 3457393) (lf 8707908135768241799218) (lf 1204363)) (node (lf 56628540153895) (lf 981868289704280088) (lf 56628540153895) (lf 56628540153895)) (node (lf 100344827939109294114897932) (lf 122604942393356) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856946281) (lf 6272640659568023879692) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86321394720901) (lf 819747502097350696) (lf 8707908158857985982556) (lf 86321394720901)) (node (lf 11142328850567594852390) (lf 981877083783659560) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 990909030104334484) (lf 105014769909802) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846250171) (lf 101165002326036) (lf 16846250171) (lf 16846250171))) (node (node (lf 117108257235077) (lf 8855121781696298680336) (lf 117108257235077) (lf 117108257235077)) (node (lf 11511308769138242289688) (lf 1135023662652096556) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 876645) (lf 1004418178912763974) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 945846087204864036) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682637) (lf 6715371531134182948888) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 113257751363660) (lf 1613893) (lf 1613893)) (node (lf 16175145191) (lf 882798990016725000) (lf 16175145191) (lf 16175145191)) (node (lf 3473729) (lf 107764488110136) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 1044936275599687736) (lf 10000375941)) (node (lf 22542605918217) (lf 963856087935975452) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843434513) (lf 1004411578487455764) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541480) (lf 6789203536828359393292) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892706443) (lf 119857706909740) (lf 13892706443) (lf 13892706443)) (node (lf 12550824083) (lf 864783495485456424) (lf 12550824083) (lf 12550824083)) (node (lf 696345) (lf 14966997074) (lf 696345) (lf 696345)) (node (lf 141304224653533) (lf 8707691946493453205524) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14429642899) (lf 756683910288834576) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 9298113871936450363438) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 990907379560972370) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 111061815083046) (lf 3293461) (lf 3293461))) (node (node (lf 1826977) (lf 981868287690637336) (lf 1826977) (lf 1826977)) (node (lf 15503843527) (lf 954876378753957966) (lf 15503843527) (lf 15503843527)) (node (lf 15906726091) (lf 97860561813512) (lf 15906726091) (lf 15906726091)) (node (lf 3162443) (lf 111063828348996) (lf 3162443) (lf 3162443)))) (node (node (node (lf 22541666164741) (lf 864780748316999696) (lf 129749620490300) (lf 22541666164741)) (node (lf 127554691580068) (lf 837755300651417628) (lf 127554691580068) (lf 127554691580068)) (node (lf 120410819158163) (lf 1004403882979688484) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724918087124272316500) (lf 7453367388276404027404) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10738606220) (lf 837769597188259894) (lf 10738606220) (lf 10738606220)) (node (lf 1499191) (lf 9298140890235679752232) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 1004423675128807474) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105535) (lf 747687703466000420) (lf 2105535) (lf 2105535))) (node (node (lf 101165338640532) (lf 7600923328666862616592) (lf 101165338640532) (lf 101165338640532)) (node (lf 35738221912093) (lf 7822284280641524072506) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638241445) (lf 9395339272) (lf 15638241445) (lf 15638241445)) (node (lf 3309863) (lf 107763548586026) (lf 3309863) (lf 3309863))) (node (node (lf 270361) (lf 819738703118647320) (lf 270361) (lf 270361)) (node (lf 99740291179273090748661770) (lf 105014366601224) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792233005) (lf 909834881834975240) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293523) (lf 15570108496) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 155655) (lf 3178857) (lf 8707746006181656166450) (lf 155655)) (node (lf 1351717) (lf 7822347312344609701912) (lf 1351717) (lf 1351717)) (node (lf 59928551710733) (lf 860268902083624972) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449731119) (lf 81373255860236) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624500363) (lf 89620667007004) (lf 8707908145663846449220) (lf 13624500363)) (node (lf 59927477723179) (lf 9298113862040845713436) (lf 59927477723179) (lf 59927477723179)) (node (lf 7852433429) (lf 1004423674323501094) (lf 7852433429) (lf 7852433429)) (node (lf 113643749955258445950943288) (lf 7453223277486374420500) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182981046451145187346) (lf 1080977171206242382) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1515577) (lf 116553870311468) (lf 1515577) (lf 1515577)) (node (lf 138553297944788) (lf 122610311200828) (lf 138553297944788) (lf 138553297944788)) (node (lf 1056833) (lf 8707691955289546227748) (lf 1056833) (lf 1056833))) (node (node (lf 51129237020685) (lf 9298140877041540218896) (lf 51129237020685) (lf 51129237020685)) (node (lf 140750441922744) (lf 9298086860234290741312) (lf 140750441922744) (lf 140750441922744)) (node (lf 9076870068535266164902) (lf 747687700647411720) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473719) (lf 101167015591986) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7158066364012550996100) (lf 3178869) (lf 1044936275599523896) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 1134990677303558168) (lf 96218610196615) (lf 96218610196615)) (node (lf 12322920481182758551566) (lf 105012756643852) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 111225898279995991999184976) (lf 97865930522636) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 85771571798154) (lf 92367030124579) (lf 85771571798154) (lf 85771571798154)) (node (lf 131403384971431) (lf 783718702192640040) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116164807) (lf 14966784056) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926889558109) (lf 111060607123476) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14295474325) (lf 702640709660016656) (lf 14295474325) (lf 14295474325)) (node (lf 106115288719529) (lf 119854821228588) (lf 106115288719529) (lf 106115288719529)) (node (lf 942187) (lf 1062972120894373958) (lf 942187) (lf 942187)) (node (lf 3326217) (lf 945846089486581796) (lf 3326217) (lf 3326217))) (node (node (lf 990879889489084564) (lf 7895963151853741735960) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953940565910645915652) (lf 116556286296140) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789388457) (lf 93466273333256) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178821) (lf 127555697705016) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 8707908139066776682552) (lf 13221666949)) (node (lf 57727112241161) (lf 1134992876326191132) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583965201) (lf 1004418175557320724) (lf 7583965201) (lf 7583965201)) (node (lf 7852679219) (lf 7231952416195958210572) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600842263877932630150) (lf 138549404860460) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133603213598867) (lf 981877083783921704) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278219) (lf 15571083368) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606910172) (lf 7453367392674450538516) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 7896026202252887867526) (lf 927820693310373904) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001260109979) (lf 837769594302578742) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315726437) (lf 115461539659858) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 11141021734) (lf 3473693) (lf 3473693))) (node (node (lf 1826971) (lf 6715398552731947221016) (lf 1826971) (lf 1826971)) (node (lf 127008023109831) (lf 963886876543598676) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 945853783786012680) (lf 16846250187) (lf 16846250187)) (node (lf 3490125) (lf 129755526299716) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9740061028098481635332) (lf 734172511369134104) (lf 115456506216508) (lf 9740061028098481635332)) (node (lf 32438747504683) (lf 7822284264148849655836) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206032956583854226) (lf 909832139095752740) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147479) (lf 8707745985290935238668) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570224147) (lf 1080963977066709046) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407855654) (lf 864791188308672556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241869901) (lf 105015306780722) (lf 6241869901) (lf 6241869901)) (node (lf 2056383) (lf 8117333094534983532580) (lf 2056383) (lf 2056383))) (node (node (lf 3959660571) (lf 927820693310636048) (lf 3959660571) (lf 3959660571)) (node (lf 11658900734477227884572) (lf 9298023806540972556346) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1062977070777794724) (lf 882782497342062600) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3260715) (lf 127554758180906) (lf 3260715) (lf 3260715))) (node (node (lf 10805813401) (lf 7822257240352062128152) (lf 10805813401) (lf 10805813401)) (node (lf 129206509461643) (lf 1564680) (lf 129206509461643) (lf 129206509461643)) (node (lf 110016824881924623630434348) (lf 107759924707336) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3359067) (lf 14093811794) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 945853783786258482) (lf 1106053)) (node (lf 10773348921001831055364) (lf 7896161310237346398232) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59929625501773) (lf 12818939916) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175194287) (lf 666609716033650700) (lf 16175194287) (lf 16175194287))) (node (node (lf 24740957921293) (lf 864780749122306076) (lf 1062960569982255178) (lf 24740957921293)) (node (lf 59926403915789) (lf 783718697226567720) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135043605) (lf 14966669354) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255135803) (lf 6567806583544469602324) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268876947) (lf 1080983768276009050) (lf 10268876947) (lf 10268876947)) (node (lf 31339772715033) (lf 8053686316) (lf 31339772715033) (lf 31339772715033)) (node (lf 138553297895580) (lf 1004418178778546244) (lf 138553297895580) (lf 138553297895580)) (node (lf 141304157569216) (lf 8707745998485074772004) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 85837127537679366701088780) (lf 6715317487938654404632) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 565315) (lf 963875881427320896) (lf 565315) (lf 565315)) (node (lf 66527500754985) (lf 765703198936973320) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359035) (lf 111062620389426) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3309941) (lf 882806687403638840) (lf 2483101701)) (node (lf 100617059360903) (lf 756690504405811228) (lf 100617059360903) (lf 100617059360903)) (node (lf 999912930287337614) (lf 1004396185324437524) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577380161132323209296) (lf 108861046964236) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 3154255887) (lf 95668450738220) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664227982) (lf 9297978760649094119464) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553951382) (lf 14966882372) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68726792364093) (lf 127553281785876) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3691192343) (lf 7822122127965194256400) (lf 3691192343) (lf 3691192343)) (node (lf 12953526425) (lf 138546787581996) (lf 12953526425) (lf 12953526425)) (node (lf 1925349) (lf 1004418179181199434) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 1062939679798427684) (lf 3326221) (lf 3326221))) (node (node (lf 270363) (lf 783709901133545496) (lf 270363) (lf 270363)) (node (lf 15369543813) (lf 1135024762163740748) (lf 15369543813) (lf 15369543813)) (node (lf 1925227) (lf 13153894408) (lf 1925227) (lf 1925227)) (node (lf 3293509) (lf 13288128572) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617319431) (lf 3539327) (lf 107759924707388) (lf 2617319431)) (node (lf 57728185999369) (lf 819740899189112860) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033618214931) (lf 1004393987374891044) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315731) (lf 8707691942095406694412) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035389081661512728588) (lf 864786796906020910) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12013838485) (lf 7822347321140702724136) (lf 12013838485) (lf 12013838485)) (node (lf 12765696388745191374874) (lf 1826932) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1056879) (lf 8117477200926966628372) (lf 1056879) (lf 1056879))) (node (node (lf 3825410069) (lf 1134986279256424464) (lf 3825410069) (lf 3825410069)) (node (lf 1126004372998013082) (lf 864791192066850870) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852630117) (lf 120959097798748) (lf 7852630117) (lf 7852630117)) (node (lf 3473695) (lf 990883183661121574) (lf 3473695) (lf 3473695))) (node (node (lf 1564815) (lf 7895990173451506008088) (lf 1564815) (lf 1564815)) (node (lf 1622212) (lf 1135023662652391508) (lf 1622212) (lf 1622212)) (node (lf 1941613) (lf 97864319909896) (lf 1941613) (lf 1941613)) (node (lf 3490127) (lf 13288505414) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1006739467) (lf 783715955561054232) (lf 1062977062656868412) (lf 1006739467)) (node (lf 129205167055019) (lf 927827290380402716) (lf 129205167055019) (lf 129205167055019)) (node (lf 5704933445) (lf 1062972118612672548) (lf 5704933445) (lf 5704933445)) (node (lf 16577880247) (lf 8707773006888699510796) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 102265520750650) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 102259682132012) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 891817741928415288) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958111) (lf 107763145932836) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 79172890886160) (lf 10537361547) (lf 10537361547)) (node (lf 516143) (lf 9298086856935755857978) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 1044912086343319560) (lf 7047274567) (lf 7047274567)) (node (lf 3457325) (lf 7231952432688632627242) (lf 3457325) (lf 3457325))) (node (node (lf 12953329817) (lf 7822284261949826400280) (lf 12953329817) (lf 12953329817)) (node (lf 1053955576127045770) (lf 105015708942344) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104396091621) (lf 111058459639816) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375457) (lf 129757942218856) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 8707809056576439468082) (lf 1597573)) (node (lf 1026913085091496068) (lf 9298113859841822457880) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 51132458639373) (lf 1004403881369075724) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911023) (lf 90169349013516) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017446539126980612) (lf 89620667629596) (lf 120954064437328) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 92364077367336) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 909832139498405930) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980598971) (lf 7748398204264028389396) (lf 16980598971) (lf 16980598971))) (node (node (lf 14295408787) (lf 7084234350616960499728) (lf 14295408787) (lf 14295408787)) (node (lf 66524816023593) (lf 113257751363628) (lf 66524816023593) (lf 66524816023593)) (node (lf 761937) (lf 122608700784708) (lf 761937) (lf 761937)) (node (lf 3285391) (lf 909817290051633188) (lf 3285391) (lf 3285391))) (node (node (lf 121506572230805) (lf 7822122132363240767512) (lf 121506572230805) (lf 121506572230805)) (node (lf 1614019) (lf 1135012667536113728) (lf 1614019) (lf 1614019)) (node (lf 13282160193960349040680) (lf 990883183660941320) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3350935) (lf 127555295051826) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 909828285167910968) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 864776894657429532) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436465229) (lf 860288693830090772) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011731837160) (lf 120955675049996) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956871) (lf 10939367468) (lf 9731956871) (lf 9731956871)) (node (lf 11289920815357025861650) (lf 837761897721184296) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 991319) (lf 655423) (lf 991319) (lf 991319)) (node (lf 114852675792889672121417788) (lf 7453286327881157722132) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10268893319) (lf 756683907336044560) (lf 10268893319) (lf 10268893319)) (node (lf 33539064487979) (lf 864786794020339758) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 122609103437898) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 101166210285606) (lf 3178773) (lf 3178773))) (node (node (lf 1319067) (lf 83567984345112) (lf 1319067) (lf 1319067)) (node (lf 12027664488512300269574) (lf 1135039055815114828) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742763) (lf 14764703752) (lf 7315742763) (lf 7315742763)) (node (lf 3227975) (lf 14764703804) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355835527) (lf 89619861700624) (lf 108859436351548) (lf 13355835527)) (node (lf 128105521160359) (lf 837755297698627612) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410953392339) (lf 14966620196) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 76971183144972) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 87970662170764) (lf 981880387217866798) (lf 87970662170764) (lf 87970662170764)) (node (lf 12349489300) (lf 954855488033030184) (lf 12349489300) (lf 12349489300)) (node (lf 121510733439131) (lf 1004411580500721714) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105595) (lf 6272640672762163413028) (lf 2105595) (lf 2105595))) (node (node (lf 101715631349909) (lf 819734305072136208) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723839311931) (lf 954863184614424630) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564517) (lf 129757338304620) (lf 7852564517) (lf 7852564517)) (node (lf 3227941) (lf 8560280133385698639910) (lf 3227941) (lf 3227941))) (node (node (lf 2214830097) (lf 819738700165857304) (lf 2214830097) (lf 2214830097)) (node (lf 1900740) (lf 1135039055815180400) (lf 1900740) (lf 1900740)) (node (lf 68727060930637) (lf 107756703416328) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342673) (lf 129755928952906) (lf 3342673) (lf 3342673)))) (node (node (node (lf 5033517067) (lf 89620398833688) (lf 8707773037675025088580) (lf 5033517067)) (node (lf 1053944579064422562) (lf 1080949679992700956) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327135158341) (lf 14966636582) (lf 64327135158341) (lf 64327135158341)) (node (lf 1112522164304265398) (lf 76973599227916) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14161207443) (lf 105564055633984) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 1135009369000722476) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369933) (lf 945860937456959544) (lf 8389369933) (lf 8389369933)) (node (lf 8658067569) (lf 120957285662756) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111123) (lf 8855364976076177129488) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 1135009369001230394) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 9932275720) (lf 16577798375) (lf 16577798375)) (node (lf 3522863) (lf 891806189405831210) (lf 3522863) (lf 3522863))) (node (node (lf 303139) (lf 9298023787849274884120) (lf 303139) (lf 303139)) (node (lf 51132727140427) (lf 122608834625544) (lf 51132727140427) (lf 51132727140427)) (node (lf 138554573168874) (lf 1062964968028782600) (lf 138554573168874) (lf 138554573168874)) (node (lf 3490145) (lf 8707691962986127622194) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3260771) (lf 1044932977064640562) (lf 286725)) (node (lf 1368227) (lf 1080947480969445400) (lf 1368227) (lf 1368227)) (node (lf 42336231399437) (lf 129755190755336) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211047) (lf 127551134302216) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476787339) (lf 107212585238552) (lf 945863681672626244) (lf 11476787339)) (node (lf 24741897609229) (lf 7896161312436369653788) (lf 24741897609229) (lf 24741897609229)) (node (lf 6241820693) (lf 1004413778718703654) (lf 6241820693) (lf 6241820693)) (node (lf 66528306077753) (lf 1044912087149379596) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1220629) (lf 1135012670153392192) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 105561169854508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733455517) (lf 122608834625596) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658034753) (lf 801730898994544676) (lf 8658034753) (lf 8658034753))) (node (node (lf 1286173) (lf 954842293893496848) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601568) (lf 1135012667535753280) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781959) (lf 990873288056143880) (lf 16577781959) (lf 16577781959)) (node (lf 3309875) (lf 990885382684540970) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1335435) (lf 3482023) (lf 882806686598266936) (lf 1335435)) (node (lf 56628540203047) (lf 9298140881439586730008) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 945860934504169484) (lf 1695823) (lf 1695823)) (node (lf 62129722695761) (lf 91268860657676) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 702640716170477700) (lf 837761900606865448) (lf 1044956067614490716) (lf 702640716170477700)) (node (lf 11142328850567594852366) (lf 92367030157352) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120960574849172) (lf 12819251250) (lf 120960574849172) (lf 120960574849172)) (node (lf 16846119099) (lf 9932603412) (lf 16846119099) (lf 16846119099))) (node (node (lf 14295441557) (lf 684626316250775568) (lf 14295441557) (lf 14295441557)) (node (lf 12953526455) (lf 1080981565829988396) (lf 12953526455) (lf 12953526455)) (node (lf 942181) (lf 990900782491205702) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 990882084149657636) (lf 3211529) (lf 3211529))) (node (node (lf 121506572181645) (lf 7084306412609045069848) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953940565911115702338) (lf 963886874261880908) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 132506789404841) (lf 93463857414152) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506497) (lf 108863999754296) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 1062950674377605176) (lf 11074117765)) (node (lf 57727112241189) (lf 981870486713892892) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583965261) (lf 909832138022010900) (lf 7583965261) (lf 7583965261)) (node (lf 140753663525096) (lf 7305712370893166362636) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11745222791) (lf 131952334995500) (lf 11745222791) (lf 11745222791)) (node (lf 16308986035) (lf 9298023796645367906344) (lf 16308986035) (lf 16308986035)) (node (lf 991257) (lf 14765514844) (lf 991257) (lf 991257)) (node (lf 1153060609606910172) (lf 882786895388966932) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12282159239) (lf 837748699420786704) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 963865985822670894) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990819) (lf 1004423677276291154) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 11140726822) (lf 3326229) (lf 3326229))) (node (node (lf 1269911) (lf 1080947480969183256) (lf 1269911) (lf 1269911)) (node (lf 13893165191) (lf 963883578008715342) (lf 13893165191) (lf 13893165191)) (node (lf 15906726059) (lf 882803388063301640) (lf 15906726059) (lf 15906726059)) (node (lf 3195211) (lf 13153992772) (lf 3195211) (lf 3195211)))) (node (node (node (lf 22541666230281) (lf 927831143100301328) (lf 7785283644) (lf 22541666230281)) (node (lf 127555698237606) (lf 9297996768450533867548) (lf 127555698237606) (lf 127555698237606)) (node (lf 133605361377491) (lf 1004410480049553444) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936101522781798484) (lf 882782498147827724) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1204243) (lf 864791194952532022) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 1080956277599633448) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 1044940128856637490) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 8117315080136474017828) (lf 2056439) (lf 2056439))) (node (node (lf 101165808427158) (lf 8855301925681393827856) (lf 101165808427158) (lf 101165808427158)) (node (lf 68723839311917) (lf 8043645209526441345082) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906676933) (lf 801717702841434120) (lf 15906676933) (lf 15906676933)) (node (lf 3424553) (lf 108863060230186) (lf 3424553) (lf 3424553))) (node (node (lf 4362346513) (lf 9297978751853001097240) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233316286277107722) (lf 122606552645640) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016824881924623630630988) (lf 945863679390810120) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3342675) (lf 15838576720) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 155659) (lf 3211625) (lf 891810588123512882) (lf 155659)) (node (lf 10773096719422698307588) (lf 7896134288639582126104) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 51132727140421) (lf 860277698176778252) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175194347) (lf 6567707499954620760076) (lf 16175194347) (lf 16175194347))) (node (node (lf 7453250302387237781643) (lf 783715955829489692) (lf 1044942873474957380) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 981870488727535644) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672045637) (lf 1062972118746890278) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056315) (lf 738671708118220820) (lf 2056315) (lf 2056315))) (node (node (lf 10182981044251920580612) (lf 1135020366734786638) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737953558569) (lf 117653516156972) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510666338460) (lf 129757338239036) (lf 121510666338460) (lf 121510666338460)) (node (lf 17249050865) (lf 90165322678308) (lf 17249050865) (lf 17249050865))) (node (node (lf 51131384569877) (lf 1080943083460100112) (lf 51131384569877) (lf 51131384569877)) (node (lf 1153027620231119008) (lf 8855392024062220468288) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1908841) (lf 11006148616) (lf 1908841) (lf 1908841)) (node (lf 3522871) (lf 11945869362) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3195253) (lf 1062950674377441336) (lf 1089541)) (node (lf 127005338443943) (lf 756690502258327580) (lf 127005338443943) (lf 127005338443943)) (node (lf 12322920481182758518798) (lf 1004392886789505044) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 13577380161132323242088) (lf 101164465455116) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 85771370446980) (lf 92369916461096) (lf 85771370446980) (lf 85771370446980)) (node (lf 855780147877691534) (lf 7084369471799921393704) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 118211661586583) (lf 1564732) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366109) (lf 9932767252) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14295408773) (lf 6862891436130552741904) (lf 14295408773) (lf 14295408773)) (node (lf 106115288719513) (lf 1135026961187029036) (lf 106115288719513) (lf 106115288719513)) (node (lf 942115) (lf 108864469893190) (lf 942115) (lf 942115)) (node (lf 3195149) (lf 8560280132286187012132) (lf 3195149) (lf 3195149))) (node (node (lf 990879889489084556) (lf 8855193843688383250456) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97926681115943859833552900) (lf 1135023662652096588) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241449) (lf 11945787400) (lf 15638241449) (lf 15638241449)) (node (lf 3195205) (lf 129754720993336) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 1062950674914705464) (lf 13221798021)) (node (lf 31338833158153) (lf 783712102170083356) (lf 31338833158153) (lf 31338833158153)) (node (lf 12396716465226540220432) (lf 1004423673115541524) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7718199347) (lf 7453313345080875483148) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 138546787147820) (lf 1187857) (lf 1187857)) (node (lf 8929061901273685835922) (lf 1080956277062467624) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626206978123) (lf 15839256684) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105000063196) (lf 7748515297854340235284) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1253401) (lf 954842291477250064) (lf 1253401) (lf 1253401)) (node (lf 855786745484361882) (lf 864791189114060854) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852597349) (lf 122609640308818) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 828753596270444582) (lf 3490077) (lf 3490077))) (node (node (lf 1237135) (lf 7084333434206809341976) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 981901275053113428) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 990889780730806280) (lf 16846250155) (lf 16846250155)) (node (lf 3359055) (lf 13154287684) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9740061028098951421958) (lf 756694357796782104) (lf 1044956066809086012) (lf 9740061028098951421958)) (node (lf 25841543503883) (lf 8855301932278463594524) (lf 25841543503883) (lf 25841543503883)) (node (lf 8929206034056095482002) (lf 1004418176631062564) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 882782500563746828) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 100066497855542) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730989123407855638) (lf 100060658843692) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369947) (lf 105015708975160) (lf 8389369947) (lf 8389369947)) (node (lf 2023663) (lf 8560054952304818077732) (lf 2023663) (lf 2023663))) (node (node (lf 6107144219) (lf 954842291477512208) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 954865381221695546) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 909804095508938760) (lf 1892455) (lf 1892455)) (node (lf 3326251) (lf 129753781469226) (lf 3326251) (lf 3326251))) (node (node (lf 10805813393) (lf 837753101628162072) (lf 10805813393) (lf 10805813393)) (node (lf 129207314768011) (lf 1826824) (lf 129207314768011) (lf 129207314768011)) (node (lf 110016824868412175078228012) (lf 1062958370958917640) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3391835) (lf 127558113624156) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 990889780731052082) (lf 1138821)) (node (lf 10773348923200854310916) (lf 8043735262827291246616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51132727140365) (lf 14966423564) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040943823) (lf 8559955859918876213260) (lf 16040943823) (lf 16040943823))) (node (node (lf 42333143965709) (lf 89620667269148) (lf 8707854105766852788298) (lf 42333143965709)) (node (lf 59927477723149) (lf 819747494782402600) (lf 59927477723149) (lf 59927477723149)) (node (lf 121510330785989) (lf 860285396771553322) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980599027) (lf 7231889370199221420052) (lf 16980599027) (lf 16980599027))) (node (node (lf 117108257235091) (lf 1135026963804553306) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524279136297) (lf 138546787221548) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827035) (lf 1004423676336767044) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 882795694703280164) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280084) (lf 6862891440528599253016) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 981890279936835648) (lf 581699) (lf 581699)) (node (lf 66528037642281) (lf 11140382728) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 11946033202) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3342709) (lf 7748515317645549535288) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 756690507358601244) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1071978770998050958) (lf 12819005460) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132188991568) (lf 111060070252556) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5301739535) (lf 100066497314860) (lf 5301739535) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 7084387486198430908456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553853078) (lf 14966898758) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672658419804) (lf 129752305074196) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838675991) (lf 702640714760290320) (lf 5838675991) (lf 5838675991)) (node (lf 12416524441) (lf 7084369475098456277038) (lf 12416524441) (lf 12416524441)) (node (lf 1990885) (lf 990902981514461258) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 93469628776486) (lf 3457297) (lf 3457297))) (node (node (lf 270351) (lf 819738698689380376) (lf 270351) (lf 270351)) (node (lf 1026937276495052932) (lf 119854821228620) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449976939) (lf 13288128520) (lf 7449976939) (lf 7449976939)) (node (lf 3342661) (lf 13556596796) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764803079) (lf 10939293740) (lf 108857020432444) (lf 4764803079)) (node (lf 10920940896786378440740) (lf 7822239228152575868956) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 102158438020456222141603906) (lf 860280998322323492) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 828739305035202572) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389081661512728584) (lf 95668450983982) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12416491669) (lf 8855364989270316662824) (lf 12416491669) (lf 12416491669)) (node (lf 12765696388745191309338) (lf 1004403883919212594) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1007727) (lf 8560199058696801173524) (lf 1007727) (lf 1007727))) (node (node (lf 2214797321) (lf 783705505100316688) (lf 2214797321) (lf 2214797321)) (node (lf 9224227823600260169882) (lf 9298023804341949300790) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 122610311397468) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 1044926379994873894) (lf 3490079) (lf 3490079))) (node (node (lf 1826959) (lf 783709906099617816) (lf 1826959) (lf 1826959)) (node (lf 15570878660) (lf 981902374564741206) (lf 15570878660) (lf 15570878660)) (node (lf 68727060930667) (lf 101159096745992) (lf 68727060930667) (lf 68727060930667)) (node (lf 3539279) (lf 13556645962) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1812045835) (lf 819744752580083736) (lf 127551134302268) (lf 1812045835)) (node (lf 129204361715851) (lf 954848888547278876) (lf 129204361715851) (lf 129204361715851)) (node (lf 7852433491) (lf 105014367256612) (lf 7852433491) (lf 7852433491)) (node (lf 16577781975) (lf 990868890010124300) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 927843788759089210) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 927843783054671916) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241820749) (lf 1004411580903374904) (lf 6241820749) (lf 6241820749)) (node (lf 1958079) (lf 108862657576996) (lf 1958079) (lf 1958079))) (node (node (lf 12550643867) (lf 1134986279256686608) (lf 12550643867) (lf 12550643867)) (node (lf 1581247) (lf 954865383637680186) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 1062926485121237000) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 8560118005998136262698) (lf 3359023) (lf 3359023))) (node (node (lf 12953329809) (lf 7896071238244798824472) (lf 12953329809) (lf 12953329809)) (node (lf 1053962173196812426) (lf 122607894986760) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135039063399416036) (lf 120952453726216) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3408225) (lf 15570206824) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138823) (lf 3342701) (lf 8560280139982768406578) (lf 1138823)) (node (lf 1368103) (lf 8043744270026546003992) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 891817738975625228) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040714415) (lf 7231862344203410636812) (lf 16040714415) (lf 16040714415))) (node (node (lf 81000834017453136196747268) (lf 1134996726765027356) (lf 127551134302288) (lf 81000834017453136196747268)) (node (lf 25841409253391) (lf 927833887449907240) (lf 25841409253391) (lf 25841409253391)) (node (lf 120960574963908) (lf 105014769614890) (lf 120960574963908) (lf 120960574963908)) (node (lf 16846315739) (lf 8117333085738890510356) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537345173) (lf 684626313297985552) (lf 10537345173) (lf 10537345173)) (node (lf 66524816023577) (lf 963886874261880876) (lf 66524816023577) (lf 66524816023577)) (node (lf 1056861) (lf 909835989198389318) (lf 1056861) (lf 1056861)) (node (lf 3293443) (lf 7748542328248197529636) (lf 3293443) (lf 3293443))) (node (node (lf 121506572230797) (lf 702645112806801432) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630403) (lf 954876376337989708) (lf 1630403) (lf 1630403)) (node (lf 13282196222757368004648) (lf 91267250044936) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375425) (lf 129754318340146) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 8707773031077955321912) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 85767007600668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843434573) (lf 1004403881905946644) (lf 62127843434573) (lf 62127843434573)) (node (lf 1153054011731837160) (lf 127552744914956) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745239183) (lf 113260637044780) (lf 11745239183) (lf 11745239183)) (node (lf 12550856883) (lf 9297996775047603634216) (lf 12550856883) (lf 12550856883)) (node (lf 712729) (lf 1564752) (lf 712729) (lf 712729)) (node (lf 114852565098911132447113276) (lf 801722102901522452) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12282175639) (lf 7600815242275805528080) (lf 12282175639) (lf 12282175639)) (node (lf 67624059232307) (lf 927837185985052718) (lf 67624059232307) (lf 67624059232307)) (node (lf 1892515) (lf 122610311200848) (lf 1892515) (lf 1892515)) (node (lf 3195157) (lf 11140562982) (lf 3195157) (lf 3195157))) (node (node (lf 1319063) (lf 927825091356885016) (lf 1319063) (lf 1319063)) (node (lf 12027736546106338197510) (lf 138546787582028) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181262891) (lf 15570108424) (lf 7181262891) (lf 7181262891)) (node (lf 3260743) (lf 15570108476) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208417415) (lf 783715955024183312) (lf 115454224498748) (lf 11208417415)) (node (lf 128105521160357) (lf 7600896313666168111132) (lf 128105521160357) (lf 128105521160357)) (node (lf 133605092925651) (lf 860285396368900132) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434676557187077582389332) (lf 945832893065166860) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731948684) (lf 1080959579020197934) (lf 9731948684) (lf 9731948684)) (node (lf 101167016476820) (lf 9298113868637915480104) (lf 101167016476820) (lf 101167016476820)) (node (lf 9224371956933029675210) (lf 909832140035276850) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 91270471270436) (lf 2105591) (lf 2105591))) (node (node (lf 828750302635278484) (lf 7084387473004291375120) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33539064438813) (lf 1080963974181027894) (lf 33539064438813) (lf 33539064438813)) (node (lf 6778560549) (lf 666609712007053320) (lf 6778560549) (lf 6778560549)) (node (lf 3260709) (lf 97867943788586) (lf 3260709) (lf 3260709))) (node (node (lf 4362346525) (lf 7600878297068635340824) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 122606552866852) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 115454224334856) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162451) (lf 13556940874) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9597722763) (lf 963859940656201752) (lf 990899676335702084) (lf 9597722763)) (node (lf 1053937981793255562) (lf 85769960652828) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 46734814781461) (lf 1004400584578973734) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147449) (lf 8560235083095773691916) (lf 8121147449) (lf 8121147449))) (node (node (lf 12013756563) (lf 927847087293972544) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 105558217064492) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241755165) (lf 1004418177973239864) (lf 6241755165) (lf 6241755165)) (node (lf 1056893) (lf 127554355527716) (lf 1056893) (lf 1056893))) (node (node (lf 12550627467) (lf 927820696129224720) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 927847081589702720) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 801722100888010760) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 945849385739583530) (lf 3162419) (lf 3162419))) (node (node (lf 319523) (lf 927825091357147160) (lf 319523) (lf 319523)) (node (lf 59928820162635) (lf 111063492804616) (lf 59928820162635) (lf 59928820162635)) (node (lf 138554371817700) (lf 115456506216456) (lf 138554371817700) (lf 138554371817700)) (node (lf 3514795) (lf 882803388063383602) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p29793 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x479e36f86e70d8d475e1ca8041021e46441d6446b8cb211aa5aacb5523ad479657d8a7114ca0d6452551e38a3219dc1e484b6a3c33f3c75c847f1fd911ae081846aa3bf27ec4f78359139147361d085d10a912bee8e68b0706b62bea1a9c37906a547760de91db838e057a3b7c79d0edd2d565aa831b06222aca5aacac5062a2d528ecc04f076d475e4f289b1061e27ea8eac0f908d9474e638847318dd4746167802d04e605fc1aa51cf8b12161437c42bb84060aea8e6c35f06ca2daa8e5ca8b16ee0d6c5c851c9852e38728e3c3a301f211aa8e2c69d06a544c63879130871f1c441c751c3874611aa8e0c569016146fe2ba80570b3e01b48dec8130e571fcc39551bb9faa3f7c2148fe8a373081c2c082388f8b02d41b9860b0e1211348a386350eef1f143bb51b7816a0aa21aac37906a946d61bc869d06a946ce0bb81aea36317440468280856b0df415a51af86ee07c41c551ad9c5238c41468e40a35715442cf51a785623a0e30e86190a91132625584c887530e541d44e73840201e41384e699ce6469c73484051d05469e73991a7080639b28d4c20504b20c1c11f51a7881239ce73a8e73083639928d2cdb101a638ba8d1cea502a636c28d0c1410969422620584072111467e01e9198a33b06f40e38160a337080403e8270a333155c1d747b58fe61ed28cbc1bd038e059a8cac0eb007e120487d9193a1ea043a3a2c7f30e8946463db87478f3a1d1a8c7c04f016141e62c59078a31b182c1ba80b5054d462e3888390870f1bfc1b781eb06ce0e1a8c4c60b0bbe18ca8c3c70107094616384844d0a41460e0fb8390a3030e542088557075544862aa8035224145fe2aa86b10bdd45f68738758a2f7193424680e9021e0aec8bcc0e50e793d061cf851b0a320f3a78bc153091a043a3bfc64d091a03a433390eb0579039641f877e81bf03940e080de9e2b3c542ae855921213c5678a85551e2d05a677a82451e8105960b281bf02d145de09384a6a2eb040c23742ef86e60bba8b9c037075601a48b8c7270f5d45be2b280b0a26f0dbc89b516d806e0eaa8b5c39f00ba032c1e7516985e641e28b3c56522cb011c0585163810a0fca8b0c17902ea0fca8afc5190c0200b40b981d8a2bb1134220896ca2770dbc384913b228e456e3cf9159909e1dda8abc1c303aa03728aac1531d16091474841958a4206548a9c7f70e97211c3a5515183ea453e0a08166a29b1f143e751498d321a5c2a450cb83ee425605f80e2843b3bec7a382451b7502c6102821c815b02b400b80b08477081c11d5081810a0fd283cc207219539ee7f384051fad39c67389081229241e2738ce71080e101473d4e71a12a107c738514b8b9a0fd41f880270d3e1522794c2451e510e4e1bb8392a29310342028e66a28f182c11082a8886f146c0658436a28b02141fb51438d3e118c27151418ac217142fd513f83d644dc89ec5210f4e1ff63ff87fca2770dcc1879136a27307dc071513783d60e2289ac04501e600b2899c13f03ea0cbc0b351318c1e1be20d9c0bf03ee036a0d8c1b1037a06ca887c531221e17ba897c49501d2044210ac553042944b62bc8059078144ae0f98166a253084c893c06b224b1d6c393c8410e4d448e30a8642a24307f488fc293042d4476228849ea2371c3c363511983fa085288bc8190eb944561298212a2271abc21085eea22300c420c80d30139443e40b883f1005440e0fe803b22051d0e0fe8285042d1c763d9871d0e860442886c0a7033606840ec510b875617bc884c7b1103320e440c51078d62199a882c71d1066199a881c295042d440633d814b060d43fe2ad8041092a0eba2a2c5450a6e0eda87ec48101d6044287dc55d042d43e633d814b096943de08890f58ebe43ce4108742a1e3184c32150ef8b8e15240148280a1db185415a47218d36138a323c083014d17c61d087208bdb160412e82f900be08f2292c5f10a4a17b2320c6410dc2191a390c5d1011a0fd238dc54f0e4e1cac38d8721105e204c332852b0b3d43a60ac8689124d03d63528350800f001c00290e881e703d407981d8a1d71dfc41f882c886f187c21b42b386fa0aca776c51b0c3e10ea368c28d1dd91b3e36786dd0da1435e030802c8013002400190d6a1d3193415d4e6b8a3610da3b2c7650f831fcc3e047699cd61da23e2c84f10451ee641f87c48e331c643dc50db800e001486d50e7907e1da2872c7bb0f8d3e162de85bb1f09438e406882d21b91f8e38e87e2a1c315d41df50df8b3e203e38d880ea1bb167c295865ea1b70cf432682bc8f0b1c743c247bb8e361eea86cc6851c85435e2dd83e49cd720fc40b42af86fa0aba70fce6b1c3e158c711476b8f0620e43b54e6b8aca15ac73540d981b243563fd8737904e1cda300c145029200b22fec6010a6a17f2869c147028600b2868c517018202f4016846509c613842e683f4827704f409d802c87230ddc1c850cf8d3605e427150cd8c86158432250cb80c608f2864c36f070d431e71482951edd431670e8f01051e3ba2861c2951c85430626284c30972288a85fc987097a260285eca09097e2eca85dc1ed027e059a85cc1c1039206ba109c1fd042542de3458159141142d637286dd02ee0d4a859cfc10c4e3efa817d02d0c4e40ba858c05b00be0762857c049076d42b614b828d1c5142ae14682931dd1) (ReplayFast.packedGroup 6 0x1134924526d827e0c1a935c0450151212e864925301a90b36350817b059a0d5a3a8c6bd0ea2212a8cac5b1232949a60cc874d01a9499e0e081cf02c1499606080e2a4c7485429052618b0208ea92fc17909c949760e480dca49b078492652338d2643bc305826d104645643ca9233054d496e1e184348c6f0f0c21c86ef096d18c631b86d50c6149660f08520a4af077c92ac70b2191494e39c87a6a19f146422e90cea4a302fc159429ba1920a6c3ba87a4a49f1c34864524da30a454c0cc524b817e48b2924c70d227a4322923c13f02c549164128634a48705b40cc52419f92104c71e523f810a02ba91ec4111c6548ee0cc91530a4148e634d84e4a46f1ea4415523589123e92919c1b9068d48c6290922f8ffa20a2916c615056548ae30f82b2a3c3183415447cf8f9e10ba767cecf23c11d3639b874ca4531a4426a5227839e059a90ac6bd10661fda3b7c24d1dfd1d5e3b78756a3ff1c8c3fa51d183e20e4a8e4c71f0ea946de2b085b281b3113406c9184901306ec404473b81aa18cc39d882aa353184c21c51a78ab648328cfc56123d118f6309863ca3330f0c25b51958c2619128c4cef50ab63c0a8c3c041241945ee4128632a2e71854158516d84164742868c0bb21a14436022910ca29746a411d510b872a442a86ec54f21b944fe1039214a2630df48d3477f84061dfa897c20322f506560f08194a2270e548b950e38a9e438a87dc20723fd3c5e0198f16a1df1bf48c450e1841243ba844c55d220d2d562aa9112955f0dbc89f49a586fa2aba42ac40d2111214e20f919e90a31a64898484f85264722426c375236d211e4d28b54908b0dbc8c3484183fa465241fc395233120e61ca916c904f1c4c32147ff872e43823f9c03f21f51d0e2ae8742842b07f410a47d58742452a3d5c041225d083e0fe820e87130dbc1c442a786ea0a9a138c20104e10f061cb83c085e30dcc178422983fe08a2154c37505510a8e1ba82a287cb0e641f242ed86e60bb2152c375054908460fe8210842f07f410b42bd84060af21c2c36f07090e0e1b7838287030dbc1c043ab872a0eaa1d3c395074d0ebe1ca83ae88b30e6c22c43bd872e0ef21dfc397077d115e1cd84568f531eac3d4478f8f561e3a3bec7ab0ef91cee3d5873a83771ffc0dd474f8ffe1d3a3e6c7ff0f991e763ff87d48e731ffc39c40138f3a004a3b1c79d0ec51cd63ce87348e5b1e74396471f8fe61c7a399c7f30e651f963f987e4904b209c41247d3904e1f4a3bdc8270ef51dd641387749067211c42247ef908e1fba3e5c8470f951e5e42387968ee7211c3b94807909e201a391c84f0e451fb642787ec8f9f213c3e74795909e1e523c4c84f0f11208641088328f3720843cd47db90721f6a3e4c8390f911fae42087ea8fb321043ec4803907e200a38bc83f0e2d1f7e41f87de8db7215436d480b90a21b6a404c8530db5201e42686da8a63201c2984805900a14c2401c8030a611d5e40585308eab202429841bb8eae06ea3a9c75503751c8e3a981ba80271c8c009471f8e3e004a38bc7170025447e0fe8555223d4896026849d076d0d161b88344868f0dc41a343e787320f9a22dc39b08b547f61ce91fc9b0f0de46c347218a2e1c821c7c377071d42be1ce90aea3b30e748ec51a18a3246828e6c209239947161bc91c4a3ab0e8c8ea51698b1645a28c2c1e92309488e3869136a33716fc8cd5161874245828b1c3a122c545d632c9174a28b0e848a250ff872a43fa881c559220542061d09080a25b0e5c8964545809215128a1c517228543b61be90ec81eb0de407a50cf8a12433a158c37d05610ade1be82b68877146c21d427b841209ea13fc20904fd09f6104827ca4430e8485744df8a2e137a1dbc39d076d0fe61d083f887e70e841f943f187420fc221ac51b086910ce28d84328873146c21c430586f60c12184c37b06110c2e1bd830a86af0de41ab435186f20d421a7c379069d08f6103823c8473081c11c423f840e08fa140c209050111be1d1846e88d30e8c2344237840e08da25bc519096d12d628c84b486070dec181430786f60c1a167c20b059d0a0e1048282879f0e7c1e743f587420fd21fbc3a107ed11b61d1846c8963146425844b38a3212ca1c6c37707190e2e1bb838a89cf145c27344e38a2e138a270c51709c1139628b84e4a3f30e7c8fc521f8ad245928d8c209236148760f8918aa1f3146487c510186f644022f6c2070bd9486e30a8644a2f303a415d917902214866071805b0475485e4168664a42b41e411e858107b1484e02083aca423044441ed19107591d9e41e87668f1720f43c5520f83e6038a906c66524170eb4904c7b51069481e07491d6a40b07c41c8520383ea0e42900c745106947fe02d91f5047547f62b383b6a3f717cc2fa8548a3f3018c2c583cea3ef082c34e8697059d47d606380c300590eb61ca83aca2bb111c8ae51f39d663ef40c58e3c9d9f11dc24684891d9d47c634d85090d9511ae1d1846aa3df0df405f90eca3db05048f151eb8a6602c23a8c7ab0ea137860f9815e9b0f1a741a84aaf84ea0d424edc6110c1e15224d3c37b027e0c0a41dc83d107526964ed8aaf134e0c4c4d24aaf863e0c6455749db86420c5c18e89da9abf37846c3818f0322357a6c3cd87031635ca8f4c5810b6537866c08d6b031a37828c7c56b231d)) (q (ReplayFast.packedGroup 6 0x3c5a1e2c54f078931b622c87e38fc61efa623c55325420852614c4ed1449308e01a8214983f07440e18c19824e0582609c01f0155303e4c584bf124d00be63d802f197d3036892821297ff153c34291be923b246c189891c97c3054c036471f82a6043a1e2c64d166d083e3f28760839712a48e18ce0805f34041bc86f703aa0dec1be8439039647641db8015002e0064017804d009208dc11f82410a7614f42d4828307ea0b3c38f8401188e347c64e8bff18da337c1cb8201050e01e402b80e9078a083a38fcc29181a307c60c8c2317c2303c6098397040603a402b807d042a0f1638f8760839734041bc837b06fa0f140e58cb907b646e412d858104ba08fc00f802107ea150416782de997333d466383fd197134061bd837d19f3162c031823e99eb072c1e281d103aa070c1bd86f306fa125c25a91f907b646e412e816101c625fc669868919fa2fd467c8cf5187a12ac0a98429141d072e1e281d10dda072c37992250936138c25a91f9272614746a28d271a6e12ac2148bc71aaa0dec1be86851a02354412e91b89a0335543448d00a7270dec1be83f107e64e4629d801f047d0f1637b81d506f60df421c83c5078e08fa9c7c5c522894e3600f80a8a717056403653898ac648929c3d2bf042d4e1626c9144a70701ec88853818e8a4dfe0aa810e966f1a14246866495e70d8c57949cf966e0c644e7537d898211629bdc37906f64de60818659059d2e662b190ae96a71a24332477d97320c645a946db8efa1b6a9bbc37906fa0ddc4f489cf04da26ea9bac37906fa4d929b9cb0706222bc29b8c37906fa4a329b7c31306224daa9b6d201021d4dae08792010cc94da603c809ea6cf0cf42de8e72a6cb020c13d536380ae0f029b0c03f021e43d488c535f8c9e03c422c535d8cca4d6e410875ea6b319343325357824e058a9aac60b0c650dc61b88693100d1e263c4879e9097079c4255353a4fe084a9a8c209040e0ac2329c6570ca5083e01f820ea69f171c2fb534d828205829a5c1f507154d2601a824f0aba4d1e036912522314d1602a803700da4d0e8b883a8a1af076407e90d6a683060c35384e2a67f02ec05e802ca4a7494c1c4434582da1a4c1a252c183d2110c960533d83ee0e2a99dc24f1dfd1d462808750a673157c1d6475186c61d4299bcdb11f5a094c7785335864e0e2a999d0d3005a0b0418353318c0212da89ac083041244d2997c083015d1a3633783190d194cb618c81350cde0bc2995ce2f052a3bc2826d329209a1a2485453298d0a1a2c8274b2f81363902526d0c3165e13c452650c389de140452350979e06430c7fc507b82e606a2080ce6910aa41ec20f909681fb040407e81d8a64f119428953258bc2177459a4a9189fa13fc2768a90a64711742585321a64213f4280899aa643282c27f89a0a63f13f427f84f715194c7619986e107254c6e00a801f015d25fe224843d12fd4c661bc817703b14b1e0648613258d4c5e0bb8354a62b1b7435086a5219a1522989c12102c14c4638485df0d2213bc35e52c984fe185c9644bc9888e11045d2498fa622263c2218bc8a6231134220897ea61f187c0658438a61b0a1c62d530b9de638c41438f62a6130f44132530787a209a2982c347260a4322927c26d06b21a540b8924f068e4c163cb87a0a607020c3bac5c704fd1dc6305835904da0a643b8877522b21e9415381b724a94c068ad82a6a5ff07ac92752fd8b62190297dcbbb087a2f2295bd2b7131e111c4ba52b7889211345dd517b8a06177437e81e1088e4a448bd9262a1ab201c95b40d5a522435406a473b8e1207a439d4117822e049401647378e6e035297cc45d09694ba630f92e8a5ef0abc0e7830aa5eb1a4435e52f38a0213f453f47d38fa61fea978c14b096d4bbe27c92de8f1f1e3c36d52638dfe498a976d1f505694bae25f8bd6a5d3032c15a52e782ee06b2972c437236248aa971c1390ce220223a6c0d70e9a065a970c6df0dc24b5a3a8c16d0d261d440cc52df8bbe113437f9185242a45ee3fd86d722f54b7602a85772391191e0228646a5b705048cc52d9901e201296bc22b056a073c18452d588ba43e2915c0cb24554b4e39a87b6a5a3203c3d752cf809247f2953c379254d4b360e480e2a5970d9496152c98ba239aa924c1eb249139ee73d8fc6a58f0f1c21c52c58fde1fda961d0c903321d3c3d352c1816e035295fd27f07591cee30480b70e754af67f382931df5460e3899182a2bf02948af52bb82e605d401652b9843e099a8c5c141096d1d4e0fb918a8e6f1cdc3a947d18fde1f4295bc8230c654ad60bb91b4a5671cd440f52b18bfa3f02957ce3d1c66100c71b52ad84da3d8a955c6730df14aa61f0860d08594a9e35083530ca7194c37c52a583e24a8e3898390a36707c48d952a18b3e203c3ad529f8dc20ad294ec03d013d4a6e94d841d08163f1294dcfc9080e3f6294cc6a506a94a5e0f68166a52b117427186e709694a4e1b4870121914a4628086ff0a414a3e3748354a51b171c13e528b8e024a1a944c7130c894a1e86486bd250b20cc3d0528388ba468290ac709242a4612940c2af056a1864140527f8ec61eda93ec1cf02bd49ee34a83e109ad49e68698308a4ef140492652758d4e139a926c1e1089a02548c2924d0ff606e439b80d4a4e7139c272845d0a2949c60f980daa4df) (ReplayFast.packedGroup 6 0x475a9e3c10f21e61ecc1d453c58ace48929e1c407075d4f0624d93a296ab0a3c5aa53bf8a32145c28d83f307e200949dec54108dd4a8695087b6a777127428743f98a2e146c04685d107f14ed63548512a763145c9da83e127614ed628d93b4a773145c28d83f307e2005c29a83b6a76f10f42208a06942327fc2238a108dab10bc36a8520a76b12f450953b38a32145c61053b1897a28929d7c10f275b480433353ab838a073428b8a2509e213ac4cf8a1b275304b40d653a7860e0c2416182330a914c0637586e30d95260628c851b1782110c4c051378e1a44dc05c860d26014a160d380ac92f7146428d928512e210f44bd52858a32146c2218449174149161c492450f491aee94286baa74b30340384811904220429d1c5190a2e11a607c846899fb193407483ad0f5a1edc3d980e50e8e33f2610c3a322e9304661091f918214e8628b851b273f17141f852d18d4e060c1aa52af86d20d8c4f452878ab620b441a80e50f6a001c1d646918e021a4494345eb8b76155c2f5529ba5364aba131c207040a098a2ced2d10b3949760de925c981f131c607539d8a9e2cda5f5c7450fca2faa9cdc58126714e663f28786a72f0a4410b5395831643f29c9c5c70bfd4e462e385faa70f17141fa5381898e28029bfc65f0bba16629bec27f0a7608ea9bbc5d107ed028620c80d301414dbe03d840d0139308e1298c2297f716ec3138bfaa57f01ec2dd92bea6ab2d4c0c588350e8a43f2739c5bd051e39ca99cc2f304794b6634e86c8a58715d42cf52bf881a0f928c9d19322054a863a3810ea3d71b9c36f86c8a22f022c0468354a20f00940574d4d89b2475268dc0432671340e13782e099fb2084678c2bd0f560d8c3334cef83be4b0a64ec0f1193932862af8043042d327e2af8043270d3276327845a993310142dd85ee98e7003c15e4c3d8b8a17fa5bdcb7b09e2299a619c821103530b6072879895fb0da457e4283a416199a137c28304de316a5f5d37d021d09be13782d5185a4dec1688cd317d633c461e8cfd19de010424a920b16a52fae669826f05aa30b49bd8cb3186e330c65780eb092a01045a99381106909be6698cb3199e30b41378c14939b1a1c8f2426fa6e24dec16a82d104de30cc6508c990082125407589cd021e05445f549cd81d6192c24a873d21e61f7c3d9845b21fe132c9c78c9d07f6327a137ccab072a30dc6618041092a192c0758c37005e07fc0e881c306f60df40af8bed00aa054408793770e7a4dbc38b89b704de2732616ccd30ab632ca141c2830abe157468d4c2788f24dfa60dc025003202aa5f8c019004a02a22f5c3af221217aa141ccb3050630dc60a8cd300864dec60d821717e2330a60dd37519260a146574bf18c96120407587590ec21d7c3ef87451042116408784c10cc92d4e240864b220d0a0e65982d3005e010c14188370ec644641218caa85070b4c639864926f60a0c6138c2d183611f45a9428385a631cc2a0937b1a9a445c1418bf11a061a2464c4d039a061a2467751ab86260c7c4e64d0380864afc3a14bf1808600bc5f88d0285070de41be8282a22f4dec6a68043005e445c5f8c24317e1353624484751a99445e1698c730c92340c33282d326f6340c23e8cfca1cb1a1c3324215a57e08526adc29504252d562de8b549ab300941674d55a22e17aa6a8c06b237a167268fc5750b3931ee87283e48f8303ac087420f841e4462017cc7b06f60df40178d1f2372096c3e08cb31aa2010c01b8be49aa30dec1be91b904b6316c2af837b06fa160411f80532372090488c87610e564e2c5f64d4982b2301a69dc0cf015134be8b883ac9a57010c95f82129a4700dc1d6917100d534060218bf08f830dec1be91b904ba32aa3aac7c10ea91d5e2df8757233533b618c831f15d933a61bd837d046e00541bd837d23d608e2673c53b0bfd336e1bc837b06fa09f49c8827a994b14ec2fb4c97901e46aa63bc5330a7617ea639c37906f631a607b82ce98bf4d543bb884c98af17148404c09892a481a603c05700d9301601f8151049e4d1a5f8d2bf2231205602b815100d90a0e04182828fff203c2ce420f8ec21ed41d541cb8ba20234141402f98f634041bc837b06fa00bc299854b0a6a14dc2b585630ace08e411f824100a6007c0108283059e2fc41d881cb1a5e35646768c771ab632941cb8575040600d42de828904261d6438c88030782193c25491c31a99072e1bc837b059e0df4141820f19b6317c6738c9719d20e5c2ba81fd006a16f414482130eb21c6440183c10c96072a107c37906f60b3c0e886f30406193425b91c3041e1ffc63484771a451ffe342837906fa0a0c2ba88150b3e315c3ff880c841f19346958c731a9200d4255847701e2446410784588fff15d41cb87fe97f70ffc2f547ff8e32200c3ff85bf0b7a109c1fa8d3a97e330246038bfb180a2f945f58bf10b7a0e5c2ba868503fa35163268d37a5b2167a40ac5750b3e20543b18c2298d334ac6348cdb1a5e00d432686850cca4d6c10a4a0399ea280a68fcc7b1a020f6a60fc5bf07c900be0178c7b1a3e307a693ca0919c333845ad4d1f838634040e8837b06fa0f6c8dc825d02ce33d625484bd2179338618883191709307e67081d1038605840268c1f076d338601786f318f634040e884b71407280c2638bb299bf03a41e28cb9a402))) (q (q (ReplayFast.packedGroup 6 0x13466288c530dd61b8c28b851b18821b243588bcb17b60f845df445398a630fc343854f188a011c28b921f0482114c16e93b3189a192c22a850d0bfa11c431186651022166a22ac54f188a1aa42858661259e20bc64b8c4288a71bac37181c5039a02bc0418c4107260d548f243f98776011c0688ccd0dc607140e685171a52069c1fc93a1278a0b5416b850f0a2602bc69991c5072611c4354801f010632348f28d111a16326c684864b0cd20e6c10085bf105a200c2b785751e82341a1fcc0d10776069c37586e30a2e1b2428943bb80f2305a1d0c6850cbd03660f480d881a31bac37180d10d9a03441d083bb1aba355c35a8d1087770eec35786b31a1d0eee6a986b11a190e8661c8ccd0a2e0b5c6648cd5195a1a1c5ed84ed177d06be09680ac832f13b45ed40d18dd61b8c36586f50dc619142fe407981a24e8403c81af01a2333437586e318a61a140cb8c4f0d8e10843578bbe832f314c34283f9186a16f41008c450a9a0e840cb84710776125c626839b0c9613421ddc4710a32145c62184a3072a214c8ba87ad190e30ea0cbc3f9186a15349dc8c43007a065c24483ac80f306bc1dd80d107f233342298c5900f231c422a8c67278231bc8e98c790a9a1a143258b551866189222ac45518f101e61fc8c590b7a0a3c03c854d1026319c01e841f09a51d762eb859889a7442c35484d2832f16f41478079083e00f40cb46258d5e197a22ac395091e2d54884885288a7024466684530dc61bd431f81d7038a146c070898f1981114e16b8c8c835f0eec0688091199a314463a84530aa206bc68c4453999a034462883bb18ea4efc6a583f919461d7404885170a360fc42da81af1a3200f422987ad075a11f46ae44538402114a0d7c5170a360fc429a83f9244a354c65186eb0dc607140e685171aba1b1c16a83551a1e06bc675833d0d662dea1ddc0d1199a18941dd875d08aa4efc6a5475d8a32146c2bb8575191d115622a855303fa145c28d84530b6a0fc222ac3f90eba1d649ea44538736200c3258d5c877730e43e785bd00f203441fc86250eba00ec666855303fa145c28d93bf07e60fc4662801f0a7614d47a08cb70aea0eec210841f1992489465a43bb8736146428b851b16222c2c58784550776114c8e44813893a4ee23e7c0d107f232523aec295050e328a312d3a101a3204c61c80d10c4a00ec666855303fa32ec6688295220610342dd807b1a521d74238849d1a71189601d8ccd0aa64f1465a86250f6e1d8c658829127a918966948c911a6a34f423e83ac81a3204c61c80d10c4a00f465a4625893a31742f5c56b23b103464098c391a5233340688cd50bd6352c63a864b009611dc3e78d19093a18923e7c6850a9e48322f5c813187234a42f58c5d0dd60734378804b0ad202c416a83530cb61f3c658828b19291f3e37a81d70b8e09f4870822f05691d3607882bc8e6b10a49e745eb902630e49e28cbb196a101c6668cd50d0a2c52269c5170a1a144c2388187075e4b4c04f40d199aa204c06884d30bd632ea312c56b076d17ae2dd840d0bd61cd440f917f196117ae206807b0a2e027c0c3850e832f145c3db87b10e6a34da068c19701a2134e14b8cb0832f16ec65d40d19976204c61c849d08e233342a68d2909d201ec2068cb5192217ac3a687ad0f6e1ec431386250f721cd440c8cc5257e0f9c9b7809f22fe134c05b80d107b2065c1dc87cf0e911d36206807b0a9a32442f587ad0f6e1ec431387b90e6a206466292bf07ce4dbc04f917f09a602dc0ee874c9a730e643ac87610f6a4f0c68a8d1d1806192c401475d8a2e1d843ae87331a6f206404f85ef030e1aa428845938b26200a696c5532229323e69691f9191d34ce2a8854f1a3934c62e382809a5312649d14d218aee15d468bcc5523f231aa648c4070755321e10188030c9a314a5ebcccd0a32314c34290bc97633114629864b0d0a34da512cccd03a614640e2851718a605843428bd7097e2892409c091038a07344098c4f189206ac5d84c458a32146c2bb8575186247e46224bb18816314c666868519ca3242409c81307ba321c5d8840b2782145c6898d17099a11cc5e74d179a9e12145d64d138a32324485e812119cb13c453f4c918a2e2eda5d8c81307ba321c20593c1199a1a146a784cd0a32145c25e8bb0991b1a143458d04990f14746994c838a32146c2bb8575190e47e46904c038a32146c2bb8575190647e468944d19006485a267c4d1099e20225e3d1f907b1260628c851b192247e46984813999a146428b8d391aae153c4c0847127ae204c68b8bc71a8e0e8c8ba8ce50c9a1a149064bc79a7226049eb911d102733346ab854f2782351c3428bc10a32146c5e384ab1a5247e46468c0300aa09342cf88130e5612fc0364bc78a32145c28d8bd7178e0f845d953d78062300a4c0cd571a7233349d189811a8d34fe02691fc930311dc4c04bc18a32146c2bb8575191a47e469449819a7e01ec1cc85190a3626045e08d28930334fc04881d70a32071428b851b23f2323406e8c0303fe015412689810062034c03589830e4a115438b53d58aa600ec10b471d8e3a0ea29b4d36925a620fa9e9c5170a36458a9e8c4c70a3212fc5e64bc1895610a45e053cf80b215e41df53cd8c964eb487e53cb898e2f1a9dac1872769441688287b299cf14cc67353c98ab6) (ReplayFast.packedGroup 6 0x52c1854c878892321a8a9d15324854f868de9280a7bf12fc5704b5f863e0c445af53dd83de22029edc50b0d954f660a2846ca7af131c4d753d5838e0c2a921c1e106be490a89ec70d227a328a9e9c56127a3159c1ee4d1f8666461a1d7c043075d01ae02b806b1a3d4f36079814ca7872c9427e8b0ca78313142638b22a77f0ec42b653bb8182483a9d2c03527494ee61e18620a7630ca411f483f8912101441f53ab82960c229d1c04322314d4e0219352a72b07b4056538d898e480a9b7c1df06d221129b6c7ef0f414d4e9a98c94a6cf43dc4e3535589862cc29a3c6e90dc21b2299dc09715394c564d184c7154d4c4e8fc916b055d2f6651484bf17b14bc64a18441127d4a469488ad6a5a7017c11e52cb810a02aa92bd25717a14afe2ef8b86a553495c51484c517a12e265c1843d17114a4e4fd84c517214a4621e8acea4f7018c11d478980be1e2293bc049015d49be02a911ca37b030c8de43858e0e078c1c2497d92fa10f44b95257898e130c50c52338aca15ac1ee5217827e44aa906c0152719270e25e89c2a407272425f8b288f130be411e4385a65a1e241c251d9862626da8e9c31906422a5a8dec083055d464e1c981f10159036e0e780da80d746f4035518783ee0e4a8bac22b061145c616981a8a23b00dc88e514788862c6a88ec06b222b45c441c510b82ee0d4a881c0bf055d43de2638b308c5b1fec412862ca1cb02fc870c1ef01c5434604180aaa17b2c5c57a835d15fd3d060f781a89abb19348d34d5b81ca0af26abc64d01d20af22cec59d0755354e563836b1465352e16883529a8f07bc06d4d3d81d20aea69ccaa9145e0da454d4947925a251c1b189549a6f07248684d358076464a3abc3990ead34ce37493149a5b15549aa40a18062028262fc60b18bd1cee222873a9a4b0d849194c358912320a2bdc57b18692d562788b549a4300ec6ad4d19807e446268bc03d2785344e01c93949933155c64c4bfb8a9a2fea687c28d26cd343605c92a89a1705c493d4d0986d649da683c1e924dd33de1ba9146992b157c64a4cf58e260e4a613c147184d33ae1b2925699a300d4696434586c60d12658c1df252526960f0929090a71a944d247f3872a214a0fec1fd0fe5328e3868382993703048d44c978e22480a64ac043075532462a88838991f012491f4b3789022cda643c4431591320e2ad83ac990313641fb4c7fa50209ea63ec67b25e131d62bd857d0df131362838c4c98e319bc1774c5d84c215941334c59810601fc1594c4f8a421f4c2174c4d88ba31160bc84e2988707b49894c418dde1ba432d89da986b17042b08548986701740ec4c2784620c2260bc255267510ae05b8443085530460f780bd03b1300e16981ac97d300bc1228bec9103146c06081d890ff21fc4408548922712fc4894bdb8ba2023428483f697af185c2a44bcb83c21c349654aaf8e1a2aba5e0c0b7088a18242174bb181060a025bdc6e10dd21b1a5aac16f03c2066259bc03f27990aee32682ba899b13342058a7a961f13bc5054adb8fbe1162512c4ab26bd263e25e8ada910f00fc87b9118903f2f0c2218984902b122c2468d1c902700cc40a46eb8a32146c68b46cd996e146c28c91f918f913460758c2687f312043324215a6b6446203cc5750aee163c366898100f2300c40f881301a20fe203cc0790aea15dc4c086850b1e1b3410a84d101a230e41fc86eb066e049c56e82530c491bae50d849d110d134603c85750aee260434286cd020e13443758887092e286a443d3ab17811bae0e981c502c113462ba857713021a1436685230a56199441a87450f9e03ac78b862480f3221c2bb8575131e1f3c2c786e30d9a4f444c086850dd6145c03c80d1187213441fc812d1026300c24e93d317821b2c64184cd1a262a3c2818bda90271a14291852b1025263e2ba857713021a1436685230a56163c44380d118720fe49e088131805221e2ba857702a6189240fc6850a4614ac8c348118f6220642f346cd8aea15dc4c085750aee11dc242848d0f9e2f046948c38842b15d42bb881f0f9e085423b8980842b15dc2ba881f0f9e134c2c7881101a20fe41288c3900f21344291852b0a2e085460193d319062604366882d106e1f7c3b19119000a116c2668bc1034e4eea10ac0430429207e2c7881101a20fe461c85770aea134c34585230a564f049d18981180611c4409c043241920462bb857509a61a2c0e98519038a145c28d810702aa058c443881101d603a43e7917519ba47e463f481183a6071408381630aea15dc26981550d16146451184b90a2e148c295851b19ea4ec4641916309a2260401c936d166d1f3e28c851b191647e469246cd8a4614ac87246258a32146c5fe91f917d1134e28c851b19ee47e464044d18a32146c6084455848e094c5f444538a8214dc2ff43f98a32146c69043e3810609fa1ddc055268d03461fc83bb008e034466686eb039a145c28d8c530a9e114c8b18c4907321344628921f06660b4419b8c4118760d4c5f1820308aa310c8fe84d3144a0f8c5eb44558482314c01b86850c4a153c28b920d23ca11c422a850c89a317541fc851b0776145c62991631892333434284d08c4b146428b864b0c9a166e6268c211875114e66683f9077603446298c3f0d0e145c28d91631892114c26844d3892e463c62682411761)) (q (ReplayFast.packedGroup 6 0x1bdc37a8c112635533619c88471b623cf4a4b8ef0a9970c2c10582c323f55326075847f23ad3286650927f1929531e01b8d5ca98b0b8ca61c2f305c152b637486e1295a1b22a60c55d1ff152fe1248edea97b02fc90c54bb8b0a08eaa5ccff9092a3adaa56d4ad282d52de2ad9112a96b091c62354b3806e469a8c4d1890aba157c7e74d8b8c9619346e64d85a966360c6c2847d1b1552cea59849508fe37faa59cded0902379aa58c72d00d1525e1229496a95f0034034511d88224472a56d3d3268d52ae7e7848d1d5152a6022849917b1528e3b78dbf2946363a3b7d4a90ede3b7aa54c253048a3d22a53cdbf04a2363aa52c1531d65441e00c9106a947094c1238d96a943192c333549f9b82363c1448da0a9270914a49549d9fce0a247b5549ba22605a27a7c253224d3c2e7b68fbf050a3bfa6ecc3fb1df1366e6ec8f0b1b363642785c249049e3b926eccf4f1e1609146ec54998c2e45145af4d9b8486366a7c5c2871f15525e02a9126a9270154a495495855a5142a49c559224f00d48939118a92311d42448dfea91f015c02a8f42a88f1964a23548d8aae3c52a43cefb052a38e27b7cf6f290d522e1ff84111f893d9e77b82891ecd3dbe8558f6f050a3c02a44cf63051e3f02856c28b215a3dbaa43cf631f820a24779401d803a4d1a9f3cced137547661028219005940fe67691d91391296672a8401207d26564ca8a58a5274f9c58a477ba526131c3bd548586b60d9457a4af986be2d82531caf914920d645314995863e2652a40c01b004e02baa3fc6e90dde196aa32c5610bf5513e10d85faa85b1c2c1c453538abe4d4a9edc313063e277200ec01d0b8218549e985fa988315841ee4b4b82de05b45a546218e1618ca00ec6210c720074a1686e90dc24f6a00ec6210bea18e430986110b821ba437086ef28fe509406f82050432007405789db274e007ca27826705a21b2c6209465092e0f72a32c3b70a1e51941eb49cd9f723fa47f289cd1f5548be91786308c431704a4085fb03de49943105483920a131c43d54818b8217ec10d856128ff099413480df06524c6ca27477b898627d2178c2f10ef60a92a3ec31f062621daa3dc8250c5d51e6385862e9d87054c7614bcd979a12fc50d54778e1618bc91b925495f30d941ad8af8942b131c2618a14a8eb208439453a78652506c9d354279b0e509c8e25473873e0e741ea54718206128a52cca590622267a5e4c2cf05c12d3697c851293df27bc1888b4c96fb2f2497d4a9395260d741b48a6495272a4c1ad8b7ca8df118c28a546d880e40f29dcc583277151ae27e8520a47724bc4b54e698a0a1b1a42ac1e924750406734810110aa108420e907ca477025c27f923a84530164114546985e609a2498c12d036124be497893106c6257a3bdc77b0f1924be1ae8369125d519623383cea08b411434290488d6f20cc35b4967a8ca259a3e9c7d30a41519e1e18c7ca88f040c236495d857e511c1a9495b889a11245c1491d92ba247418f831912b525764b4892706222572a32c44712c53036606806ca8c7129c22e8512968f12fc5a34c0f829e303aa30c0f9093d1d36326874c932b2664189899493b327a418989d8a2e305dc8b88352a5e70b0c16d40e1818203825bac35b16e9065e9798bbf25e6065a5ecc0f9026128865ec84c7097a2882a2fc583079d44a62038ed296bf030421a49f9806a44a24f1c9e3062627e23becb5f0ef9517623084b4a8b707ac0f081e513315166613933281b706fc06d46218a661882a2bc329289d51568a58266a6630e8c9985425837e50925c4cb890882111c5bf46218a6a188288ec5572239513e37b86e90dea1b84a2754538b920fd2643c08100fe076249fcc87127e10f449e53fd81024ff2a28c5cb04fd513e8e7823ea86304eca18802ca89b048c08f80aea897066c0574a15897a2852966c1bd2599512615f91c5288f071c1835445a63608faa21d4070945510600b827ea87f0114057943d804a04c2a1dc1c906ad50e6099830aa50302ec05740c7803e031c94054378c2a505aa1ac4ff032950ce163910aa5ef0824103820b25ed4dce0f980df241e073c05d8c4326e60582a18c11502bd50be103820504c14fe619593f8985b30b41b6542d81be50ae96783dc9a1b10f46865429a2ca037aa13c17f04fd50960e780e2a84713fc589540188be12d29e0d40127822722a10c33728111c860e38720a83f17042fc541d82ee0afc1a9541b840e082c18254198b960f8a405c6e90dc250623f7c7ef1015506636494178b8217eaa0ac327230d2f5e30d8bd6a82712f45935411858e0d4a014ca4906d22cca00ec01d005202baa07c1772389503637486ef08be196aa05c045026150260938164a6e7049405743a387460e7c2584ced99da4dcaa03c20b074619642a4540586660e4aa01c3330719500626193c1138121ce43888730a91232e46488cb0a914ffe195926ca7fb067c05753fba1f20ce29fcc2c324d90b2e1658352a7ef117c25a81bf01c5135634a817109a9440e104820722054fd622f91a0a7e7117c25853f18a92117c87c53ef8282310a9f6c4f709f22c5a9ecc4b727b212c2685c08704fd1f4668587d11a194fae00a801f03de02ba9f4c4c715a14f9e26389bca4bf142492f53e5898e247a4acc43d12b12cfe2218449167d4f8e15f9100a487) (ReplayFast.packedGroup 6 0x460c50c922f1356177c37e90cb1436274c2cb82210c160a943bb862e8a07140c500522f83ee0ccc1c5517180aa15446914c038b0a46e432247979436487450e89c1180627b41b081f107164a941998a191356177c7e085970f2e46dc7df4c0383e20e2c9528333135605dc4e0921d143a07c450c85df0b2e481436e90b5262e45c460184e92122248486585fd07c654dc7fa5091889a48bc8c25083863a488a744c243048a36c21cec39d1e7939be8418e891cde104473e5083a106104c20f90a0a107424420c9082a79b17141fb5033a79a0762727c5430a7217fa5b8cb711c9a39441fd8e4e96e32dc481a840120652dc6209946c95eb2dc458b835d15e92dc61b3835916e154e6a2382daa7cf40fc9f343a3874612d40ec80f9267d42a62ab85510ab642a2992c5e10bca2f4a5eed325166217945ee55378a7614d42d955358a7e14e42d9553395fe2c5418f89bca9af0824a6b5531a1f241e2a97cc7d21ae49eaa96c2c1060554ae3748352813f00e40c5809e9aab15646aa8d209ab315046ac503f86fe40faa94c5bd0bdd06360c68e0d031e38c2a93ca770a022eba797c04b22dd07fe0ff8f2e9a2f11f468b9209294108562ae82152941549622394f8aa4703ac240845b8c96116aa90c0b50e6d547e0df83928303276c322417d830205f2a8ec14103da0582a8dd101288e43e21f4c69f0a920fa42725517838233d293ac18324ea11aca8b55198306545e3538352a4a71b8436f9252aa2b01341db417d82fa00b21f7c45d27e64c8c25986e70cee071c300854907de139a218c1c90862139aa89c159071149d60c192748d3f1a7c3518548aa23184c735550f8aba11ec35994a0aa1b030421c402b803600ac098543d802e50f2a85c57d0ce61522a84c5c30b8a137aa83c58f07b51f6e3ed87bcaa0b028c6a347c78fb21f1aa81c021026154061e18c9aa9ff125408654fd80fe021473554fb8e220e32a7cc7090a4153de35885550bd144f60f5913ca6ef02349bb54f58036009c05550b1a16208fa8bed17d042d53c633b84b69db7185487694f105613b4e76d8ed308063b62328c6550ca21be2a79c0c3056553c60618280a9df160411e54ed8fb61ec20ccc1dd06d602540cc54eb8c9a03c415d939908b143261b390c8a9d3046409491f4a3c302e48f054e78c1a088442644458c12111431940d783ce035a929c3c32332073c21c40d7a4a6035aa72c3c307b5538e1e1930e80e307bc932406f80e2000403753698ab61eac32693aca407107c9b442519fe6120c7e74247848e480c128824b1dbd161e2c386f8a9c30a147d154d7840e0ada982c1e721911b6e1ba860d0db60aa2652d4d71f923fcc24a8eb2836b1a4c0da47978a663292123cfad048e3bc23bcc33523a10d1e28586ce854f16942d59148836f1ba436e8642836b0d64136870b0c1606d415381b703724c120dac77922b21e5c3cf8347036a4952089c5a70b5a4522086c113000a0432a6fc5610a7616caa6ec1c7039e023a518c35d146106360c681911d4d39b61cf8e6c971b29ac5b1836317192ade5198ac706c62adaa68c495193d52a671f82871ed92cde2ae8b3696a715545a94d2d807234b2927c1eb249d52360d394a8a8671754a4654018ce650029fcc71128054fce33993f2986b00dc61a4d218ab234829fac67527f14eae3509432a4bf1a6c92f538d8ce64fd293dc67b2755435e2c5927a97d70e7c86b4b8581d62faa558cab129a24e345c254d1861e0c745ad538d862e2d3a901cf4904863bfa123c2471e79431e18d831d143539c620c83ff1c9d270e901938d138539b62c1854899cb33945dd4e659ce239b4208841907fe3992576caed29a2431c5c254d1863a0c844f94e559caa534420884191c995346728841f20693956823903908263952672c4c7140d2ede6728bb6a9571a243458ff6a18f0c6c5044913891a34d243fc87f1226221243fc4c7097a21fa862c40f07fa3f1226ed0c529a2431c1438e40830b13740c25485a95612242458eb8a0fb15244398f8b897e230a799cb0b08822c4a3b3c7670f4517262e483f09d0b2bfca428a3e9ceb3ccc7c58e849cdb39b4200841320f939b673683fb1ce9536e77d8c9f1f8d53668ea850917b13b7637486e10d95083e2af8043041d386e70d828b1db9482e2ad8041092a482c33454cf882e10747e35291a522111ca6754d7a9ae3ae42478ea8a9af124c2488fce9ebb3bec7f282471e8d3b9e168830a9b27364c7738253048a3d722c2c585047148de91b942ca4631c249188632a7bf125c2f549ada7be26c425e89aca7bf131c9ef54d5857e361a316c7090c5a1482a69cdb11f5a093479e4ab195a22b041898ab093472a6c4d1831f154d53468628289218d3d667fa8dc104a63c02794cf591e5237e2a67c4411591533606d8160a46f48dca3c4e259c4a4952a65c6851ab9389691b8620983f01f460f4e0194c62c126cec291050a38926b1c2851ac5364e6ce8d93048e380200ec01d01bd530e0fb838ea393159ca0b4f2f80b24722773cf2f049a3b9aa56cbab08822e7a9b9d4c306712b2e56584bf13512bb64d48ad1063e2b0237ac31d062e2bb21cec24f1b2d00769a394ad0c2a184400e80cf0dde487c31c8753259a509437a94cf29760e7496794cb26e65332a67c63907b95336a668339108e3eb42a98ef08deb)))) (q (q (q (ReplayFast.packedGroup 6 0x236cac2956710e9561626388e09ac7082c104834f037a358c1a85577830655daac1c20b0412361a360c619056d035e38680d68d7f1b0436986bea3a30c9c8e84d6b8dce1b7c6b58352ab0351cc92e80a525754bee5d2844125f525064a284bd128155fe2af9496aafb0d4c1a785cf07c555ee19991aeaaf307ac2208609248947ce2948810931f130c4c750c599de3aca6eac44d088e252a35dc7010d760e0a201c403218a3f641fd8fc888073f5c7f184031f8d362e6c58dd50c9e37fa842c48908ee4212843c485090611cc843418d831a47caabbc20b04121a9c1ab46bd8a021af2abad2530c79491638592449d13047c093850e873b3a241ce41ff8af203ac0ff5115806e445270dc6e70d9536766ce8e1a8c6711343195573803a3532ab8cf611de20a247d7556f9ec23bc41438e2ea9ab02fca6a556d8e264742ab5cadb10591ade35b87f6a0974d4c7d25037a06e122423a904a81e3193c07851db83da476c0d45569818210ea316c4410c1218b2ab3c127066a0b629d1c55f274503c6078876b867a0af43b5919aaacb05dc1a75563803a49424e0c2bf060a0c0c37389c0a22b445403642298af208a2ab0c1e9089a48c2a01c7132805557e17d823caabb061c2894d6b837a0e4a6b1c6dd072135866b58d631ac13e2604a8e309e63071c0df81ac9e23050425946d18da241c47c082891e211b467c486d11e613e2614282931f11556e30984329ddb032c776555983da047c0d64d178ab6345a0b9c173023206b2aabc1f10359555622385dd24610cbe0fa8713065e0e4aaa9c6c50d861be25a6cb4d0a2953b6a76844eaaa31944236554f857e0c2aaa6c70f19cd552e19789a6a6af05049ab52638a02078493155498b82170c37c53d7a7ae2b9a856c4fd15a134ae8568390928f157c69549398c2a404a497c92f128e25ac1b28938aa8f3a0c2a485c7056555162e2946caa87130ca9f55418b82171c928553f9356131c56e553d886e197a8a3d14712a13c4e20883ff1e254156974945320a92b5e2218ad6aa631efc08190f8a0ab17c415843ed818a0fb2765c4c715cd3b1e82a8ec709123b2a82ac48b091a41529f8d2e90be14fa623084a295c3130c25c8ae0a74b4fa44d4503b8e224b6281bd03708ee40ea9c5c27f04f6173c1a9537f8a2a144c993c4d90945490e99385149e13171c7844c098ab630221cfc39f07924fc2856c1c10569408e06080bb07e9256659f8958a037193415e50138e1e1912808cc59015d27d615289f4a01f1b7c3778644970b11e45c24c73867a31cc1384f099a6209f404382b487db0fb47354d018abe3402783c61328bd3c167f484891f8d353605f82b49a6b0304a884d2183c213c429049138bc2111c27f9230909f171c5d846d5888602dc36a4841827e4b4a41ec83d0219201685691ac8fc3213c78082911c811efe33d92428f771364a23475d87865432297c0550a5d197ea9891f88027004c20f8419201514be124938a82174ddc91583f2812708f48dc805b0565004e08580130832103421090171d7e4044912849d2712152c29b901b2032353480a8011895615d41cb868508ee192c0498011001a0f043df87190f76208440688050eba197a085c41908421034009852f0a9a405c75f9011244a127429b856b2036372c78382530d0a34843af875b1042203c2d185dd21ba11dc6a6901480271064009810b0a5f40641e8900e8217153421084191082042c23880392036244c6e5410ba02a125c80b4013908211c420c9543092e004a049c64b0aea1554255868508b21f843ef880f105a4dfa009d0151b96054c075839b0072015c2558d350a5e14ac1e087c30e8e1cb4009810b012601a269ac15301d600e402b84ab08b255043f349138d0a054c9b54841881a10842f5953d108200640738025076e14d469a81531e0a244c8098c8120453c167848c811e0934d642080190bd654f41db856308323c1c80a901902a611e49d24841aa7e54f42f5841910823c1c80a815301d634d2aa0c7470e5a042c04b80689083550c4208419081a5502aa1c4190842405aa9fc8410832103421084792a7e405caa0d53b202154fe20c9014908314dc1db80170a8254f42f58419081a10840a98f07052a405c8088c81202a210480d53a58a9a00e414a8cd104a61d849d287450e56025c036800d021554f620c8dcaaa77136423654d584560ad2092c1cf038204940b04769851a17bc3b4919aa5571464955547b8ca60b3a2fbc5370bed51b62538c8109454dae32580eb26d54e5e2ae9396a8233d847c6833d1f454ede2f08620a5eb07bc0d652c58efa28a268fc5bb07fe17ba677c487090a3ae2508d3b71421285e0e181d102c127060e3835292431c040b784f519dd1e5e27683e10f2d215633a82c306151e5e29092c509ad0e3e8c783d6854b0a943cb80ad071e24844ce89c1012a38e21c7c2a5071e2482424c71307191e3635094108a07112442a438f88922802152c9c12196286c152826b0f2e26744e9826d13da460c9688a19142e1c0c305838f143a140c1b585df245e4bd44d588490b2e51ea1c7d1831432182c50d8703054a09ac0fb871129aa1a746c3838f1a3e278415c830d1356088433786c90b2e0bb42ea947b0f194cd63899186854b0a940fb9334854b0a943a98a1c854b0a944e045038f2e140c4ce42a593c2) (ReplayFast.packedGroup 6 0x361c8c1822711290d5e0b580270036029c1968385112a325c1ab45d78c161c248c687770c650e161af8794865b082c104816b1b0e089e42f8f6282d705ac10282091c9e3dba0fdc311062622120b5c32d041608243a188cd02d619ac1b4834f02ee22320b5c6b9119a1d0c0b585470a72150c29f81fb066e21ca0fdc329116e1e3c33688c9061a1c0442b8241027208140fd820703c621143d187a5107620941c28265044e163c34685b10c9a157446382110c1651e43ac85d710051e3e1028ef28e870cb445d468f866e0b62336c20b1f1d0e0e2d8826482d70cb40b588ba86e3082c10382091e6e0cf479d416b827222840b5832d0a8e082c10285390a86081c29f8209119a22e433587011e7e3bcc7b182210542090c45b83830f7e1e7c46183710cda232a338c1eb03ca21ea335c875117517e6335943889e70c6c187811f10ed05ae196820b041255dc1a8834f10d61a3c0b581770bf2241c45988f1122e227c18786710e86135c27989088e871fc43d492228ce317e4459886b11e20cec09c82210416081410382091e7e3b7c79b8f3b23361db487387850eb219c47a645f9841608241a781770bf22232338d0db0e8517e619685f906d222ea2fcc1390ce217e435dc221114119c643588b68bf3081c1028ee10416082479c834f02ee0d44347957706760cb445d88a1118a223418784f503be248435d8691007615748be8e72865b082c104886710de0cb442d88cd0dfa19c41a8868f0bf119c6437885b119a1bf4196886711721a4c2fcc1391142088430583750ce22324438866f0f1e4cb2196c5390a860cb48c185f910b2082c10387bf1086216c7c5887090b714e42a1832d230617e442d486f8a72150c19691830bf208141048f6f118d21ae105820704120d441a786e727a9219e917832c90b708141048f6e90b308141048f6f116d0cb619686b9840a082c16d432d86661ae2182c20b040e0cb418246b9840a14e42a1820704121ae42fc8f6f114254d4a5146b98d7221fc3bcc4c711911ae63bc86b89087082c103954a8ef31de438981391086216c8e8886710d6088442c88b290d723c41b088e490cf081410382091b1a0a146ca485b840a009c104801b014e219c6b0836110d1210e09c820b040a009c1038209003655941a8834f014e1b9c0e38d9d0616210c459822111e1210e09c885906d608844484779841608243bc885d10d6216c1b583611085216e404885a8ef31de4338886f098e22ba3bcc71300ce21fc40487790ce222223bcc36b06c21de4338886c8ef3082c10495650ef221e243fc5470a72150c29f867110e521a6449809510c5219e466886b040a009c104801b014e227c04a8d6090b3082c10488a106d60d8445395651115210e431956510b1202610282070f2f3bcc79f82451b651ae6013801b254a029c3ca46718416081419a82da86af21b4263889c868b151c10585390a86081c29f87bf068a0cac43f43458416081c3df85470a72150c29f89a710fd0bae4d3888482730d1409c910310ce202422188db10d104e646b83450272082c103820922064d448b982af10b6180c37086e910d207240e08357280a218c102820910ca07ac42e83591ed63bec1448e24827304e446b8345040e08249a882af0dc20704175839111510bae1a2813905d618d6a1784cf866e520a175d3510412081c15781c1263904e646b83450d72081c104870d0f2e04e426792ff0c6a4d4415786ef0c0602cc97b82eb11d5133e3cb842d841608241b7cf97067a3daa09cc33b06fe202446d88ab108602dc0f48205040e08249a882af0dde180c37481c9039e4bdc4768139061a098209cc70d06de328c89e87a709d21e74217842d07720f7c25b84e5122224543388139099d1e5e1a287970416081c104935122e60abc374943b11f5202635c8207041245cc48647978e1a1ae4105879724924bfc31a88f72aee242c27884ef1132503c48746358f4a20943d3879d0c122f0431a83b92a0d1e5e35c879711ee22e4102820910121cec14682931dd52026102820905160a4477542eb86e6082c10382090e16079c7cb8f6b1e8e0d04174c34305d20bac40448db840e08248b948d7868a081c104917311ad2366335830a91af0d1435c910311ae219c43484431219235e1038241040a54d47ae48d590f612fc4804867868a1ae4226886691a7113442e48678882219a468c46f094122d60f584412461223e220924890eb0d7445c485f90be22341ad88b890bf0d641b288929087231c481835911f51e5e1058209069e0d440e486e929ad1ae6065861f29ad188630484410c410d161a288b5040a08243ca86b91edd1e56102820926150d1645a834511aa0d641b388d32b06238a35cc34511aa082c01385430d72223c46b8e4f29ea509c03888d311b20fd438681eb087a497c46e81710d2a1e5a35cc1872901197622384ff24910d161a2958510e90c1618283030dbe547a1a2c20b040e0d14aa588d0868b217c47081f5066a33d446f87030cba358c4698c9711c61a4c45a85df0d72210c3ca85390a8617e446d83451f5d236e10582051147047c16c43459ac6234c103888f068a0b9c7a5465d8cba217e6b188d3116a0d841af88e3243a223a32ec20b040a197447188db05b60ccc3a988a310ea217c0338db291b7197464b88e28cbb082c10288e10cba)) (q (ReplayFast.packedGroup 6 0x4ec0b04861942a43045e6485f80c230ca42ec70924b1060e0c186a7268211ac1a9485b89fa549242cc0951095215e38886ca909b02342e8827e908b0bec33e4843819200b241dc32b248d20261b29248900f07141c847f1814a3d023e2c1ed023e0582390c45d25f21414390479582de48a49b6936e8f1f05e43c746a3a10214d491091630d4602140248c8f015645843c7c50725ea126c6224755810a01240558071191d0006000800d021d0efe3aa83be8ef31a6c36447778102512a3b7c1e11225168e24c91c68b4313f4aaa45238b46148c2d0458780662f822c1c5830b0d1d5ea3995468e8751cc97643e9a8e60fa234fd4730d3d0fbea3983ee8e4751cca85417da8e605f20c0d47303011aeea39915e8d7351cc95d4113a8e6044a347d47329d11a36a399278854f51cc1534673a8e64e9a338d47323b119bea3994588cdb51cca18466ba8e62f5a2bdd4730af51956a39933e8c6b51cc9994117a8e6045a319d47322691806a398e828bf351cc69945c9a8e643ea2a4d47323f514fea3989da89e751cc8b644cfa8e644c2216d47322910fb6a3990d2827751cc09d43e1a8e634da1c2d4730c0100b6a39802c86e351cc2a443578be2042c2e494f2868b195426d846e8687082c103832b134d0d0619c88472add0cb63748644844f14dc1134305890a4212178c69b1cd10bb65f48c5a85d700ec9cb42e98e26448a16cc1e728590aa60a1952c8547185c1f642a1a8e60a7409c91f4853f19cc9fb42278a7a510a100c49929b107eea4c950c83770dfc4ca416b84021d5a09bd22b262504861ce8edf1de209246c740d7a93a3bea013c48b1079006e09c820901ae04dc95694730376035c00d816b0a8e14e42a1853f004e01c445e885d29ea112495288bb249213a427b84ed0362230446290cf024241f2013c16b0036150c01383f524be035c45e88bf118a0f847db41bb83f6231c06b81bb11764bfc3d387fd03d614e42a185fb117a549427688c5003605ac28486ce83770d5c00d816b243a035c33681bb026e04e41ba820b040e082442e88c7117602d430581e70e1649547b18f3f0f3e0d041a1872305d2201c09988d9116d06ee09b80d7027208249564137841608240b58d87026e22e406b94f50f2904de105820902d6361c0dd81370272082c104816b1b0e06ec47d835711e6182c47a80d703d638942f088b88377082c104816b1b0e23d406b801b004e150c038918307ea0a84479925f11f213b492440d78036082c104816b1b0e035c0dd8227053e0d6403882a0853f0a7c06b801b037623f4038843d11fd0a8647b843d11e90a7e1ab80d6844f22f400d81bb01ae10f403888be83f7081429c8543041217ec7b741bb841608240b58d87040a10b47b58efb050a22e20b8c0c11cd504de47d844711e9035e14f82a1054607ec1ac80d702e2079c09c80b506ea082c10388a1044e21c44648707063e0e243d381bb026a04dc45b87bf1185035e14f81fb06b205ac06b870f003647c446241fb854607ec31a88a8854707ec14f813905460b6415488e685b30b6410582070f7e0cac15181fb11a90b660fd82a305b20a7c105820928210b6600d820b040a0c3416c88a310f50b6619089048547082c10382a3061a0c6c18e82eb061a006c105820509e60b62151c29f054204e491187a30f3e1e2c8ac82a305da10b414f42ed854211241a288e8854702d411082a3109a0cf436c82ec855308841b842a183f60a7c432835910b90a7e105820902d6361c4318205117223d4a7a809904c738a41428e1c81af006c0b5921d01ad07ee0b5921d0035035e150829f03f6081410380d704c6528c4544263899e098a06bc205040e09940b5820b0412361c154834501ad0aa6105820902d6361c09c82a910c6229c05a913a855304e41ac86bb06e1035e09c8205040e239443088a506e202d4226824b0ede035a150c16b041608246c3813911f60a84455837104420d1447642a1844e220c2638918853f05ac0fd820b0412361c14f82a111f6082c1048f9d067a3db214fc1fb0036082c104816b1b0e081408f822705b20cac7ce8f6d067a0a7a150c1fb02d619c410582091b0e08147ce8f6d1e160cf41a288f311ca21e418881390c16234c922429f8272218c45388fb0f8a23920fdc58f0036082c1029535044e0b8416d812d065207ec3bd42278036082c102811f0d1d07ee09c8205041219c495481fb0c1648dc92290ab11a507eea3e81fb11dd029e97f915b0551006e113820b041205ac6c38139040e006c45c888d02da0784196866d1e7e0d0c150829f05e222dc05388bb060a202445042f182720a7c150837504420ba4450870d05e10cb6105820902d6361c42f88bb192e1de443840a782720dd410582070e1a4bfc3d3879f037617e4403401b844e082c104816b1b0e04e41368893040a009c00d832d06ca0a1414588f30ea6029c70e432da9021e52178d3f91175089e0b5802700360bc4113875310ba029c44682091c52025c45e422785e2082c104816b1b0e089c45d42f1841608240b58d8705e20e1419688f2870b082c104816b1b0e009c00d8357014e21a471442f184120bc41af8f6286af1d4c0b542f186ae05ac09c83851136182c3198359112a325ca618333064e21b444e830d1116224411081350cde0bc2319c2091ec50e16105820902d6) (ReplayFast.packedGroup 6 0x2f9c01981d702b20c340e981c502ce223c637847909a21cf439f87190fbe1c9c3f5852f01da31e2312c0d30826444a0ebc1d717dd145e0688be717f2010c473445581a22f9c238807917f2010c5f184a308a223943268c09098e239a03cc0d117ce157423881cd1992127424b8be3180200fc32580eb0a2e11642558bfd0c4a0f4466680790d0a1154623451788e2073466485170fce1f7c3a3882d21fa4ed4a5041d783ae33521c9c1cd1992125c6a78c7918a603ac255803502a6043c4c0873f0e4e1a0a1c8c43d1a85075e1c981cd1992145c0eb8e890721166e1ea857f0b650e461c981d705a6041c2cd80d1039a332428c90c110c212741c886eb18c2319c01b8c35234e1eb43ef84bd26bd0e460eb851910c20734664849d05a6226c1c888070a32430419c85190a361bc40e9830b23f20b946548cb711d233121c8c519218209046808cb483af226c2cd80d103ae074c28c81c502c2430443084a3118a00d42ae8391048244643af88210cca1a1466685b101c6238c660439181a2166c44d851903a607140b090c110c2128c46288f11406146c4d688b304a6091466686e307220f446428c89186212ac0a9843d141d23166178c6f0066054c07587c10e7a1d143ef883508b24e7425588c49167034444d81d3038a058428c8861094623c486088b3185e31bc630803302a60bcc3e08c550e7a115438c8ccd11a60f4463548b381a2166c44d81d3038a058428c8861094623c48608253048a333437183d111aa03ac78b873d0fbe116425588b305e6321246acc3b05e62352478c2b905c123a625594ea918b31ac1e88ccc918331846178c67116f054c604489b913607346648d290a32074c0e2816110c2125c45b8153187122de61c8c091969226e9d98ca88f9f14dc2d9459b81a2073466481d30a32071428b85270c922324326864b116e05842cd90c110c2054c1dd86e308de125c07391d711351b8e45b859b02a600d46718c8b0f9e0bcc1c88ccd04a62ffa1c8c6e3038a09741c883388b37146428b859a916f07346648d2905a6338a375c1cd199231bc6948c2e89a700d46234393838a074c1c9810702be2fdc0688c65118a00d43758cf309a61ca4879888f19fe03ac23c810e911f07346648519092e2182269c035039a332434184d300ae301c0348253019e33342b18cfb01a63074857897b092e12ac67f46eb8abe532467f93b31a0a302466b4393872630fa1ddc035048a0eea366c6eb18450e4e0e98519038a059c43081cd199234a467f80d118ca145c24e8d0519e6192c14186a9025a144a068c8e9195a03443448cd481a31bc447486e317de034447a81d30a32071428b8159144626c412483930d9a211c25588c1060d03465f78159116e23d447486f103a6034412d830927ce23c466a81cd1992146428d868913f6284c2d888fb111e2882068c8e9199a323406888b711ea23c40e68cc917de05444fd89c911f2344447dc36506ce267c2858a2c91f323a40688bef02a200cc66682410a9e46fc95c86cc91ef437c41748b791d222da47ac8e903a607140b348f39816300423e8bf891e323a4477c1d30a3207140b3886091db092428b851b02b214bc9a287290e5a43cc3db84d1075a155c6288c4b273e0fec62448e991d2097c068824105ae33546668bef114a074c28c81c502c24304342871b0b0d23ae3c6837091d3463c0e282d705a21b8c1c881d30a320714378851b02c20ce418591f907a9239e5fc91a71815239628c851717e6308460048e38a36284495b84c112f51bae8928683806a0154122806c81df09749cd40ed97be192c0e686eb11be015c2648459077a01a434180ed01de02dc22181e923fe1482470c923097a249a46fcc6f09561baa46ec28f2405236e01a824f04291f0663787c1185d236602093c691af15fc1e747e38956234c3f1935e900f1b8c403483d808220f246acc31048a2f8a38ec0410e39234e255912c9193192c32688c918dd2336333852d22fd23269d98c60918f43fc02092a0875f4e8c2af927f075d23160a9815517ed230e54384bd1515115610f8455049a2f9a45ec03f296922ce67184ab19b922564c184f91319073644a84e9038a073498093a91165225645e88949183308466248bf825a555a45dcad309de2b3244ac8950a2e22ea45ec4e9260122ee45d84f909d62ee245dcbaf09de2ea245ccb0f140922de37181c5072522ce44a8517115f22ac54084ef14f522ae2788501177122a60f58e249147150429b85fa912b22544518cba912b4e8444a48a78ace17ea452c05500ae1b32451c3fd1981227e00a8c12913b1a140cb489b8c96193468a93b319b1225628b851b22c6225461584171a81226608384a0912b10542108c24912713f455746fda55e265c1ae89988d7b1bf41b585df0d7922461938d6b12ba0c1c36e951e911748649f5823a911322244e984c71685222626184c513ad2216aa18add098a26c2441c30d266a211a43fd0d718f921ee43d8a13097a283a43dc4bf279521e632685550d6216f4333882d21ce03946394877818a032408b487584be463a438c15126d50a0e2af804308fa0a0a437c49b1a7d21b696882ce90d71ecc3d78821101e4372434c71321e1035604a80d490cf10847e64865889213f492442f185e21b7c39044f589ea1e523a5c45d096506663a5819890c7))) (q (q (ReplayFast.packedGroup 6 0x34a606f8d29249616c41348265259a5094320898f043e00bc47b8ce72761350e38785f503013506649930d182934de47a841307f638da699c54d1f9934a697e80df260647bc694825d18c134a606f92fd2606171c2d88269127223ca693d45504d134765578b809a331564a60474d9fd23e5c3a68fe099c352946de48f99a4e23e49ed89f291f323e46704d1582aa05646be4d118ac217fa682c1cf0bda0ad267fc7132325231e24a88c6999333241304cfb88c212ca679d42502c1338ea37851299bb059466cc127072119b60f9920f017a02ec33688ec99af19549074cd58ab6157ca198f34999b128c76782a4999316043e0466d824619b2662c65109451dde0228776855b0ab41304cc18afe53c265dc6f303a212da65bc5d30e4532d6a1284b4995b0474016474d8e9a4e649af4ca98dce32a235dc0a30d7532a62e98c0e8c7f1c3c31f4ca38fd602ba615c01f1855323632891c2931f1c3c00e8644865b1b7419646f18de20f621c8c98f0721322e4628236990f336c0e08c8699130ca41344c879a1614ec3e04c85981e1152635c37d05620acc02d8c6a98f3016c11e4c75a31e0f72013c041004d31be155830a98db38846808e66956b0c4455a4c6b8a2e08f2633c5c30d420dc2632d2ab0cee0dc25d4cba917392dfe224889588862dfa275c89509d613bc4c44c6194460f7262ac44112f1314e0ac81551b1131461e18860989709dc1b84b4f808e434247cc8f9169d31268948ed8988f384470c84051c252d3e18c8b4e987f15a49c84c0f8cf219d41b848e1981e23824bed15d089225f261dc049265d30e629a8bb09867131c50c4c319e120ac2617c5c706e130ae012814c984b19441b84c1d8a6a459260bc36b13f92c3e0ac8b0e98270074a0f41d5838607540714c11810e03325b4ca6f06be2da25fbcbf70d161a2483b4c0b83da06a259ccb390622275a603d3ad0221154601b855100d51a5e2ff869706e130061c5838d03824a7a5fec1190ca92fe6813902907f640aa5fbd0310d0a40b24afc95f06c225aa5f9c65501c52fbe44d88510bfd2fae12f83dc97d349747a04be786aa1a944754be38be239925f0c0832afa09ea045c08b270d2f7e6c380f511e52f5e34281d6979b19f444d4bb980361c3c15386c897532d5c18c89fc96b7006c0e481c10d1e06a238ec5892abd1246248871c961f05546c04ae19d86375a180c21f005e194c1808adb91360dc2548c67b02961fac31a49838ad2260a543c047265d23ae00d821b11d529ee26391e49447012430a8c59141d067e0d2819f03b1287e00d80bf143e1d5a4edc9db06ce0d945464a1f8c2a492c96686e3109d283e05590e5015d278e4c09541114d276e5c9836b14d9269e39490f30219267e12e91e8931b020c4c6926a932f354c1b283671471265632982e08fb71f6c227498d8106146c0d0805f0c65221e443800d224d21ae342848910d630d24c1d5410bf5260602480aa8bf3006c2fc497f84ca2b3a4bdc265124724841ed459d8aa21672490c32919f1246602a85771aa117e62fc8354922f145c11f49158fd602aa489c0f700591ad635786b51f851b1e21686c692230de416287eb0059243ea438fe689c705f4271490d9df638e41488fb889bf1a7c26f477d8dbe1bbc32144d181d613442558adb0e791d9e3be89e325890e063b3838092173d9c7e949098aba3462483d32b1f5d241639184b0920738e477d82871ed51da62de87689203049c16e48ff8d3e139247ecf1f1e463b8c78c84ab01d6192c63688d282ff05fc47dc17b005923e6188831f16b523de3aa931a91eb38cc7e384011f8923ce10d85fe91e339ec477d48b1fba0fec7e64143828604121f0c50707c123b60e0927c91d34b44a2348e7822a048c15048e583e602fc0ec48e386564a5a448c2bf1121237e25e84c7143d2356139817f251e0aca464c5670ead058e0a08162918b017c02d81d89183094c68048b38abe481a457c4951a0122962ad92128f5712543d591911905217e04481d88cdf0ca433745cd87ea0fcc2e684e284231564108407980f2217a2c1c0790b05226e03c9548911f01e4aa8485180f2554a40ac07920650e8e03c83a2900f01e4a3d47eb80f2321a328c0790ca11f0603c90b08eab01e460846f980f231d2329c0790ca51bc603c8bea8dd701e498c463380f218ca07ec07901f91b8e03c92a68a3701e4886451980f2214228bc079239d03ce03c80f288ab01e437c41d980f207621c9cc17294d0e465708adc83ff02143aa9386801f003c002809c83af153c47b866483a72a4445741cd8d12469a0e2c52d0ccd03b632581fe81a325fc5d2844312e901e606880ed00f22fe2076c0d103ae0c340e981c502ce07346648519074a302c344886101da34a422a407981a2075c18681d3038a059c28c8c0b00f22182076c0d118163004479864b0a2d03460eb830d03a607140b380ed049e03440e68cc90a32146c371847102b2280c68086eb1a3a12741c98391141d1bae0eb80ed114a4d22371c1d7061a23ba141c64b05051a0e4fa8a1d06ba27b2076c0d101da30bc5f381d7061a074c0e28167039a332428c8c7910c243044648689093a52cc63340ed81a22f9c08380ed0d064ecc4608c788d0703445f381d702b203b440a8c670066041c63787c101d65324476873d0a4e237c56d40ed81a2) (ReplayFast.packedGroup 6 0x3bdc77c85bf1dbd0fee7b283fb1ed1220e0768b570c7607542b080df23064b342d28a1f260617e42278a5b0bfe1714a128755014a006c051802d03de49945c3889d0bb60f441e784032a62069ca8e8882889f03b406f8b570ac218ec2d28a1f26060754a12889d0c46033c7798db31ec63ee46c68c9b1f6a315c7db844f07f60ff44458fb31f7a3cfc96787d9092e091425989ac9b1b0f4486b8d8c9ad7091479f4cfb908e0ce46b54ce19ec63ecc7dc8f3f1f6a16fc7db4b5781be03b444e832d259a2d5c2e39303176247bc511835307ae0afc83c4b5783aa5094966832d01be460c00d80ed113a188c067924b1e160d540358a5b03de028c052875519ce499401683db201e0f3c1ee856728ba0eda035cef31b6601ac2a9803521ae197c79f4ac7838e023c1f64ac18d72205255cc01b2b0206b252ec35906ca2972555caab157209b4560434d869a03fc16746db81721b6a098cac7062a2d5a079c0f30261325611091e098f70afc9ff4c1f87ba1f6696780490fb10e4e1c9933697ab1c4ca0a4a73803e0f3a507c01f0ee9163633b858c828b051467d42879c863c0c1438f7087e70fcc6c7491988061f72485d1271de923f66de83fd1b7105a60b48db482870b040a14883913a033c11c8883067236c47788fa52afe3cf2076c0ed0c8101860308141079d21c67738308907314cc29d944101611f769c08bac8fb72ac4560428985120a5471547c787fe113a3d7c3ed02760ce232fc24d1231183601988708bc71224a6340ed913a037c8b380ed1e02183444e83d101da16ac2d280df0bc6435c83c924b017e06dc6e092cd241e0b2c44e8fcd0abe3f9c0678d3511e2197c64a87b70e8e14747f8948d1d6e122c0a980012225178e8f785e30c1a0f443e38d350f5d1f1e06780ed0c1a0f447e68dc11e96157c122926e889f10a422787c7183d183664d80ed0b56169444e80df22ce3f9c667877d1e023f4c30687af00920edc6e09425096e1f6443d89ad085209147ee8f4b0bb6323a3ecc1f31886328a3d7c89d01be459c47885f11edd18360768fd3113a037c8b38f010efa3f9c64d85a50c46033c3068dc1284a00d402b84b70f5e3d2c2ed8c8f1fba10a4227887b0fba053ca5847af9b821f6c1228fdd072229cc4d6460d81da227406f91671e023f9c31180cf1f9a32543d787d9089e10a47ee85e30be2492a2f1c84d107103b6076889d0bc6435c891870f017e483c06f861518b2492c1e8860d0bca23c450785d1008a5214a368a1d098e2f52306c0ed113a178c86b92cd036e492c83c85ab0b4a1834165d1b105964732306c0ed113a178c86b91230e1e02fc90794250efa439406f861518b2018c1e885a51a6a0f3c5078b4d008a129ca42952719c228022f1c0ed0b4a227406f85e32496222a2f1c0ed07aa037c04180df0092169444e80af0bb7439444543f39b7236dc6d38db481db16ac44e80df22ce183402483d1193631ec777890b076e03b4647808521020fcc0f7854307c2038a076c049076e11c407683ff082a3c84912849711fa3a32076c049076e176c2f18d911e363b947758f1d072e01f42048f27244a125c7958e8f1e4a00cc076490b9dc6037c2d5860d113a0f4463d8eef22ce3ba43be94250b7a12dc4859221191e310c5014ee381be183444e83d118f63b8c777d1ef113a459c31180cf109a3be477d8edf1dee0ffc3ed4a739886323a306c60d1073037c44e91671edd183653991ef113a037c8b3884d18f63c4c63d8a7301be22748b3860d10723bd2770c3cb005920e606f91ef2832209c44e91670aae20e43db872d006e2274067877d284a3b7c02a852f223a444c778814f22aa0ce4169830a8c1b227430647db8e6a10a43ed4c7b98f60a4c06794931e7d31ee06f889d22ce3b82539c0df113a459c539490b9dbe242c63d8ef89dc7459c06b460da2ce363a053c60d014d16fe1fd85bf18f701f42148c7b0e69369e21494ed192936466d382891b213b866c78b6d9b820a4c6d94a739df63ee41498fe694cf173c13e4a5b96da299c52d836114e53b6602b80551ea53b0e02a80689593006c0164ac195822b2489b8aaa9ce3173c22a4a599ce22962744cfa31de20a4c7d74e8386a63a0a147ce23051e3bba73dcc15199e0a5462d47798ef214521f8c3f11cf60fca741c27d04f639ee29a8017016139ce7b08faf051a3e8a734ce2f1f5e0a5c7d14805900a52248d6406b9de63efc6d9825300d534a67798fbf04a636ca1a2c345094515f62be867c94cf0d641b38a66913b037c69492fd0ad207549669425008e460c102889d11ee16c4807898f0bfe339caa085c70bf20f741db94211cd2028c0f7812d005a19bc97a87c1092e099c16881049cd32db48f284c71c9f1bf44d04b8795ea2d841b08b869c4338cc1458f6496db0d941b5835f16d938661198d509b3b1c3c364489d995e34a400d85b125fa3efc06f92cd284a15a4023898f07b636541ee92cf19ce17fc47b8541079e060436f84b525f24f7c4378fc31f7a4bd444e4d95a4ca34d40f7923e80d73bcc7df8db31f6a154c01a806a9b1b3bcc79f8db32afe3eca45ec57711793606649828518b535ae77882851ec1358e77d82851ed5098e985826305220a2c7744d41a6e235026b0cfa31c5e0a447784d538ca60b6a6a8c5f30bea10b46424d4f8fc23bcc71882951f81)) (q (ReplayFast.packedGroup 6 0x110c5d284c713fd2bae48f84c712e9225644a896291eb2bac77844079a6e23d47eb84071c712afe6628860956f049c3ec4a3194624fd46254aa395462a9a066c0cd03b12ad677a8fcd052a38ca4d1ce8b1d6e0a5470648839106268a51cc339037e4a8a519cb9f088625ba518c32b0c69272e37286429377104c50149b9892e1452209c4131c8248f471c441388263f1c20f8fe6882710642098fcc931f263c7d549b789420eda4d5cadd15860c7c4d5487b887a21ea4dac31d0636284a346d41b0d1926ce273849711fd263e7d784111f49248e32884b481ff03fc0ec4917805e09245f648a1974e12f45d6488b9f563e942098e2e90ab222c42a4131826227f2447cab51365222e55b836906b62afa42aca39146228ca3e9c2c706a11d46a06853e8d6f50041b8466d9a0626521c2c3850969151e2a391a089c31174270444f83ca27ca1a2c3451ade10146bb4345883e101c6f94221a63e0882121c345094d03f607e888e8443549c27c84fb1501065e37f86b70a4101ae0cb85b100d5065e3a8819680d708840358243114219b40cbc44f131e065a2a4c5f50e1e152421692aa832f113c0cb80bf220619042298ce711920f720cbc197089f088403585b12629065e48b900f10aa087c017820704864cd444582330462509413480df1a4e011c16082bf1b2a2ac40cb942504864cd4035844f27822d3497c81d3136a37dc0ac87d29117190442a80df19ce222a48bc8550c82087c017942501be4b3467388f7047d2156121826710a9232e387821f005e081c70c433198ca1152121c243043e00bc46581f3124626dc12e8331241e4b34320832d017e245caa687c0936f090c46589cb0ea2232a491c21f005e4b3446248cb8486215412e80df18c2090c439c25d12451d46a1281d501be307c3204243848608840358337154e07cc110806b284a130c60c8aa0848721cc3a885b104851e564dc89ba8ea321cc4c791ef061a088403580df259a5094320832d01224c0c2ea88cb03b607dc0f783550ea20994023923f1a6a065e807806b0f2a01ac22793c125f212d422884c7032d1d465548a9b145e2a6438087509197037c0ea9425259a038c3f580bd04860994168867105ae041406f92cd008e02bc97a93df07b921ce1948855844201ac98a4795937626e43ca47d38fa626ea121d18306710886120822103e626dc439885504862c1c2c088cb248e23943bb925c91cb21040f988c511ca08ea583c873048208844db8855266a01ac57e92170de92bf61ce8ef0939716040f994bd241d232e10389b704420904a7780150042335a439c9b7044207cc120887322ce0b5ca66487385da509411081f301be1fac0f9944d02c121c6a5f8d8e90ab459c8b780db009637822a3c6e718c9088611088550e1e0dec00e86450c8621c42d285471aa121c6387806b0c8a190c86685a50be6232c263887290ab272c30a80df284a184411082411116184430786ef061621c442a820b29462bd62d583709563028c052802c939726dc1108ab117aa272a558c22107a231f422749cb939626dc2d58ab121ca492c881806b1106088422793c107aa540496a839f0be209d44788b1715fe2bd44da90c322792ac64e581b70efa26dc2d285ab284a037c110837b259a23dc120806b04762154184830b2a9e006c169936505820dc42e98085005a02949e0937f094d272e4db85ab04420dec31d85ff113619ec22749b78482190406f921f29460f6c1ee8a2321ad0a7e55889ba848f1d744e14221a306088403589bb098e2c1a110c9cb04820dfc19c824700d6113ca8093c1044216943879103017e448c14f8548844326dc11042478e1e090449c8c03048d2bae6508fa4939701ac4db824113864f04a808221220602fc8f7907927e6272c2d585a50eae2aae969877d096d272e9f980bf220619041e98ce71191091e120864107f6091a4dbc31b061e26da3cac795139644f24dac9b5098e272a4e2c35b15f926fe34e8d9c936b2c7421e8b148fa726d44de89bf138a1c340f58d0d09da1f4a4e5c9bd087a26fa3cac9cb09fa26f2110d2230f3e456411084c7155626d2110caeb15e208843ca49b993960d744dc4b1f823204a40164ab193960da44c94aab937e32544db487f8dce32da3ecc7d910fe12e459447d98fb22c8a50fc04927f9090e0178a1f0492090c5f24aa3897a2a8a37ac6f5160e0c3c5784a1f805e2fd41228c62913b12f4a978aa29107220c583831b1391220e18e832113751e5657591e11639065e5838b3514962cb40cb87948a2f00bc28b487f89861f6625e8b1e8bb721fc3df444f80d6270a076d3ed278501ae076889d00d60fee2b4942887e7153c32f414396ca0d7c536406b81da050c2f9870f01be460c00d889d0c46033c966942503aa23dc03585db0c721694153844f0a923544445930325561b8c67d8d63029e483c3ec93bb204646241e783fb07e62ac4a47949b155517e6a00945e80d703b406f889d019e3bcc6d9806b0b4a113c6c6888b1e7e3b647e182450aba449a035c1430e1e227431180cf243601ac7df45db931e050a227c63b0ac247bc2c08a1e828703b45ab81d5284a4b3431d856101be460c00d889d0b4a287c98185f9089e358c52d81ef014602942ed87550bfe2e1c01685c511060fec96787d9023633ec55c849702850fee1fd82851dea) (q (ReplayFast.packedGroup 6 0x3bc42ae8db100d6006c31d85c7015a306c096931705be468c16783bb06023cf222ac0550c4909d613a86c088470d9c1ac89f0830b11542c1867c81ef007c010818500f101960328c75120a0196032842301ee17248b3839c8b9303dca9b8ba500ca108c1ce916f002e2014140827f1382300442340f7aa6e2e94032858123d2159455d82e305b63dbc02280f71762172415f898d267a211a55dd1e90aca353a516cfcd1f660a5c7194871801a23621cec39d10e10a566e08d8f052a359242dc00100d1178e01b806880cb178c0328c7505c501962f182e322ce463c0328ea51c5e3e8c7d28abb1f62062c2ad883c8f97435c1ed46699d4a3e947d88c091f19198e2ef8a2c8bc7108c3e58da3231e0b5402591c10cc6178c33494d3009602c429a83e301060b548c7885b292a04b480846699b46012c8e08e728bc7394c72b8d691c9a391434285e28cc7198c334829720621224813466398a60a5c3314da3920a1f2e79787ca80cb01948d14b83a57e2e0a35ec1c9056d0196762918f040a1314263842305aa012c8b791c118a6198c14682971b46019404186bd17ba376a35ec6cf23d61af46f040659ad2395c72680651c893b1621187cb0725357607d82ce80cb01946ae4ddb99ca177c5df47cb8f963a226ebd2d1262e143a6d1cda31eee3dd47bc8f7300ca532a629d0272062375c5fb94c71ff5198e8268ddb2072198c82749058726108a42dc86107b2440483c47cb9dce108a35ed48d070919a682784892071198ea59864d1ff9149e33485270cc5108e4828423183e26c2211d3d7110a26b426387cb15d21af42ef93a50bfa108c7858c528f9722144d693a5084628dc285812d12620b8c90f86ce8847111c2f084ff0ede026c42e86090c161fdc56c8aad0f960f0c77683df08451af60f284c727ae221457485df274a17f442d85a11bb61fdc36b815310663b1435e8f0b825a28da482d3d7120a26c47858689174a4e942f0844721413c2e9eb8ba5274a17842239046920b163c9eb8885098e0794482815902aa2e949d285e1088e3624318812d105228dc3fe84ff29f12416a9a9537120a4f5a77bc445229a2f02482c885135a2e949d285e108e2376c0a98ec5025e45bc7868d012072158c1e8849b12093bbe02580b0995b04bc6564eebaa5e46e2773cee7236d3ba633581708b1343e483c84b1096616249694ee78b022bf2747c7a9070d0526a97823721ae08e40a494f096ab02545aa4d0b817e342a5cec66b08652e5e226894491f70d441a9827311f52d967478b6b06c62e72530cb9714c22e4c1b18b649dcb47dc3654b9794c20da41ad8b7892cb112421e8964967f11244704957967e255a360c2a10d812e365c6844324752e2e5c58b3d172e1f445b54b03955e2c0a45ec68511792dd61b48b749dc7102c5014edf93b62c94581836914853a3e5498a709d1b0b0c1704e37a6ee10da4fbc9f7097a27ea594c1c7165138ae0be84e69c33189c7f84e01996630dc66987ab194d37de7dc8fe91f2e3dac43c8fe69be754f486b4de1940634362f08a2099531bbc6544af19a1a280a18ad1d3062a2bc26d3c04124212c6e21e8b1a81ff3dbc4e140fb81f603fa5b4c06b0bf9298e5318b691c0131261bd88471955311e6238c49081a107c7664c8199021504a9d4d958946129ca3684d92779219e2cb8a08883b107471988671f9110766ca841b083a39026cacff1083e38f246ac8d51ec1364677989471f652e8e99384a68fab514c3ea4973a2ba2e8c4b949438892111c4a14d8d9f8e3bec7f494d11d5d35be07b94709aab338c2514d37a722133a69ac91f089a281a693cd351a6e349c7204d3788320ffc71b4d359c723f5c2068fe69a4f10047ee4d0d91c2112c5104d039baa451a64fce391fae102c7f14c85a9723f324f3c37b19090c3e18d830f13cd2a367d28ef1151a327a67dd0550395336e9ec8860996f54649bb47d58faa1152650c01d10a1326ea338860911f223c0984c959f5e3eac3138fac990f11c42f54c659baa2c4a60cc90f1831072e9bb95190395318e4e1814527812b7e26e92929587213426e47cf8a7a1f3a231c46309bd2aee7d88ea5092a3e921aecabb15860d7456f4a6d92de11345d5425194da0942546d2351f6129b624484851f9129865308a8d06ba29b2630ccef218a12347f94c579e8e3f447cb87e31fc1312e263899a983f52ac7d686851f612b5e9788ad7089a4bc260ccefb19423f1a609cef3041e3eca601cacf089a24f25d1c44317452fd653e844114e92f9615f83530dce553a5eacef319423eca5d3c4c1174d16fe7d58fa51e7a3e9c7b085bf1f512e96a6f94648bef15042fb4b9f923e25d4260897096af435c2c58136966b4e44131486d89460b84081886d08dd2c661218860929f253c2218b18965b0afc1a84b29837e06a24c6ccdb1319232600d88c8930701ac4c144d384a6134a42cc36510b11836240860c8eaf006c3ab49178556321a471c06b18251eae02087aa915713fc4554743a6a21d0a46ec49526d1235601e88dc844f150411344cf8036133a3e9c91719551a8635087d28187030c46a4657827e238a1a6c657069911b626c84970a6a0fdc012853708d92c762fa85f300360dc228bc21f0a2d2c56240936a8023153c00848b58c1222d236ac1e90da92c1e14a8d548c6b506c31a4aeb95d6) (ReplayFast.packedGroup 6 0x74c1b48690859724fc48141b780ca059408081b72256050466c41b78b92052403281651e5e048408081b7217602b426e8317154506de2e4806502ca04040db82cb19b117260a4806502ca3cbc0908101245a172433a84dd113a2a9a33ac0650b9242ec15b45c980d604f40a480650c460594797810119b2453c2e481ed09ba28bc5538a9b152e24ec1898faf1de238bc7b080970b7a2c1a2e4c06500d60b2e9ca914e829301940b281010292151c16591b723da33622a3c20902420594938912b008a020c09d42cb80ca040409081651e5e052416581b7062e2a8c487851b9286300a18bc13f24f61adc18b41b7827a01940b28f2f020206dc8f685b30ac6146c5538a9b152e0c4c7788e552095146e4838ab5212e1a24244812715b90c5e31b841315ae30620a4c149036d0b2e104804501064dd409d851a836f040466e8064829316ac2d2806b041204f40328165024204048a781c303da191c165814924f654bc33d8235036d0b2e2d585a50412171c31d863906e219442a34149828218dc135877d096e0f4483c8be321da1f6a09ec06502ca04048a88cd88243070491341018292019409085811082059c0f691970fa6239409e920d00c6007c0b28f2f059654dc8cf8101046a31f413f84dd156d0406090813d05961adc2c0810100ca465c3e988e5233e21040b381ed241a05947978d4f0dea2a32165c13d00ca0484031816505960f5418ac1271a7d0b2e09e806502421604420816703da465c3e988e5241a018c00f8015040e05947978d4f0efa4cc455b41b7824628c209ec12124c201942c0884102ce07b48cb87d311ca0594797813d233e1adc0db922b015a137403281651e5e042c2098f32836f04842c0813d0d6e01948cb87d311ca467c420816703820594797898d1a9e042c2098c64827b048493094ef00ca160442081670382081c0b285ab0c2a0acc0db813d009a1df451841b78c2a1604103863b0eae0c0433a926c827b01948cb87d302421604472884102ce07040b292610c2a0acc4c685ab29de3cbc09e81b7059639ac732894b1616110c085413d80ca465c3e981210b0223944208167038205949308615056626347978d4e824301940b28f2f024104060a4806503ea059c09e913302ca3cbca77812080cb04040329315029331d41c9410182922e940804149820201942d289c327824c543e981490242463c90f91c11e5e005caa28407252505262b081490b921622097c43901924982085cefb1b76093c7d5410180ca270c9e0812f2a6e54d4080918f22ce45bc2b280170b661c8c2bf932325260fdc7324101825e019498a93c11386048435b81490b12117418a8c7d227e005400f82e3025a1264949810b015e040218ac9c307864a4c1ab88f0825f019498a89c30b4a04bc8c783d1024231f4555412f87aa01942d585a5262a1f4c9e089c307861df4097916722de005c9498e551cca220c38987d4825f0f0c1e5806b0fa6019418a90d7227e0ba444188f5025e395218ad27b15fa366c18a831713911ade2b191e88b07026c04c892a826f187c09b42b780d602b209bc0cb056d019609b8c7500c90d0625184a7095a2d32032c137072626b444280650b120f7424d8c1f136208f668a91a280cb04dc1c98065110a4e944d6806b003649ec11e80ad0c82160c1d886b708a617fc29f85c725120d0235bd4fb183e211c4a280991c5d160e09b83dc863734046c7423da35e04b44238f3d1b623bc48d186cd1f5904de09b918f22de459c7978017047a0c6c43088052a8a101c501431b847a04dc8b780151e5e459c2b2918f00ca0c6c674858124c216242e48804863749eca42831b1a2a211cab694fb054a518c666431b9e7a36c47d291a31f620e744458055296d08f60328137063601ac470916f00323cbc8b38565231e006c58c839d047a26ec31c863b0b8e279a1ced1a51f550c6e8b7801522ce15948c7831b19d2160493085890b92104c73482e915d90c6e8b780171e5e459c2b2918f00360c6c65591a31cd219a431c863b0b8e34c41a58330863749ec11e40938b02024a18bc321062e246c22189de826f01942c181370636221443087d3073a16ac2d285891dd6353c2e4c615003618ec2e48c24863704dc2c1806500360c6c4d6839d0b56169436086b7047a212c97983709097171c2e882e91a4e2bb2360c5a50476007c35b87751a9d1ade03589030c4b2cfc501431b826e160c03285ab0b4a0c6c31286b70d821624155845f0eae425c34489b102b20a52360d27b21da545c42346b78b561694312839d0b120aac22f87571a9d189630a837d0036137415985c9039e1ada18dc0650b0654bc11ec849108d04de2c1806500d6024409b888510c20e742d28eeb0d821854430888500d60acc91580b30382016c67a823d0ef64f8c18e831b136a1c3449391df0886212a09bc58300ca01ac31289ad073a227c93081370d830aac4c682e2826f01ac30a8c591302169409b83d48c4b01ac3128847189254bc93d8235025f04bc171462580d633fa097c01b025a04bc0fc8a908b07019400d8cab1ac216ac2d28583110a218457e85891dd618543128e8906e218ec32846259dd632ac74485c98c2a18ec2e185c7113619ec63545838b5616942c18e8900360dc431c863b1aa5160e2c185c30b9e55c22c1ce890c1e15042d285ab1f62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x142c0d8473b98d6319232cc95b12cd10c66b18fb8873b01942fe93f905c60e742f58471048215a42fd85c50bfa1aa4451801b08620f445ce89731f5636ec7578fe91fa2204c34494750a4d10c61718569272217542188973183208f44938a09139228a450980990e7510c69158267043e08f460f92b713f6249c4eb8aa314510e762fe93f90bfa1aa41ce897318910e7617188a30ad208642fd85c518ee006c2fe842d282e0b741ea8e6b17c60a8c32c83c3038210c460d82c11ade41ec4da88f9073933768209049207a40d468b8e50999b159c9128a5299834fc44264c6b9baa11244a84c69845649ea300c2a10c020aca62fc8f9089224721b7c36f1f71289e2768a2693771b7c4dd465da3962a2c5e88b910cba2eb2629d1b5059d31267578fe91f563f1c344920a984b48042934c19a08a1a24345909e8b37166c1ee4a8f89fe13b45474c0f98ce0d525b3c0d3125d2d2e47c891d0376112425d84ff1ced04fe09f8673981e19ca4b8c2cf018608fa25dc91d012e06ea0b6cb4b02de05b41898b66873b0e745b8896f123e12ec4b84c17a77212c21e4c3c909612f2600c804d179105d61c294dd0969023e0ba808e98070dec17b889a8cb319640818be2966f2cdc7f04bd7a0c61a148334465804a041423283f694cb3e5c7f28eaf1fd23ee471c8f6b067a062c3428a64849b3e5c7f28f471fd236ec3268577049a2f5a21dd0791dda10ea064c43721ae03225f1c8430cd639aa5d4cfe90d663f8a5b2ceaf1fd236ec77d8f470aba054c1dd4b6188f212348364b5da946146c45eceaf1fd23bec7f288bd1e8d2d464b98cbe9693054c4d34b479b7a034c71e4b45a1b238fa4bec46902f225f259fc87708712cee7f18fd71dc638e2596cfb51e7e3eec3f18f8e88f73fa47f1847b1fc113360c884cc963300641674991888e11244c84b0b908610e2474c47111d111fe7578fe108fe3f1a273c17d09cd2c1e94d86fc95fb50f45ec8384956f122465944cf893e2be423742cd899e0b3456a485586f20bb442a42839fd23f1c1418fe093ab2adc4ea89d6956f131c5a34a719de636cc6b58ab691cf239c15a437d86fa194455d8d0514e12be6a3084a695df39ac4b9494799660bb44a38c5a934f269c0364ad78f82099256ac2a1055d2b1e5748501146d2b060948ac093ab12f426389d491cf239c9334abba2d60ad255bcfb31f8612246c84ab5a4564ddc7764aab8d0a19821e0c4a907812a8e3868c5e954310dc4b941958e120652474c2e111d23b3a490c92121ad032621a8433019252ea4bed1c708d214f447f40cd918a0be4066497392fa25ca54dca9b24823f8a54dd4cf1c66103c71c4a979afa36d46d787ab1b852a4e0e481c10351211677d8fe504a636ea2c4c2a1056516162c488448877435c11b858500b610ea421c0c510852a469ad852694e741fc4a38f26844f0b4c113458d8dbe386a1e6c3cd0b1929c64dd84b48347524423a84891eb60914796419d834606740ec4a5d8df246da529c42d0d95294682889471e1d28c61f6830a93fb19448e34305a10e0c124e0c6df138127c619c89e9a1f22182182c305211611d485145978b2e18c24f3d099213a11f483f46bd80361a841a786010d79277e00a950293831b9c37783308ecb034c828437586ea5482114c765045126ee37386ef0de60cc2474c8e926f126d69e6850f253526ae3528b2c933302b409481a11229139e34f84e69317099c90f496b94ba2be453440d583d203524b2c31314a125862f2866692bf10b436448c781d2231a42fce311f72034c6d94087810e217a4a4c7eb24d5241e4a48907133125261b28c168c1b1a1c2a7860c86330c645a4426d968a09b45bc494384ce019249ac2a314e524ae5ae83111721248e18c831f16a1246e57f831115dd241e1b389a0920b24b42218a408b07160c51a8095127923d67e18fc10d5e3ef23a8c01b0ea123966dd8efb1fca23047e3489d811a33ea44ad3751ce22ec2447c5b100c906ee0dd8a5313320c64538488b89fa065a442c1cf158d19c61e382a30ce1212e1b583651751210659d826d16c1204651e809712911f564af83670fa91f76585844312951f6e16e80fb0ce11f564b5835912c116765c390bc87570eac8f9859c8fa7110c56a47578aae20448c0472380ca16c41334423884627f41b089e88dfb1f7426284c314111bd625184af06811b8e66083710e46248a190c9ab218e27d41908b908ceb19d485f46cd94c2130c2e446c185b631a4171469192ca225233ac4c30972262a334c669098e1722334c6fd1c9e27f41ad89f08b932a4c5b245478096470227dc40d20790c3e8e686e3236104c6098830f111d0b2e165809b013224d2165ca77012a25ba09ec563076d04068d1866880cb0b2c080813d00ca059469f83dc862f0d940a142cba8120192080c06502ca047c09e810100ca05948cb82cb0b924d2c4028f6f01220b540938c1f069e2b745628a37157a13ec0b68bca85970194165813d020205942a383170b932a9c09384c315410c5e9a58127183e251456e8ac5146e2b9c27d83651a0d0b2e09e8640836f235c1ea4149838607440b3413d836e2e94032816502023364035813d02920194090801b036e18e42ea81651e5e04048cb8141229e33040ed81c303da152431b80ad1a22170c2e2927305962a6c5178aa9154a) (ReplayFast.packedGroup 6 0xd9c5c041699a023bf20aed22d18f20ac2049c0d907ba18e404985a5163a006c38785f50be6212c15386cb034605741988377005e32cc19c814f197e334c5f68c150ab611520aec3dd0c72024c2d2801b0e1e17d4425815d06ee070c0e89371067205844d58caf05ae36043ec415d81261c3c1ee86390b4a2c7400d82a70d96068c1ea85f50be6212c83c837d0ca61944a138b5d02ba0cd44d581688347024490f80ad034e19b20b4c16905ae29420b4cecf233a302c3ec867511860c5c42f415d867248740568abf05ae2992049c99900360cd419583dd0b4a18ec31c81690282024c1ea839105ae057409382d3023e068c2b0801b12921b8c2e380f504c61b345384391828218e431d85610036547450b919d0dc615042e285c324e602b40c28513123105a61ee86390c7616942b0899906560cd44d583d520f2251c16b815d02b6047c0b481a390aa32ba0b4c94913fa19d41c887d910be05a40d189da928f26641ee832b07aa41e42d286391576158431d89ab142e46744a386390c760cd48e0921f05a2005c00c8c0b0eea32341a7897c928f006c170846b14c24dc47678caf1b02251a530c9950cfa2b6a4d5c32b024e129c50b8cc50cfa2fba4ccc3dd0c7218ec2d2801b1332024c1ea863b1a2226ac19c8c030f7d26ae68885c30b8a18ec1bb92052546226c05681bd095a49cc28981d3093e0c1494d891d12dd024e2b0821f0f12024c01786e293330f7431d85a51a22114c2e385c514c20ce41bd8c031356226c17e8a73243e26641704a73880e167442f8b9e94c30ddc1938bcc8127087c01785c711360bec0494a5184c61f624fdc4c3154d061637a84a7030a128a3e8ca9d152a2a6454f87d11549084e00a8021051500ee77d8e391fd23eac7e8855d0076084c3b0872b1a9236ea4f4cf0529b526d60e9891c88ff11fca6d49b382a636ca4bececf0946088453085151f7925e66aa851492d741bc34290728cd319a442f47e3887a11244bc44dba00a41a482c87e31ea9061628984db030924765a38fe2923309440c68a9b14ed245e1558c109227110c25e8ba091ef112449748798e560034036408f9526023a425c37b109519de47b889e8c370a3443c43c98cee0f221e6c61b07991c0638090c89223350473d48fb8392245a442c20b122508261048c2e9107077493443bf872e0efa43fc6ef10fd21ae34f89b290971c3c6a8481f83de2ae2409c20b1221134623c84d08603082c180481186e64b8a3a6cd430c811c8616388fa85932e7421a82c9108519c65e382668cbb207c2268c548a8f16a41b844e792fa14dc8e344cd97c6235a25dcc67262d0e769f38315909606ea181cb3916790a2e1e38b0a85073ee471c81911fc508067dc8e3905163daa0bac36f0e99046e095811b005903662fe88a301b205d45d282010ace463c9c8831505c60b84195895b1026098c39d8fe51fd23ee471c8eaf0d0a062c525420181b205d40cacba507b905d62fe8c971146006c19b942102ca465c08f8123022a34fc1ee856122824e445f191b512e63c147d58fe90d12197206ccc77114617f400d839d01b2151c5d283dd0ace013469f8ccd0bf64e44096811d0e2217140568be304c625cc4418aa282db0a0c77d40d98bfa4fe41ce8c77003605d42b4944f0432171406c80ad02da34fc4ef943d17b2139c4da86fc82db0e740ba80d9015a15a416a939117be513c2e282d70432041c45185fd003604745f18973099a0c0c338816d04024a6c47c896b205505b605686a9093e337427485050376247447c87670976493457d816d0329133600d85fd114617141ce811d17c625cc0569391244a126c2c6950918ca2d2c266467186064f9c5b8929286072214181825b07b903662b4944f0b8a0b5c10c82410bfa1aa445185d5003604b408c925f1a7e2f8c8ea8973278227a406c81a7060a246206cccdd18a2247447c876709d202648488e671cfa21ac06c41758ce202b41ce85fd003620442c687210ace013469f849b0bf64e442e2826302ea270a266d02b1ca240f482184cd20811c864088671015a1c845288b068e4317f4408858d0ce202b412089fb0e4129468a083dc8e4311c4056873b14e6294463689c325261c8462048118ce202b41ce93c5102227ec9e04811873a4f142748671015a11c424c8811073a4f144fdc9fb04c5204605682410e7631b44e19293102243e481f8aae8ce30e742fe8129025a34fc3388edd2782312467482d312ce503c78482632596100c37e4ce9914617f436089fb256931262fe858d025a31244304671873a04b469f85fd0a12069c9e082630ce21bf2635c96b1d093196442830698a34a6c47c8cdc989317f41bd832918d251240a5928d1332098a620c19109da291a5aec5c7284e4a32532c2631385275e0968c508ce34ddc203439d8ce22e9463a82e10ce22e941ce83db22d22d72338c39d13ae310412c825f05a217ac238867112e60932338c39d1882097c4eb8567282e4e442fd85c505a22f7c1ed8671078639ac60d8a9315e22992620c9d70ace17ec2e29391073a0ccc194830d0bfa228c170881312b6098c39d8aa39fae4a4c71c840b155e20424ebc39d17d617f4451839d06520b844eb89fb98824e424ebc95b04c61cec6c6496784ba0f724adcc1b015a4ad416741379c6e04da409c2e1256a0b3c5e48c1b076e)) (q (ReplayFast.packedGroup 6 0x91e08a806b048e089a1a0cefb1fce3ee41498d8c81ff509408a8049076e125c25a850b015e020c07f418581ee097c1708333065216bc00d825d048201ac0678715259a509433b87970ada06140f780a5033e2ac4872926502061a84113847e830b176c00d877908e20df41a0818512f219ac46b456da59a32942b692f5094e3b7a3cbd425259a0b842d485af003601ac0248b650f2e242c0f7819f21ca243e93286a1044d242e02483b70a26323c4354797809226dc97a9379280e02bc04192988e131c24598437d854e523c1be890a8c57045403586fd088e4aa2187c5fb0b8a3ba207bc0f7065218ac187890f00d607bc5f4891907ba142c0f790af0a6643943cb491982e64b9c36788a3059d243e48780de90f7045443d8a02921f18ac07b890f2636441c0358c7711460ca41328971047e278c4b3490f861e007431583290d9e4c6c88391f70d921b7c1ed83dd191e287c0248171015e020c1aa9379059e14f465a83ce91870d945c4456d98263ee47d9840f1f790c3e07b8329066618ac4bd806b0bfa099406f92cd21ca1c54117822d061e15b428a8c6104423b7c7de456da1ca037c883942507b60f741d98207079e50044b8430f886e48ac30f8c8f0ada0c3a459c11500d6089ca7289c2910f045403582270786270a436c4c716f906d65d78b0d17022eac5a081b516dd217e2f08b9a8c5703dc170424d892e0eda0edc025058a34c2082cbdd177e177c5dd402980522c1207bc06b041a096406f8091008e03dc2ea856906660b444718d4d259a5094abe810508e2215491f81711946076c3158c6b14c6111c126462b80d6033c7dc8f3f1b663f0c7df8ea7044e2e2401983f30c560a6a42ac06b25ea142c2fe476f88820d6e1ad876f14be0d64535476f86be0d945b1410581be50ac07bc0df04b20814120833305a24b34a12876f17c255f442f847101ee0414066806b019e2154635844714c5041697a8755092e041455840f788e24b345f080cf01ee215242fc5eb17d51dbe12c80bf1a9a4f843748d4a826f12bc1ec40f7826e1dbc07b917108dd21567dc8f3f1b663f0c7df8ea7216600cc1f946b58d661ad47fc48539fe21ac47f947c195e62c223dfcd670026374a3bcc7790a1d1e5e9668ad688f711ec62b41f3887a2f0a08ac01b01be07cc022811519ad07ce0f98cf28d9b462c3ec4345868a1b323b7cf6d1fee3e747e58ff51d6a125430d4751999209a237ac04719451a8600d8f6f0caa2f8416293648bc72d645d683131701176e66a8f14840f081c031802c89eb006c60744f1843e00bc92391dd0f810d6e5808a4106b62bda266c36506b22592237c8551b8111468548d33211e1554846427781ea09da1f8c5550bde442487f43ed9de63ecc3cb8d00874300dc9a185e2873f178c01b8d2e870313c45e5431796ba4d3a185c55b22090a3e2a783a08513154c2a7854d1e6909e62fe8c7714a509de350837084eb17f4451939118a5095e73a828f051239d2121c60b0edd089e79981f9888e2c6a0a7ca8f176d051e7e68d011e0104de7e78f651f22186c7e640f79e763d2c7a6861b1e6d03367f38fb91ed60a346fb406180360fb4066830a80a3024c0288127066e0cac8bb81470a0e13342d281ed030e128c0a784710036499c8ce8a1707aa310ca8e807920f203dc09d806118423c1c8b794fd2a2204dc2098b6503f22b0c54b80d31295051e0288127094645dc049801b0c8216942d5814708ba144c387895e828f024c32080ad0b561694028812709460cac19b809324ce0f5483c80f722de0b841138d6f26f2501c610886d04ea2e8c13c92c91cca353c3ee8b6481ef005400b801911ae3654a8840518ea2024c00d86410b6216ac19c83d500a204b4253850b0a0e03dc1cf80930c8216c419c9467030e0c340a382d1057e090c8b188f110bd090e209885e828f163c2ed87bf05c2214c10f820d22ce0fc4732859d062e24fc348825703d60e0207bc12d094e141c2518339003630840a382e080a3014416984f50ea2024c32085b106720dec1ea85ab061a006c05680f725aa19ec87c85db07960e7c2288499195a146420e827709ba090a07bc4f5012602b450189c311c21124487405189ea1d4404986410b620ce42d585a509460b841138d6f05ee0afca03837b0a3216ac1ea80ad00a21bd4251846f174603da27ac2d7094e024c3a886410b620b4419c837b07aa16ac00d8147029619ec1cf85191699090e58b8a3f15fe13d45884147a2de006400b801511ae365412180c92a2210dc0a381c91d051d4644380930e26006c26685ab0c860f543078751044e39b2443d2a501261c4c19a833305d2190432183d51e0e005400f920d22de51442098ade862f4004764831720cd217e2ce8c13298a1e5a266c0930c8107e670e8e331c1a22cc7164185998a06120a3cca90616073c0a3951111ad03de25184a7003607e467192430dea03dc266405980b219341df45c9971a172449784bd08862dd454148559b4236cc6e1861b1b5d212e830909d2136405c30d8f868dc7106c2028ed48d9b37ac6f2840d1ad919d66808dd88cdb52a477f4461804a11841c246519f9e3404781445596ba098a1c8c0ad034a24521bed48f1a450c6e97289728127024c06c43178f564142049c0930b620f72158cef5110e3aa20b4c1691f910a9e18d8db48347) (ReplayFast.packedGroup 6 0x461c285806b1f4608e42b48c1f2722071c8f2423983b606560ba821f005e142c07b81948367054c58a4195843e00bc650811505f61c7411c8339263606ca0bac06b02ea142c28284e90baa04543a9945b032a10c462e826704c24e44a0b858f228255a40e3835b1b663e8c27d8159142116163448fc289f7071c4c1858f022a1d4ca2d85d500d613ec1ad8f631f864924420868917150d6e531862d06b5071e1bc91b5037a071c37a925c89f704549f3927b138512666698caf1926329c6658c370a9e0cf43bf419580d62e941ed817589f6142c0ca8585093211c403588a304ce4f1400d811500d615848a08ee92722098416a80df263606dc254817510da28422c2c19509f6141413383d109461584035941705ba30849bd84ad10a110fe531835b23ca31ac21f8c1889f701940cac01d08621414035819507a2127406f921f271e528c0b88445a5222d920cac43100d60652218c1d501ed03ce56080f287f31714453434b94b20d2a0bfc17f23690d2e82384fb1ca10cbe3048441115108e637386df0a2e08e217ec64b07f103d62d887570c761db48c780650c7215042e385f3113603d4437832f05fa0bdc17042fd90de01ac8c7844505f90cbe437806b254a0bf605689b9069503d63b6806507a203d463e84b31e2228e207ac6390b8e01ac3b680650c761d5c44d85a50a8219f417b80f505fa16141e885c52ab617cc21887d908e201ac62b8625165a0cbc62185c88863463c1318431259e02b462186248c731db48c785a50eae18ec31c856100360dc44ca93c50b851dbe4e084b08b87170c36585fe8edb01ac3b646979de22a34a708f608b87170c34b47578b6201ac3ab8cbb07a21db604980648eaf16c41bd837700d601940498339231e285c1768cd88e73125445247318ac65452243c487031e0432397c55d006a093c88c472180aa4472381c1af259d0e8643883a08dc711ec3ba41098066034c05087310e5e43cc39394af0211136626c9376804f054c01346c184be459a35ed0f502191a86687833d0eda1e6c1b6469d80f63264959929c8ceb546c430466b9086496a2fcc4ed11be4bac61445e7a68e18fa2bed33108c23b82118c02d04620b3a279c4110ead11162be951d0671102676986e31da2102476644219d7a101475d440b9f5e38bc46a8fa48697098c0c682d8859b1b0416d82c5069613ca0edc26900c90146035805082b7056c594417b8ad205eca1b8c3082f705ec0ed8723009615a416e82c71a6d076e2b482d108f61af20bdc569059a171c0bd86150bf505ee2b482cd0b8e47043a1817b03b6471447943d98ad2006c90f804708160f6442785c701061a74210957301551086116822f0e420dc2205c0470ad2102c62c85fd00d602aa205c615283d0f6602385692ac6306ca1b8588824b0514092884285b319d43b786a11326045416c8a4908163c44210849b00a2223c1ec44218d42264c205918b0dce1dbc0a0874b19760b6452485e723c605840b281f5147a0c34335888d155e13a452685492235102e35089930bce292c0a08115125a0ee41e18a410f0605840b281f5061a28f419b8a2f21062abc3d387390f3a4b04205842a85b31dbc52587850cf628ec16c86a113261de49a642d98e061a844c98141022a24b40fa8a3d0626113455782d90f4e1e9439c842114820f0c3a585f9148d108641286a11326045449692c1088a108451f47858d42264c0a08115125a46648c58a4107722f043eb87a90f0605840b281f5061a0b6451e47838ede1de6350812713251dbe52184c314951c2632680e9180d19ae52587090ede04544828a410cd624b23b7c6ef25b619d2384c6a11325102e2058a3e8d43131c5254675948a12f4525466b83d202dc26389930e0a180c37784bd0986291452191a1231611741dc8a47189e17e62768a3e8bcf28fc2238449149201ac49641b7836e0f72227c37706f6211a138c5bd04e107ae0f5844e8a6315543c1878501ca2064298882d0bce173e2c886608adb096c39144f58556263223fc035181911ee23d8c3f231e01ac049447b8ad24e4412c825f0b8e43b476d81c9065a352a1e6cee505c10df601989a686830f342a4423985f608e2158c0ad025a0a9e967809284ff2e0c2f2885e84eb04544e142478e0a1c220c2c76f14c503fe13f827b0b9e442a07bc0df003603dc08a806b05a60b5c199818504ba4b34123856111c63534981834f228203fc0b881ef287e11c413a82a7142229ec1f642a7886227a213ac56111c601ac12e914102e20b4ca12938910de0f44259887b08f5091e07b82d705a6006c022811500d603fc0e081ef287e02bc2388083010a3dbc0668227110e10d20c2c0f7003606140f780fe830b03dc0228329030a01ac2fe801d05ae01ac63b8265202251120c2c0f70eee0b5c169801b008a0454a12826501fe19dc0f7943f015e441c041834f277e21cc1ed92510c024b942fc40ff808a50940718bfd194503de06f80f704be01ac2d785a901fe45049c892cd284a19dc27a92cd003601ac4518ee90bfa1aa49c88241019e0ca4170827526f2441c0c3881f0a164b3c8c488e902da0a9ca568675056103fe07b85a90b5e006c12e825f048201ac19981850d9e4d1c4af8d4d0dbe4b34a1280ff0682091c0f780a5121e067a123c06b048e3dbc426817111e22e24609836517e9))) (q (q (ReplayFast.packedGroup 6 0x14c34285370a9615d400892c31d6220348e187190781120629386b11d4d11b60fe84191fc907f62368e7f03fa0e9470f8e791aea105474092251c2e3a1c2fd8e6288db07f471193df1d02105473c41fd8bea39e420a8e8103fa39fc12bc46d092e0edc00b8019190107f6743863b1c2e08342fa85d50902132c9bb82570c6607f231dce79082a3a042fa8e87244a11b473f85591cc61ac46ba85f926b6448231cc11f2781089e113806b047118ce2ac82fc807f00fc484936110f21d822fac5f507fe3f92317c0e90c9a4eba316c50b0a12511a300c0e90c9a1daa2fdc0eb19722d4a2fac5f5212517e623b94a08903155432584812a461f9c3ef8763105a25840fe42fd8ebe20843b0803f0c962e1417e45f587fe3f6a230d09524310d0e01b852e827f0d0c09f428b80321182011c0230515172602d89168b874344276c06b09d916be1d288f087571f6c17142c98a9a0eaa105c20b059100ae0158afc8b13013c5e4458383de1aea145c015051515ee00d86008adb153c55545478036257a14fc907053d08a611493ce8a87078427f809b22a65492140c64501ea190a043c27d05023414043453d8b060b6499d893a83e7111c0f9443d888e10f454245338b5e151a258c06b114612c411344ed8b8e51949e89390899f228c8a0857b02e112c62b383f91dd1129e2b38c3c88ff094c2a9859e88c74ba42c5930e88bf4b3c0ab85fc87d3450c1f443f384aa1a2c0ac91be86b70564127847e8683034c4fc430180360d02143c28701ea0f72143c08b278a3b740c0426d81a208e43368685050d060607a901281170ecc2fa870f01ea022c126832d0d95022e04594210be603d42fa806b0e1e006c0c08645127251fc37b887305a24c2445e876f0c49022ea1083b30bea09b412680f50bea01ac00d81370e1e46540c08c1f01164e7c068845f167509b607a85f500d6006c38784a10a16212416e91950302307c06882c723ca3ee2128c0d307e504de1ad806b015a04dc096806b015a142c253413780d6012409b8915015a142c3818f30826f01ac05681ff24be17cc2fa850b18361c3c0df81a1026e14f48f188d0826f006c2e140fda2020c0493d408b8a7a450c0458462818f02b40cd82d5018e55f45f082d7034e03f4367812d0bd646bc12884e516f22e4c592835904d9031e09882d70336068408f80650436046409682d50036011434781d9018e13b4319802d04b608ac2c4860118561bbc374865b0bd604da07ec3d909f6133c0d385330b1a0114965819b24723b7490f81190342006c09888c5005a01fc06c812d023e1c3c46580fd19f212c4560453385ae13ec8d7819b05aa55f402292cb0ad21c0c09681a70036114c67388ff23aa0c1460f8bcf16862e445bb924f164513ee07a80d889db04640d0819b0262011434780c70c662b520cacfa5032a3ec2272c8f50d6a214a247c7d512a909b67b18fb31f863ef4247826c899f0b5c4c544458a66086c11d443f88461e52063c8c5018e54ac3a14425917213f4513435d8aae4452137c1a70d9d075680486af200904c666981d502622ada0eac091026209bc659835b005e075462d937519a6156c6538caf1926193430d8ccf0bfa0b5c3548cab0cce0b9c94341d5826232cc10682ed1a0104c60988115084a047c098c1d50261059e19c80648263059c37683790dca0dec1bb8cd3084a069c6638caf0d961214359813119560b5c176812d06b910961ad86f724d653f45a8416782ce0cdc2128167005e087c0e886f310c20b5c98484b6884b04b40ea80ac82cf07440e1816706f60ddc65581d518be32fa1adc6f70dca191407a86f7139506560ca856d00c9065624480651b62096c79e8055048200dc2ad8c831a461edc3d980cf0e5a208403681951f1a0b5411e41959f4619340ca86b101b23eba187c1ed233a06b217fc8f114d909e602492ca84731f74224843d129908c627688ba838f055c06f417f81ee09a20abc1c703aa03dc90f9425259a1d4c031858d02ae04540358c770cee05fc1ed83cf07ba12d44378339298a528c222417f80d6228c00d815727a205fa0e3c15703b6055c03192cd07b24c0c8da85692852099c10c942503aa1d4c2c6801b022a01ac63b88a30cee05fc11f914b0c6a0b5405189cd047a28420b4c0fb1aba08c417f87ea82af08e400d87110dca1b7436f856100c611c403588a322824e440e3824101ee037c0ab83d115f2129c24f877709ca46d426783cb095e2ac413c825b02d2194434b8689029d09e608a8309080631ac47c8fa282af018c11c86df0dba1c4403588a30ac2006c0bf80df0df60f541d2809100d6450496684e5284a12dc03594652a8245042c785d5022a288450189d50c1618bc414882b0f9a1ea413c8a11171223f40ab951284f317e421242398ac201ac03194650a8609e20e3c06b174906562ad866682eb04540358a1117120c7c5be406382ea018c0ca821f005e1b0c362806b04ba29720cac0630d861b140ba85170a16019403594650ac2505c12d80df2a824c6c11f830105b505fe035830e80c7071c1ee83b30ace05d41ed80630a161b140ca9187003601ac45183f927223ba40bf843f17ee2df20e3c1950d8a461c285850509d201ac11c88a30036045403581db183e15a44c193910bf6071c2e291e51dd23efc6d990b724922e2a11cc1950d8a) (ReplayFast.packedGroup 6 0x38ac1e588e0811b063416c80d90402163c311832d06a2023452d870f0d9502367e18e3104a23cfa01ed18f000a000c0198259002600f404480d90c4638a47b88f3704a23daa044d15701ed00f60098259000a15a400182d1007a01de035845e807b07fc96780331302036403982870bfe16d47af8f691ee23cdc10180e90c9a0e642a792dc800b00148c7825f1eda004e12f856905a21b8c23d8089062e4a341968352800b001401e88750c9a3fda002c00510ea3efa002c2d1000a004a01ec2d1002721d47ce4005800600cc074833d057a1e1c3a28c870e3d000e16b8003000a3ada008cd8719ce09da002c00505ae00440498c3701ed0046002801100d603dc22f91568023001410c825906660b4416b80d902f6004498192cb259e04dc5ef8ea701e23abc7568eb307fa1672008c0d9002203c40d840118ad208142f5808b08a6339c10482771d4e35f47068b671d5d00161fd918f0125000e16b8eb9077a1ac401e800500061224007c5550cce48243f9400385ae000c7064005801e0b5c0018e111d720ef41688e0f02d20014705400f85ae003c6c182d71d720ef41688d7f02d235ec002c0110009003e16b8013001e3aa203ad3772a3246c2007c2d71d720ef40b48005001e106474d80118ba20232007c2d71d7200441de81690ad6013c01e80050d62155410285eb08e2199c41688351062039439988190bde14942da85b70b72023474d80d3222202843138629001e01cc03a80770312064475082bb07ee3a7c1e8881107de14145da408d8bd6013c16882d7040a02342f8937703962274231861f04264c3c0be8259040e1e24232401380060b5c00882d100263afc06980df129500f616b8eb905a21934751400580060b5c75c83bd0d6200442aa85d505a20014623816b0a5a19342f78e0f1d7a3aec40e803d0f6a20fa0b5c2d70baa000c0028c471d720ef435880110aaa05ac333883510621ed440c85ef0b76384c3f98ecc82d70b5c0028ea905ae0fd2002c00305ae3ae41de86b100220014326816b0b763ae42aa833f0bd611c43338831103217bc2068e14867f15547068d1f103a1ccc9c18d7c82d70b5c7564169990e186a002c2d705a23a8a001c2d71d720ef416881690d820e9c02382d71d720ef435880110aaa0b4400185f50842080c326800501062d3c9ba83c7015e01ac07b8535030e2ec419d940f06da2aa44678b330f3217642c940058c9a1ac42aa80051d9a3a5c7c2833d080205ac40b882d0b9e53da002c4051d59000e1e084e9074e0b5c75c83bd0d6200442aa82d1000a102400195290836207475d87b5192235fa001ce951d32000c74b4005808e0b441e393fd162e14d48e28bb080070e5432682030d6215542dd8c990a62443c40b881b0ae215cc3dc88210cce198423e86810b2a16441648003000a001c1f3901b06e60cfc3f784d488371ac42aa85bd2a52205c200d0e701ca1002204cec11dae3a8419e87688803193463943c1874e0b5c75c83bd00220b441e081698ad617ac2388169078f2d3c9ba80f722c90f062ea86cf1d721ac42048b16874f0b5c75c83bd0baa0b441e385eb07820e9c20d86cf194a100220dc41b010a011c22b84310155115e60e9384884f011c91f441b85a20f041d383c70bd60b5c75c83bd0022106c767861a883717ac75c8e971d363a74208847d16191006358861b175e3a7c20d8e96874f0b5c16883c700223ae41de86b1074d0fd62448eb8874f0f0474a85eb1d763ae42aa8ebf082254a440e87b5091217ac75d8ebf08223ae42aa83a6878f11c41de82d71d720b441e0816982d23a8a1e0c5d1196e2ec21dfc3ff159d0ef616b8ea680230b5c0088ea6876b10a42dd83be80230ed416b8eb9052e38348b3916500223ad21dac2d7052e0ed461b8e0d01ee2d3a1dac2d71d4e0a34749435b9bba0a346d242f99b12374c70487ab1bd50a4617c8c8a850b16b42a341698c363a4a078c0f1050a3a2c2f5918f048205a414884fb1d6905a603580630bf903c62b38c3701e23a2c6be803502d23ad407a83b50092093475c83d11d621574755821700ae1d641ad87191d4a234c06c8e9101ee47a21dac1691d6a383407a8d7d1d5e037c06991411296100475641699d721a146be80f102d211c49678e0d076a3aba0b4ce8b1afa33443ad880f08fe14ac3af88210aa61992078cd7d1d5e3ae49ef8eb10c9617ac23880f11d6a0f4443a8eab1d4a08f402b84ab0d1213243f487190fbe0ef422b84270852132c9cf8eac81e3013c75c93df1d62192c2f58471040a159c61b83b50d0a38342e1921f1d4e3a4c12081ff0962075c75680ad130215bc2bb80f1034a142c03f84bb1d223a8c229816885230a147458eb90a9e17ac23893df1d62192c3428665105e203c291862301b10a161488e0d0092170c75382851d250a461488ea6876b024406f80d31d721a144a9401180223aa42a58489076a15a475b83c1106a1ed41d384111d5d0f061da85691d6e1a140088ea9091212021dac0111d52122474588c11af900462b58e8b0022094c6be40118ace3adc75c86851d5e189c2c7864117760ed475c85671d6e004475786850a7214d420a862708320ffc75985231c1a3ab44069385010a45143ef8eb1005a132c23b80e708b500461d88eb90ace3adc29a801f00223aac1e38eaf07ea0ffc75640118042)) (q (ReplayFast.packedGroup 6 0x4c6f1800305a20b5c08682f90bd6027c23880391c0904360c3818b150e35da04fc089001e00140098e090c9a378c001856b27be0f1c6fe8d771a2648049ce4039811200140098de30006003c07482d105ae1b046bb80390316044417c873d27be0f443ef8dfd144a37ba044c0050026378c704800305a20b5c3678e030926063c35982f90ad602241e38d7703622a0420b8df881130014704800305a206442a788751c09004e6d9800f000a000c16b80131b8619342aa86b1008202240868d6d03160a5c0b586a1092636946f484d9068a027c6f2410d8d6215542f593df08e21b3c6af81b102d62a046b984151ae102260018dc3001e19343588041002604340c3818f150e04dc2f593df08e2186c6d44041808212540444137950e36941ad8601084e3792086cdc30d62004c00780030f560434659813702d236941ad833d039505a602382050d820f1c0418b4f150e14d49fe81a51a161bc209bc6b10aaa003c0018de9092604da086c00505a215ac2f583c708e211ba009c00f00060b5c00981690ad617ac23884a1021a370c2aa861b02d635941e38da082d700e40c58708821b004c0b485eb08e20b446c58003001e03a435486b11c0e37fc2a6816b057a1e1c3c087450fca203c5128c9d26be37c42658dfb0c4e557425485eb08e215ac001800f01d204440868039098235e42cc8523078e15dc1208b571b3d05ae35885eb08e215ac001800f01d20cf41b183611b5a0f1c6bc803902221cf43a087df1032327426593771bf62fec6fa416985a2362c001800f01d2001416b84511b0a05a43588ded00820eb46d387ad06c6356a0b4c2d71b0a0b446c58003001e03a40b48ded1bfe01041d68da70f5a1ec407287df10320af464e833d06be132c6d68c9926ee37d20b4c2d71b0a0b446c5800f0006186c333877f106a0cec3da87391bce36946968d6d011f30e41e3401385a2362c00182d704be21d46c2808f0d62004a047c003001e03a46f685571b4e062c3608d788027155433388350f6a1ce46f38d2d22ce35b2007c00500060b447d0816b04be15940b480131b8a003c02785eb07a211c46e48189049a37346c5808e8313372c28e8dce801f3e846e39167001d004e0b588750025022e01987450e56216a009c01305a23e42009c00305a23e840b4855502d6159412f8005074a004c045857f004e061c2d98bb900a2088428a900481170e941ea401380060b447d08495006605a42aa83ad0f5a08043d888190f66208438c816b04be1ac4044852b00264d8c04591671c8d022e20f808a8027000c1688fa102d21ac424a80330aaa0eb43d9882102d6159412f857f0b66188c0c4802705a23e84001849502d215541d681d5002508061688f8f05a23e8400181690d6212f490541d58d8205aa0b4c00505a205ac0b48875201905a61688fa10ab6000c00282d11ba605ac12f802722ce05a2047c0eb16a612acab5400f892a1ac40478d670f7e003a0b5c2d102d6075480f851d20310756168816b1f360b447d08003000a05ac10381d50d6208241008dca83ab1b3c7d090072002075480284150d0a2efa104c0050d9e189c20a86411779081e81290091ba64084100c6b309261a140a985272402121a0b5c2d11f4200140018201040e40348128dd3009e15ac126854f006605ac80e420785a23e842aa82010006081c7ff90071b8a013c2b5824d0d0a00cc0d9817c840f0b447d08003091a080410385550d6208246e88dc70c4e1a14027856b049a149c1ed8dcd1b1620b441780eb1a5a1f7c4078d6708b2148c2cc83c7095209042bb8b571b3108261688fa1000617ec1ee804f05a215ac1268f98840f402c8008dcb009e15ac12685fb202908061d283dc83ff12340a980330c5d072e6168d56813f0a5c2dd807b22fe4acc04f41c584b241e20c8cdd31bc636ac32687090cce43ac86d418d852e390a03ec28d067a01f41384189838a13ca009c7b310421edc3a387ad01ca062c73e8e49092a004a0bed00319be377a0b5c685036505a6804818b1c95022e14b808a826f237438480331b69042683790a70d624292078ce431b863fa47fc818b02a60422050c8e70671023e6b382971ba5023650c8a0d2af227d2045c6b10aaa233201ed05b0d0a4172007c00f0a5a0fc2009c55b01d2193467840119f863e3c4638fb2800b00448c7843101b200448c782590026090443a800500060b443118dc31b4236cc6d78d971b7e0cf42bb854f1aae1ffc3c04011802210c404940118ad2022a002c011000a024a008c011030e001416882d7007a487c70080f6807b004416b8be8802300142b48011007a022ea14809281130c2c641403d800a02240494011a43e004c12f82d105ae02b407b80ad00d617f43548498800b001400880770159004610282d70006013c8c78333066e096400292cf05a215a401e826b0022022c0c38471048200cc0a98b4900a6015435c92f501b20a1c21f8f3e8117061c10282d10ad2463c01e826b000a0044967847104b20cdc1998241000600cc2858153169210fc02a8f3e800b463c12c83370666090401e826b000a163c0278003006615a416882d7040a02240458187152606c412691fd0a160f6c23884a70bfa339c047900f2a220e141e780531691022e2c7804f0ad20814046824d23fa00441ed80d901160cb425385130cd2) (q (ReplayFast.packedGroup 6 0x247a1842902b21a245094009801201a47c9400987fe10a439a87c30f7a1cb43e480091a9104266d88fab1f5e3e3479e8fb11f4e3ea4a4782030c9a15e42aa83b481ef0304351409f80fa011c00192330162023c0ca808900fa000c10280470caa0aa491980b1011e16a404f83d481e303c449189e1062627d2078c92b1435027e03e8003040a011c32a80bd018204541e7809f27d208f4a4289e113ea0c4c50d409f805e01f410280470caa02fc05d81cf0382072408c83a3271648fc43f4089805e01f410280470caa040c05d80bd110a030405f81cf038207240358089013e459c2b280f70552204c13d838b01e23b3c084810d25ea043c8b188f10bc616fa087c509036a4c940f98fe6821b48fc67085bf028613348f24109805e01f402380bb017a221410286550206022404f856522ce03dc0e781c1102603c41c580bf04f60304252802f1946141c285916311e22e1c67040f183820e2c05d80c1022a01ac11e83b7094249dc2858a1108463ee204fc08f071d022603e808918ea023e01780f704cd0226017807d040a011c32a8103017602f444280c1017e073c0e0811522ce235c1e880f7047a0e14a428d6f1026274c8f5827b13da1a0c956407d9ede01f4044802f00d6342ca9b80f704c1022605f81c91ede02ec9c5827b057e23ea03ecf6f1a1614ec05f884d017a02ec0e081c9011201f477d8f011df23bfc31383ff2716023c230946911f5023e035897e80fb022c03e8b6c811715642a98ff480fb3dbc685853b0382022c04f807d00aa023c7a5407d80fa022a04fc0cf01e2027ca4b8f4681e300d406786270cbe02ec05f80bd01122134035809f04ca0efc7a2409f9a1614ec0e0808f88c2322447d408b9fea0a4c7df408984824df4a51407d819e3d3a029c559077500e613e8d5904f500be01c8cab0006334c62d802f186e157417689090ec20bf43a28cc326f6329c0748f1717d900be62d82ed026224440988c15005e334c2ae8bed197e01541a04039861a00e403e8053186d01f65f68cd3061a00bc1bd82d50292329c034c68902b20b9c4f2405399a61a24083837703a2070c186815f17da05441bc91df195d00e6017821f04c20524227401380662d22008c1512791003e4218434800b39040698fe68007014c43a8005000601a47e64003802200e4001800f002600cc24a855b19f901a6001800f002600e42aa80110d6207fa029c003002600e40078cdf002200e402986b1001e1934001804100d23f2a039c4951b4d01a6001800f0072014c2aa85eb08e2004c01980110d6204da029c0390006004c0078cdf000a3fd201ec40f092100e601c803d10ea3f3a01ec039007a3f3c001801302a600440028053031a03c2029c003001e03a400980330bd611c4087874110321cf407290e70ad6004400283c71fee15347f48f710c4e0a3419e85bd00fa0af42f48fdf0c9e139412b8fec807b00147fc40398006004c00780e9000a0b5c1d280392972054c8eb88d908a21b0473740398aae004c001800f01d2054c24591d680233f0c001800f002600e401e88b70c9a00cc07482d7002205a4829825f1d8e45e408881530e7e1c9c3b280528023000c0078013007a22dc04480390022025c01e8003001e004c45b803301d2097c0a980691e2d004601e800305a205f4008405385ca014a034d12f0e7e0b94393805380de01a4111805329de3d4201ec0030026003c0028073007a337c83a403d80e617ac23880390006004c019800f01d20014168855502a63c5c66f912f0c5e1cf439f874505ca1abc08487df0e4e20d49ef9359021a289401e81c517ae3d5c0698ec280e700e40018013001e001412f80730aaa0f442f58471006603a40a98f17011618bc39e80d30d5e1f7c82b809f20c101ce832815301a6022a01cc0051f8205ac12f8039030e000c0098033001e03a4101808f1cba011c0be81890bd60f44045847120ae033c087839700ae02a439e80730e2d06260078003181241420bec01302a6000a047c16b04be004c007800302fa054c604808f089a022a0bec16b0072061c0018013001e05f40678153181221d40568e5882fb000c00981530006003c0098039030e05ac12f800502fa06242b2855500660b5c0458ec70c5e1aa42cd80510a29022e01980e90bd60f44238810f01161cfc3c387271a7a01a4172805329de3b620c4d1671cc105f62aa803309d2124c35784150d9e18bc5698bbd00ce01ac4bb416b9f7e05a6009800f19be000a09bc1530c5d04360be906a8113337c82940398aaa003c0018013006600e42468708807300e42de808907b6155435783dd001e19340018013006603a410185eb08e245e408882e50e7a1d1441a9359038a0434401839b078a25ac9ef906a821b00cc07481110e8a20d4326917902a60f147ab8055044a269a044c8750111027e9ef8a2520bd022612f8089011f459c72c40898aaa000c01380128073000c00980390aaa000c0098033001e03a4044870902221abc39e874501ca1f7c41a8d570676027c1e2810d011e3e047c193df07a23dfc5128f7c821b398473193df07a2397c5128e5a813f39640478f7a8113123400140398aaa009a009c00f000a000c0098e091bc6193404480391b560cf46ab878701ca1f943da882d0e7237ac2f593df08e237f4512939d1bde0f447024039800a) (ReplayFast.packedGroup 6 0x16c08f808705a604b4001802d02e602f438789390c8a1154309822682e724349e040bd8006016c0438071005a0b4ca07873b06361152043c05b005a000c6a7811f025a4f0202dc05b010e2ee42f3408780b600b400185f301ea018638780bb036218b4038801b0d52061c322874d1272184c9d5827d00ba098c11c405b817600b40d8862d000601c4354818700b62e9402e89730a361cec084826305e62f6c21d405b817600b40d8862d000601c435481871a9e1cec02e402d80e200b402d8049008a011c05d82e300c2024c367862d00e24874767833923d60d1c354818723421f647b78bdb05fe0172030c02d00b6006402280bb23ee011c171804900e2024c6ce405b805a01c4032805b0176018428581a5017a0a9c3878071268e47ac4df85e7031a0624043895a817b016c05d80610a160194001830d005a01c490e807309d202ec8688f6f12b61cec2a288e91605018602d80bb00ca000c01680710d9e0184039c5c31146256a030c70f18360f3202ecefb1d5e2cdc7f4405b80ca01c405e402d80e2006c03981c90382073c0b9802d00b6080c0d6405b80fe069c58f858d00b61a32016c17300e601fc0e081c900e2006c01681a702320b4c347858d10860182016c32b000605cc039807f0382072400d80bb1d1a06b417b82c10a12142c016805d19b505ce03981c10392487402280470cae02ec0d682e30c5a142c4f8407380ca01c403980bd856209ba039c00301763a3417a819f0d9e01c400d80d901ea1d32038c0df00e6099436790e100e6099400481731b760a1495a80bf00e213a4284850b215e17ac2b18efb1fca05fc12987d080e70a1495a90e1017a0724052817300e2006c32a8fc701ce028c052818700e63abc0d3811b110a03e41b785cd08060c145b740739fd2156c0394285a1c202fc052801b0caa4d94162940e82e707bc93281ef01be0294035822701c64b34004801b0caa04640b9885523fa016413dc0bb0c5a3b3a000c0010b0d09de0fa934c84e3026416c426582ae4b3a12fc241061a0192085c2410216487c7f3425196c23a9a125d267087108b600d863f12e61cec4218e6b17b613720e5c4f10e4506de00a801f10c503ee75c84791fd903ae1ed90d7021100ae01581b6811f023c08a953f022a092c04780fb03960dfc1909223045a2854075844700d62d04a7194ac81d71e9441280eb0b2d08b608a92230f4a20945d684470bc24edc310860310c21d745e242018012038a0e5c06b0273045495441018cf6218207dc115278103ae2f086fc811f037c09c824b04a2023c08a943f022a0804218808f039608ac12f806b01f6016421894e3086e11ac6478ea71f463f0c7d98fbb1b6603ac00840fb822a10c404781cb0456097c1168437191e03ec080425f81f63eaa116c06b00b1072e21880bf055e2a1c12f40fb86fe03c2047c0bf022a07bc13292651a8e10c405293e1045608b40ff8ab10d72072c07d82df0bd6023c3384265817e05dc132822d018609c2132c0bf055e353430c861d02ee10c447582ac84030dfc1008d4d2ae6187430c8edf04ca05dc475843104bd09961bf8edf017e4f846a34201817e087c115822d04ca54140f78b1f08620802138c1ef163e1fc405d80fb0059099608a826506ca4f02132c11500d62a244ce8a570e16078c18883890f461e2c9968a8a84bf02fc6a682ad055d094608a88888497094412542598bbe48c2128c115098e27d2125cb9121962d0a114c6cd27810896132892104d1088e20e8bdb1cc900be0178290810f00bc0434213805e4f72079c02f01e505fe017817e841300bc1804207805e1d42101c02f072101860178060833b00bc0ce419f805e067a100c02f075503ee01780fa83ff00bc2c141f3805e15220efc02f066107660178ca283ab00bc33b4079805e01e20e8c02f10a1072e0178814838b00bc40341c3805e4aaa0dac02f0fd506560178880832300bc3aa418f805e1be20c6c02f0ca50626017851882fb00bc0ec416b82de0e020b4c02f03362c7c0d080788293296c0a4415f823e476a0a4c2d9138a1f020a1c1dd03be27cc08a8962826f486c07a91228263169c07a870f050904be01786f90a2e099a088c6130501043e38790f0821b062c35e82ea8213528c086810904aa09247a4410da946365c6df824b0213000ca6940f799f243e48fc40bb85c2000c16e409f8c264c3c097408984b647a203ec989130a17744b74069840a011c32a8119250101660f994ac801301f4004808f040a011c32a80bd018202fc05d80cf011201647e08fb91b663d8c859806919f23ed41eb87c70d463eda047c25b22cd01a67df90b300063e8c12a8047040a11141608635220232a433c83cf0d463ed42a88fb280b3016403e80470006081432a811505ba046408e943e80b3002403e8047017e02f40e080030716081432a808900d21114058825b0176221408182c100b237047fa8ff91fd6183475b406980d23eba044c1c917c20b0447d4069851a3d8202cc11500d61d9c2f088f88013022403e8205008e1954060811500060aa491980b10482023c04f83d101ee042402c80091e8a36e40348f9480b33f548dd8f4d00b23e82004c10f00121554086410f9b763e5c0348f4680130024086cfd31f3e3d2c214805985ce08a2004c5bb001236dc6d78d97085215e410180588013))))) (q (q (q (ReplayFast.packedGroup 6 0x1920fec449175507ee0a0929483b3123424386b31849071620c81fc837725644ab41af87f2472421941ad9c323fba0d2c41507fa3f720ceceaf1f563f946dd8fe90c1a3f820c8c231159a13f4572416786ce1674224848e828b11345de407d94da112403e40cd833a4f9c0dd82430ecd020601685fc80ef265c69c403b8ac642bc0a28081284a0f442b19277191e52040418077007621fc25b403b8ac60514647948101024b34066918f0b5221ac93b825b237a01240018077284a07640fb8083022a01ac04881670a2600748da842d0ba619cc4e18a030076275451085e10ee23ebc0d681a482cf158c0a28c8f2902020496680cd231e16a4435800302ce128461082dc82cf158c0a28c8f2902020496680cd231e16a4435825b00ee0124a1281d903ee49dc041847107a20b5424d82030d9e05240e984da819b020403b8049028a50940ec81f724ee020c238806b03f60f440b3849b019a12cc21881150322035c4e14191844e05d4ab840cd80ca2e941698f6f044e03320b3c081028a49dc041806b03f6059c5d286b7022a01ac5b28227142207149484167810210c41714145810201ac01685fd03de038c0049425259a06441e8801b1562051413a408183f602045cc812702ca000c0b28049015a310c86885ed16ca089c4b980f51edd02062b190af02ce0204056812d0176227c032918f01de2d920b3c1fb12e6020400d83d10ac603d431293f30a7e209c63e816681032e640d7808084071e3494c85328103080c2d4821b00062d3c4c080ad010200b48d78be7047a10fc7dc421b85c609745b242038b6225cc0fdc1fb00360f4402482791836003a0fdc3d10ac62d7ca8692210dd207ec3c78c8e83e707c497341cb81b240ea0e2d155293d06c693d823301f906b64ec831f063106964f78b6a833b0c0c8d589ce831b519c5014143937a177c053814313e60dac280928b0dae51dc65887a110661afc3428a08816b16c4143863e814f029c53c84bd14fd029e53f80b5014e312a05ac0b5133607d419a914e816b131c53f40a794fe29a408a893302820634186831d062628d452a927b0cf645d4a338c7b043e293c53a8c6b016a029a0c6c707022a24cc0f383890f4e1e740c683b90786067453a8bc114f9063638381151266079c1c487a5104a1e9c3fe81412316130c53b874b031a29f48c2844d09d2074ca8386310baa479a0c6c127028205940b09267233a0c340fa8a69034a2abc0c68cef14ed0636534830d031a1bbc0ce918a834b04544998141088618dc53a418da3da050444b84e9252a06340e9419d94fe1c1c08a893303ce0e243d3879d0ffa0ee41e18a75016e110c217842b0daa130c30183df09d229dc093919d033a13840e9419d82ca47b444b818d83e61c3c02883b10d8d062645084c309722eca0bfc64b09a105ee276925082db153c129803e827f3f9412a8dba8263045428d412f88620982043c06b010d044e8d093fa817b2cfc1254087805a02b2039c19f247d01c621e8bf480c345140b8405fa6a63c0202ece8b1d6e0a4c75340419ede1f6201dc9f7097e131c5ca402d80e601040d3850b023e00ec02e802d100a088c37e402d80e2036403986c50076010408f81a70a1614240169195273e101c37e405d80e6142c31c804080770104094811900e6069c285805d005a090403893c5271217ac98393471a9e08b401d40418082017401682e30436202c02f80730d8a01c490e80410a16017417185eb017618b4767802d0432142427480610cae19d2030c06111e24b2c209406194da178c68e405f80be00b402e82e3043601c402080730a16142406c86c90d3204fc33a405f80e2010406c807100be4874039850b00ba0b8c2f580bb0c5a3b3c0c392d90d920714533834d1836302c078840a808301cc02e802d0e1e02ec03086c3008206340978b1c808300b402e82e3043601cc28585eb017618b402f801b243a1aa4308853f1d9e1924161804101e207b40e540419f4a3ec40208ea480e71b3c039807101b101ce3878edd0501017e02f802d00361b3c76e807304360f640bd90b9045e0acc21686cb0e1e4e42039c05d005a017c76e858d25ae1b3c03882e305b604648fb86cb0e1e036202fc0730a16142402e802d00e21aa421b811312e6017c9a385c1289e0b8ca9c93c502d9017e039843700e200b4089897300ba006c90e808705c6017c0d3811f0d8a4b84486929327ce0d2a02fc2e305b61a3c094819d031a0ad4159805f04560b32043c073086e01c4016811312e6142c35481870bd6021c10d80bd16b64e4415941138e1e04da05ece651fae3ee47e38fe71c720a5c34e4087808e306c1ec8b4f05424d1c15940738a122f6c915835680c304c42f3405d80ba000c0308d4f010e06c428580bd0059018603880d901ea17cc02e8003010e018202ec113010e02ec016832900e20174024817f00e60d1a02ec071005a021c0018189034a142c06c9347017618b428483290d52061c02e865d14da23bca7e8bdb07ee15044ad41a580e203643674189810e02ec016832900e211c40bf8ca5010e09ea0bfc04921a215144ad4113822600b41438071054d044e387802d0036179c08986c882e7189c01b82c8810f021c137802d068e0b5c6a780bd866e4f02043c08700e2024a043c12d1a7d00b60328087005a016e07a8ba4805b) (ReplayFast.packedGroup 6 0x16c4035891f10fa2bb42d285ab01c627fc2218aaf14061bf427480f500621c3c0864031884a00c4990410d8b56169436340e38b62280c0c694e3067246e4391406980d2010c3208007183e4ada034cc1f01be04341ed856b0bd608149668115008619040038bbb141208f4912806900ca06b4071826725f606842c583e9029d043660f826907262b42021c11d021a03d460f8043019e001c08980d0823b043402180cf000e03d4089811d015a260444f802d00fe114c67388c907b601b409fc003044901b611d806c823b043408980f5201e010c067801b000e047469f818900961bf46308141234254742878b4d08ce1d3208ec043021a044c07a8007023a010c09f80cf15d6001a09fd00f00364a0c8d093ef271a125c3a689b4823b033c48980d0822703d400d85670c26191438792530bfe129c15195110382062450183b3019a218a086c0430bfa00b405380cf0bfa00b40568007256e25cc39d81af012a0f445a2410b940e27fc19789f28087010c06c81018ace17f406f81c7215d010e035804312ea130c4b7942127c9010e035810112ee159c25385ff08a6339c2e085c701ea188c021806b127a006c003900f02124a2410f80c912ea1a444b683870f3e456426191e112de06ec1d9815d245a15ec0e0828b023a20ec501410180d624f407a810912721f2a07ec21900c901369e2804c81ef073c63740e58b4a2bd203dcc4513be138a037c01b001d006600c8015066e0ca40a6406d821224fa025c7e31465010e589806b129500c634f8c4c803f25cc003401181fa30d2006c87711d9001e7f480071d5e12340088efb0aba00c47e38043009636ec472821d02a6009c6c68c0923ae061c7cb800d01de0e7c00a801f1a762432025c0311f8e001c7578011115e3bea021c00700220b8a018cdbb1f72001c75780111df612340a980131fca00ec0868e388027054c246816c8023004c0088fc680273ee40038eaf00263d1c0018fab02aa1a240ec8fe30006001c9ef8203033900460038eaf1b7600cc0018fab02aa1a24246855b186a20f490580110f6e0034396806d1f721ac40c5810b1c71004e6dd80071d5e000c7d581550d12123402a82491f7200c43c98835064a149c1b480128063001c757803300063eac0aa872b00d9001e6dd80e51fca010c018856b05ae3eac09f81591fd2001c7f3804b05aa3ee47cb86b10c9a15b441a872b00de033c063807a81cb010c018856b05ae012c01d807b876e3fa40038fe71f721ac402182d51b763eac0ac8031093a1b3c498890105062682018c0071fce3fa42aa8dbb00863f1c7828c350f66208416b8fab0d124d6407b400780863fa401882d71f561a24797824104b63d1c6dd815905aa3e5c17383230f221e4c072872b000e14ba018cfe900863ee42b485d51fca153c34282d500063e5c7d5864d020238e477782411b760f740ac803107e64f141118fe317523f5c64f8485051e438c03d81d70e3620bc3dc852900de203c1f285230a3e3bda080c0c700d6117c1ee404380863f9408086851fd104060c78191278a3f8c2ea8043108a044c77d8fe50aa632f47f48101184636ea080c75f0eb6208440790dd0a46167c35686ab020106460218fe51fd21a147f3884502263bec7dc92bd0d622a44108418f82263f1c77d8043108a3402089cf051b76010c7f28efb1fd21a142428fe3278a3f9c2698fb90a560644358856c8087010c7f0811308ea11cc0e18fc68227010c7f08efb02263eac7f4864b031d070e9c48fe28227010c77d8113048209746808fc707a20b4c62b41139f723bec0898fe31fd2010c7f0864b1b760644844805b1fcd064677d855d006a20d441b87b50ec630d410b8fc7278a4af20c7c1911b75044e02181131fd23f1c7f08efb1b7630d43d988212a1e3ee2089c0431fc23bec08980f51fd2192c6dd803503223eac0c7821d1fd213a410a86a9009906462ae868926ba1cba0c7c25d233d044e7f48efb1fce15640218fe10d5e044c41a85f88227010c7f08efb1fce1abc6dd88db1f561f941e88fd1144a0b4c7cb4043831e010c77d8fe9032236ec01a8fe31fce12140898fc6831f010c0c780f9009a00b40c88093022a037c0ab940a831f063c0c8c49b0e61063e07a80431fc63bec7e38483031e3404120919e831f3bec6cd8d008087063c0c881c31fd23bec7d5801b278a3f1c0218f050ac234040e689e9250a366c32489030b0230ba0e1d3c50125064608a948d01bd063e9c48efb1f8e010c7828fe71fd2044e68d87b70ec6447c7dc41018ae215cc86a40fd8f6e1cb41a140f785aa3e5a066c01b10ee5442026c0cd16d2024c16b8567094e006c22985fd10de339c29f80f509be013407b8df32512403ca518113032224744a040f78bfa03d41ed404d8bfa03d41ed8b690036024c2b384a710de114c69f939305ae0134984811d17c615ec07b40cd96d20ac204bc09704e1018e03594c301fa4f4ca0b8115005a018c0e8817b0202045403580cd11f103f607e818f01b2018c10d83dc831f03f403586c50c8a3eac60f861301a103f607a80d9003a1b14361818f0ac2163c00d81d101b2045427694c300c61dec954886103be03f40e1875d0b8a4f0437e8dd7045a16248fe422d87aa2fe42568359206e55e45b9422b8946308405d422380ca0fe42538287043717ac0ed420384b6)) (q (ReplayFast.packedGroup 6 0xce208dc01b034231f40a581b502d1044e0d092a2821b01ac15340fd823e2182076c3d500760f6a070c97301c1038e0768d9313f5019e03380d701da212a033c94f054a527c36884eb00ce1f4a070c0d701da279c42540418a3a001a00cd19d2ab207b48ce81a902ca54740f68161003202e4933801701c220ec08a8049012644fc071802d0a1a03f463f804081fb4b44660927481c7547402485070455038600d81b681bb05e40fd40d587d61432065c6cf09ca107458b409f8b62027a05cc00301f9022600180648047159404440218042008a059c0330365024608a84310671010e553804301222b1c5748a3701662b9c0358945019602de06a89a5037206643fb40b381222ba40218a37154e0dac8bd8ad081232a9c0218a37012213fc5684091816602445738043146e02dc5cb880903962b1205bc09115ce010c51b8115016e200442e8441135a00c456c40b78f5233ac3a98ac481672af40488ae7008628dc553854315a102460358945008628dc5538ad1089213fc4048ac501222b8c64b89b10166131456e40b38d36141442b409180d625145688449154e010c51b84ff012a05bc0488b550a06220c3a486d3016602dc3f684d715b20f7ca884091808628dc0b784cb00d625145688449154e13fc4048ac5012a1c3c0f0835f157a325c44889b115660dcc09a83750e6e2ab405b86151a562b6483c8ab48087010c5628aa7012225140168ae906ce0372048c043158a2a9c05c802d15d20d9c85692488087010c568809115ce111c55388b1115a1aa42f285fd01c20d8455e8891156646bc19a8003061a26c40f281350b4202d436c86d70c0e18143fc87fb11161e2c41282ef0c620a246a240e195a213f40488ae7154e038496f894481c32a9c56885e50d5201ac9584091812255b206ec86515a1032e05c894508922b4205cc06b15ce111c56840b58dfe51aa048d2a500d625140168ae915a2112418688931589010e0168ae8806303041e1925b0c6e0f5464780da805f00c45038043141600bc0a18043141600bc4f980b5019602e4135802f13e6010c5058031140e4bfc68392490f42247c508877303de030406e8091137a177c14c40cb8086282c0188a07021a00bc4f98043141602d40218a0b09f2280427480cb012224c2065c02f13e64bfc3d08773017209ac14c89bc8173010c505887d0172032c0f780e109d2109427c8179140206ac09583e101b9038606581ef022602e401789f30062281c45a80e113fd032e01789f30086282c0188a07123e032c05a8d06819702e40218a0b09f228042748930817300c450380431416043401781eb13e600c450380b913fe284430480e31c4902e6048802f03d627cc0218a0b0062281c91589d1137a0d9c3b8870113d61e84419931125a22812017c9bd0086282c0188a07005e247c68480a70bbe02e44f583610d264854274842502f24bbc45f8a00817302e44e889bd0086282c0188a07005e247c68480a710fa047413980cb09d213e40f991b31402227c08d40cb937a010c5058031140e00bc48f8d09014e0534a8c82b9017227440f881e91a6a177c8c2909104b21fe436b86090f1622440cb89ff14122774065868718e204cc375414d823a02e44e889bd0086282c0188a07005e247c0f48d35084a4ddc12c8609086e27fa08ec9bd0086282c0188a07005e247c68480a70bbe4b4421290912af6219c4d440b9937a010c5058031140e00bc48f8d350bbe182c2eb8d252ac209ac4f592d1084900be0218a0b0062281c4de81f7005e04740a6957b014d00be865815d1352010c5058031140e26f44e890ef1a4a208c4f59159005e27fc05c8cf711222772017c14f014e05744de8043141600c450389d11a4a27ac0bb8213029e029c0ae89bd0086282c0188a0713a234944f581771352097c0fb85df0bfa411c01780031e5105760fb811c829f07dc0218a0b0062281c4de811d029b0dac0f085010bbe096436b9262823b00c49328a108227010c5058031140e04362ef89bc8217080406f40e38086282c05ac3671379010e4de8031140e010c4f9870b03d602d448f8d35005a029c1b28ceb10b2025492687a7037205ac2748a030dfa1d3c502819308ba226205aca09137a00c4503804313e61c2c01680a706ca33ac3d387fd0986280450180b51422042c69085d505e2281205ac0b50eba4f4ca0b40b581821d74a7183c324b61bbc5bd8617182e095c1ea404380864fe44d4404381c600b43a98043137a02d405680030fc1038e1208064816b029c48f89bd015a3e22021c043012500c608980b5021a1bf450180f501c626a43898327023a2774018814d21e227fa0a6ca090e0a01ac48f81e9016a110c29087f522b2539c17489d0821b038c4d480b50e2601ac48f81e9021a27fc2218113064e282450186fd13ba1c1408e80310a421fd48ac94e72436274208ec71300a2010c1d983b10d9e09341e485468227038c032410d8c7a010c1e983c31405038ea0180b593e61c3405a830d0dfa2bb450488f9140619fc0c692d527c631a493d89ff140a27ac4e8821f0d2a1b6a05ac9f324461e9c3fe870d01c601ac48f81e714061bf405a80310a422bacaba83c300860f4a018c87d09d2109422e83c900620ec424f40b58dfa280c07180070e1e01ac57586130c7a4b1ca3394e3016a08dc10440e393e6) (ReplayFast.packedGroup 6 0x25e0a4829f12ba0c54676409380da1902000c153091a1a2429388350e8a1cac00040798bfa01b6049806d0c26556c07a86450e1e129c1e9406d812e03d400a809d014203d480780970036005403293d304d20f7413385ff009e01b467c80790cdd02860c0809701ea0054309809da3f2250a04bc3c3012701ac04980d1000d024e00a80f5183d01662b3801507f201644b994171cd6048457840778c3e5352033c0031f5d00e69669095040d007e0018023071a0e2c99e8c010dba06f40e0803905aa0d4c00f80c701b2201403b401f84fa2134049801e8073000c1c581c1037a0e3436e802318024cf400d80bb00720d541638067012e001a033c5650a6620e41b840398176008c001838d0dbe0e2c0df8309180200e40118003071a1b7c1c581bf061202ec9bc933d235e53ec9a58067059e17dc0568805096a270a033c02300060e3436f838b037e0c2405d809d04324cf48d7934b004a2fc406c88050036019a04ec5650f9e2c6405840978b96174457740938c2e39aa046c8f718d502064d18153052901de39d80068017002c04e404d809a2a2409c8985001a01dc040809280ef2f440268a89027226140068bd324ae325c5c783650e0e4c143d387fd00ee04e44c2804d15120774040852080ef13fc025404d809a01dc09c898503d20dfc3548b8f009602045e980b510023a3c006407780ee2e3a040c13903fa261203bd1af17a20cd4619404d805a2f4a00ac05b009a000c00a887307050056046804d00b60054016806d00d616c400380030ace4e4c511826c80db159c9c9922a802b000c02d804d07060134194805b009a023400a85b1094e000c03580ad0ace4e4c00383db19f210dc04b4015811a000c02d8567009a0a1c38783b7002a0e0c140813728ad016e01480d880b325cc1e181ae809b001c02d805900ee01b40468567005224fc016804d094e17fca8882a3039207044c081a880b301640754077810201b6014808d015a01642b38003014201b403b409784c6089a036c6130c22089c0368a0f04c501de014808d0006159c05680a1012e4a2432281090e1e14f403b8e3081432cd439d40978f96016604b808d1272288c2538437011a159c113939300b1025e014808d07f22a8202cc00304c5012e003809700b201ac088804a812f001c3158a6c80b3001c04b86e1175a29b402c81152a1a00bc1e18ba6812f1bf4035800700961b7c96d81888127140405b40919d9626bc0988006807b000c07a803d003602441e8800701260ecc1138613161602f4631409381220f4400180f5007a024a048c06b012202b400180f5007a2ee402885150195024e3be82288123024400180f5007a001c11390f124a6270a048c00301ea00f43e2815b00d6073c08f801901560214a888087844e001a01ec5b100d6353c7b7803d07c62ec430a8d0505d2021c1a4809109ea0aac077937302fa07b490640919ede353c01e801b01220392043cf6f1a9e00f45d883e30c2a01ac32190b5015900f67b78d4f0b6201ac30785d1010e025c04985ed000e190c06487130b92263402e80ad21a21a440c390b5033e01240b38f8f1f663ef4074803c812f025c30786430e26353c7b780870ba214ec2d8806b001e227c8689339009223c40289485175e068c1f64097856e353a049cd4f1ede020c035809301fe02b2049d0ed03824a8c3078f6f0b621df407b80a0812315041f18bb121da07243c6408d8052024a021d04d008501ee5878ae080c7111c6354029805201ac08083dc805300a40358431174900ae11388c300e100a65b4802900c61632014c07b16d2007408a80650b5205ec014825b047e00b406f815713be0b8a014c0df00ca2da400e807b2986163c08a806b2282055c01d8171005a04bc01489df017200aa03dc06b174a01ac03d86df184e506c267808d0296036c46b80ec811b2da408a8309060e096c0e382c1005a037ca0582e280f72da400e85610362071c08a886080c3018406f4029822a01ac0489485047a03c4046400d9662504c07c800d005a00a487b89c7001a04544a882d900f614145958b130e76025c0b78247286a041c0b28277061a035c582407b85b200a487b89c7022a254405680971c7900a6006802d01c1003687b89c716660034274850109f213bc16c8b2101ba2caa006d0f7138e050408a801b00f6038c1869355164203cc58280292492340c006863681c70b6459980e3160a03cc07cd355164103ce87b89c703ea4d5c87b8335138d01ee87b89c700f60c3406b8335160901ee87b807b138d038e28080d681c3508c16c40d781ae2c9c25f89c7022a1cec55740d780362cc49b384c3022a05045908aaf1a060f0c0928636812f025c04a8b1280ff28a433189c880f7047c0f6816280f314ec49a4067938615f49e0400f825a03f4022801b034e068403380f900f2028c04281b509ce12bc007801e80f3006c086406780ce006c0cd8045023201e4051843115621ebc0ea40798036043400182a7023e069c03f80850106044c92d886080cf011408f801b034e01ec08d81a10336047c1998327000603f402282d30036069c15380ed04de05a403c907900fe021404180f324b603844b980670076035c071411b8036028c086c16901d901ee03d86dd240903f608692fd01f9044e37e93c101ae1b4427b87e281fb03f408d8113023e))) (q (q (ReplayFast.packedGroup 6 0x3ebc7fa868b02ca3adc6e0815100d200e42258a2880033adc6e08faf00ae00047808d19180900060b28eb71b823ebc0a88001004700f40174001802e011c7fa8dc11f5e000412480228003005c0238ff51b82015c75b85870e4a1c64000912d0047008c7a54001802e370402b8eb70b0e1ca48798007009e0ee40b28faf02a212ac7f58ff9091a000478b837d0a02039c7f88a1104ae01ba023ceb71b823ebc0a8803304aa2ffc7fc403d9f9a00f478080471d6e01cc0508071165d01ce78094d11ff101c6050818700d5011e7fc8fcd007a3c0461a87b70ec61cbc7d7806d082500f67e684130b5e011c04b4017812600f400b406d801e01aa004c07b001202ba00ec01d000e2dfc00480bc80b702fc00482268033048c00c400d816a0032028c06d187d006e00d806a801b0514006403588d6168c05d402580da016a010c035000d006e0168078802f223c04940098196027400b800902ca008400d80508043005c00492672352029c03680170012499ca8880210a2a01ac20e818880431f1400c830f01aa01ca00dc0170012499c05391a8802f024c44785b1002e0ce400d80511935006e2d8888f002e0ce4a3388610b6201b41e88017111e0ce48d4809f018a184c1d980b905821df4060401780da21a2004c111001201c4929886080130024309802101610026088871300e2006c042870f0dba01b43098007002e009406280b92a220f0c88b83eb0012074c2898e6120e21064501401b80e2184c00d8017004a275c05c401b8c26008400d40858c260084a7e80451592046404340718c2601c404280b7014f0f44049408580e2048c09e809280e304443878123023e184c0108085014e53f40384085823e14540428512814f184c01081110e1e047c036841d014e033438986df25b6001c0678fbc819b047c11088ab010b02141f580cc819f047c00481270306012c2348304811b00b4035405f80be3f32004c00901190326004827880fb002403e401b80362c7a063c009018d030e00d866a8183006c51840bf80121cea05ec0090cb102e600d8b0a816f006c59f40b580122642058c01b195902be00480d0815b002432340a980120b2a052c00912e5028e004851a813700245a7409780124b2a048c00921a1023e00d8862810f002493540858036045a03dc009256d01de00490e880e7006c09d4071801202a2035c00901590196004892480c700244a94061801224a202cc009130d00e600489268063002449b402b801225a200ec00912c500364bb8009801207bc0304009801210c4018802b01d601aca9b8009022a019406f803b0056000c19c8015000e0f8c7b7800d00e2007415f8062803b00ac96694250012019406f80152afa02ec02281490072007436780c100b101c60048015000e3f047d9841117a900ae966801b022a002403280030672037c14e807305e608d403891c52a321e34061802b00764dcc65691d50a220c14047402b80120454032833900e60bcc03892cd069e000c0188d2900ca001c0358075086e00aa038c009022a019419c8073046a000c01880df00ee01c469492e5007101de004811500ca0ce403982fb000600c406f8015000e01ac38a8149019e34a47b7803b001a111c5ea4073817e4b34a128009022a019419c80df17ca4f82038c06b2a6e49845d8956280c3002400a8061000d01960fb8009002a042c03980868063001c0358091088e01ac0038115252200c456540298c4e0712004c00900ca045401483c3000e01ac2238a2080cb01ec0358009267a001c5be8705022a28445c481e3016e089c06f8065008e083405780710056021404d83ff205100a606f8065008e00a499e800700ee07bc54380af010a2d7c11380b71ce5019606f806500f6025c5af8c8f07a9019604b811507862184032826908e2025c1e1802900124cf40328241022a01ac1e880a3016a34340a340a38052263c0044097801200a499e80b7012e076c1e8898e812f03b406f407b83de01de0148009000e01ac085926503f10186a1292cd0216065411340098012045499e806103de00b403b802f00f2042c48d4077822a01840168065267a006c017807717d20294051866f0dce50742ce807a80ef07bc094811917e501860308077012e51240328c27003a4cf400d8009022a02dc0178c6b1b66054406f8ea729fa02c204bc061005247aa03bd33d0012045447c406180c236cc004811502b200ba030d33d000e01ac0158065267a0524004811500c2025c3778171073a01dc15f884d06a1018699e81490dd21a9435380608073001c03581848013037c05c81150072280c0148205007603b406483cb078600240ff933d000e0454035802b205e339201cc06504d202e42b180df000e00d4a179425022a0f4450184b718fa1b9c37789bb007207bc6478c3b0ba502e60148065017a034c12d8fa500ca090479e8faf017236c2069cfa500ca09041078ef0817b3254035800d00ca4cf40038241017a042c7d1836b06ce07bc53740cf9762172c44a4073818244e202cc07302e100d60148058801700d4069800b0681032e036810e819322cc00340bd9f4a3eb47d78db1131e05ca05cc007019e1c8205bc175000d026e1b2809b053502d608a953300d60034223800681632c7c656943e815705641ae405980da0162050c55f004d0276036925321e1) (ReplayFast.packedGroup 5 0x24010401f8012007c010c0791a9d007e004807900560084004801e8057041c001823c803f000400f8099005d00860108d4f000638bc0aa80010012390c34480288043002403c401f80c2177c010401d943a177c0154009804a00b4035801f005e353c016806b003e001c00194fb003a00b40358e69063e002200fc00b08250036016800d000d005600a85e1005d005e00b801e8057005c0264029802e01fa013c0170209003600b800c8047005c13f4021802e019200ac0171455003e00180228017002c01080008017005c2ea800f004e0054015854d0016390c5a280071a4e00a412b8e3b08ee013424e8e0d01663592015c46d004f005c00785d52712158c0038419007635947068d2702a6095c71d8479004e38742ac8e43007e014c12091e91c4d009e9c48e0d1aca00cc1e880031c6a38bc0bf8e42801f003c003841507fe03247ec400f8016003a00ac017000e029401580270056001c0118049002a000403680bb00620ec40648017086e082c490813f0212028a018c01701761aa400380490a8a01f401887bb006a040c061403184a21ac407d402b802e001c035802d0019009e011801509c9008e00b8007183e01ea009c017011a0412007ce3d082a001a005c419000d00164d98ea6800337040058001000a004c7fa82d7265100160058067001600040638fc11ff20014186807700c6047c9a5803106ca00aa005c00f1c82008c0098f0101163d647fa802719a21d84399800b000d009e6a7800f8046004c7ac8001004e017c00781da804f0004011801300da01a2011c0131eb20004011806d04d2010a011ce4100463fc420b8006804700f40008ff900263fd4342849d1a4e001412b8feb08ee0162009c013007a00042b19225000e3fc420b81a501923902009c0131f9a00040118471004e031c780803700723eba01bc00100da009a007c00f008a031c9978f6e804f004c7e68037004611c41d487b70ec639040138faf00063c047fc82eb1f81009e0098fcd004611c40138f010073093c1d7402780263f3401b802308e20ea43d988211ff200042ad868926b20b547cf402380263f3402584891ff1004e0008563244a01047f840018002000c7808013190a3fe47e68dc11d6e534401e80231c82020439c87b70e8e53441d0809529fd008e00080231fea000c7808dc11d6e004c7e68ff9115e09147a585db02a6009c60481871f3e4c6c07740239d6e004c7e680231e02370424588c08047000c00040138002000c7fc8f011b823adc01180131fe9008e75b8dc102a6005c0008d190ac637041dd899f1e9500060b28eb71b823ebc0a8802300023f4c1e88017000e)) (q (ReplayFast.packedGroup 3 0x8f401485650b52005c05d803b290a007425194070b0a002421f890702ee026c94c400b801600946a7400b801e02242b2801f00165084a8a800f0006004200fc00302ca002a008c08904b60044005815f02ca049c00f8021091202a2010cfc3052e0094000401f945a3ecc0288e20802338cc7218e2f1aca0044713400b80120084005800300f2000460f80268017002403c80010042000c013801f001600bc7348017063e008a00fc0210112002400f824104b6000c03c802b005a0b547328075100900b60008e69145a00b46b282971b6500b60048159015600a402a86891e9900ae75c8d7d1d523a940088e908043) (q (ReplayFast.packedGroup 2 0x54c00a4013800200440048293000a0052008c003004a353c0358011000600946a78f6f010607b400c808e8023000c08f800f0022006c1314011823e02b4005400f8006353c0568f6e8007000c063800a8007007c0078003004a026c739400f804a002c000800f2956004a007c001061a002c04481650012) (ReplayFast.packedGroup 1 0x1c02d8011001201e4001800b1ede0244022805d0022000400685e5005e00140a982931b1d0036009800d001d004e00080110012000c02e80131b1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29793 : (runProg 6 (evenMask 217) (s29793,get4 s29793 0) p29793).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h48 h68 h86 h88 h90 h94 h100 h102 h104 h108 h112 h122 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s29793 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R (R Z7581 u94 94) u104 104),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5022 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1928,(R Z6008 u68 68),Z1928,Z1928⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6878 u68 68),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z225 65),Z4100,(R Z7752 u104 104),(R u65 Z225 65)⟩,⟨(R Z1074 u86 86),(R Z5164 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2146,Z6248,Z2146,Z2146⟩,⟨Z3082,Z7031,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z450 65),Z4530,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,(R Z5365 u86 86),Z1382,Z1382⟩,⟨(R u48 Z2364 48),Z6478,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3268 63),(R (R Z7213 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4883,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1627 u24 24),(R Z5718 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2624 113),(R (R Z6737 u68 68) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3555,(R Z7440 u94 94),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3823,Z7628,(R u65 Z25 65)⟩,⟨Z922,Z5044,Z922,Z922⟩,⟨Z1944,Z6068,Z1944,Z1944⟩,⟨Z2855,(R Z6910 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z273,(R Z4190 u86 86),(R (R Z7832 u104 104) u122 122),Z273⟩,⟨Z1142,(R Z5201 u86 86),Z1142,Z1142⟩,⟨(R (R Z2185 u108 108) u122 122),Z6326,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3163 127),Z7079,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z498,Z4744,Z498,Z498⟩,⟨Z1414,(R Z5400 u86 86),Z1414,Z1414⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6572,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3326,Z7268,Z3326,Z3326⟩⟩,⟨⟨Z708,Z4920,Z708,Z708⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5790 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2672 u36 36),(R (R (R Z6779 u24 24) u68 68) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3615,(R (R (R Z7500 u24 24) u88 88) u122 122),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R Z7667 u104 104),(R u1 Z44 1)⟩,⟨Z970,(R Z5080 u86 86),Z970,Z970⟩,⟨(R u48 Z2038 48),(R Z6128 u94 94),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z6957 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4286 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1264 90),(R Z5259 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2252 44),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3203,Z7104,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z545 79),Z4778,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1464,(R Z5474 u102 102),Z1464,Z1464⟩,⟨(R u113 Z2534 113),(R Z6648 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3415,(R (R Z7310 u24 24) u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z744 79),(R Z4945 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1789 u36 36),Z5817,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2727 113),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3649,(R (R (R Z7520 u24 24) u88 88) u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3998,(R (R Z7714 u94 94) u104 104),(R u65 Z129 65)⟩,⟨(R (R Z1017 u68 68) u88 88),Z5131,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2113,Z6184,Z2113,Z2113⟩,⟨(R Z2987 u26 26),(R Z6988 u94 94),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4362 u124 124),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5301 u124 124),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2343,Z6426,Z2343,Z2343⟩,⟨(R u127 Z3250 127),(R Z7177 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4848,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1509,(R Z5654 u102 102),Z1509,Z1509⟩,⟨(R u113 Z2568 113),(R Z6714 u68 68),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3495,(R (R Z7399 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4984,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1873,(R Z5954 u68 68),Z1873,Z1873⟩,⟨Z2769,(R (R Z6835 u68 68) u94 94),Z2769,Z2769⟩,⟨Z3699,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3773,(R Z7586 u94 94),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5027 u102 102) u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1932,(R (R Z6026 u68 68) u122 122),Z1932,Z1932⟩,⟨(R u63 Z2814 63),(R (R Z6883 u68 68) u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4118,Z7764,(R u65 Z237 65)⟩,⟨Z1083,Z5175,Z1083,Z1083⟩,⟨(R u44 Z2150 44),(R Z6268 u104 104),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u44 Z3087 44),(R Z7036 u122 122),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4618 u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1392,(R Z5372 u86 86),Z1392,Z1392⟩,⟨Z2384,(R Z6504 u94 94),Z2384,Z2384⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7223,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z685,Z4888,Z685,Z685⟩,⟨(R Z1631 u24 24),Z5729,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2635 113),(R Z6746 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3572,Z7484,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3831,(R Z7635 u94 94),(R u65 Z30 65)⟩,⟨Z941,(R Z5054 u124 124),Z941,Z941⟩,⟨Z1978,Z6090,Z1978,Z1978⟩,⟨Z2873,(R (R Z6932 u24 24) u88 88),Z2873,Z2873⟩⟩,⟨⟨(R Z295 u102 102),Z4210,(R Z7852 u122 122),(R Z295 u102 102)⟩,⟨(R Z1154 u24 24),(R Z5207 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2189,(R (R Z6352 u24 24) u88 88),Z2189,Z2189⟩,⟨Z3177,(R (R Z7085 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u90 Z502 90),Z4750,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1422 90),(R (R Z5406 u86 86) u124 124),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2514 49),Z6588,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3355,(R Z7276 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R Z718 u94 94),(R Z4928 u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1734 u36 36),(R Z5797 u102 102),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u100 Z2683 100),(R Z6789 u68 68),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3619,(R (R Z7504 u24 24) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3877,(R (R Z7672 u104 104) u122 122),(R u65 Z68 65)⟩,⟨Z978,(R Z5085 u86 86),Z978,Z978⟩,⟨(R u48 Z2045 48),Z6140,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2912,(R Z6964 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4306 u86 86) u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1271 90),(R Z5277 u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R (R Z6388 u24 24) u88 88),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R (R Z3225 u94 94) u122 122),(R (R Z7121 u94 94) u104 104),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4788 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,Z5587,Z1490,Z1490⟩,⟨(R u113 Z2540 113),Z6662,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3451,(R (R Z7317 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4950 u86 86) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1799 100),(R Z5835 u124 124),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2738 113),(R Z6809 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3665,(R (R Z7527 u24 24) u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4038,(R Z7719 u94 94),(R Z163 u36 36)⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z5139 u102 102),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2131,Z6198,Z2131,Z2131⟩,⟨(R Z2991 u26 26),Z6997,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4434 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1355,(R Z5312 u124 124),Z1355,Z1355⟩,⟨Z2348,Z6442,Z2348,Z2348⟩,⟨(R u127 Z3254 127),(R (R Z7188 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R Z4857 u124 124),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1516,Z5660,Z1516,Z1516⟩,⟨(R u113 Z2574 113),(R Z6719 u68 68),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3517,(R (R Z7403 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4991,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1911,(R Z5968 u68 68),Z1911,Z1911⟩,⟨Z2775,(R Z6844 u68 68),Z2775,Z2775⟩,⟨Z3725,(R (R (R (R Z7551 u24 24) u88 88) u104 104) u122 122),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3797,(R Z7605 u104 104),(R u1 Z15 1)⟩,⟨(R Z886 u26 26),Z5033,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1936,Z6040,Z1936,Z1936⟩,⟨(R u127 Z2837 127),Z6891,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z247,Z4138,(R Z7768 u122 122),Z247⟩,⟨Z1093,Z5186,Z1093,Z1093⟩,⟨Z2154,(R Z6292 u122 122),Z2154,Z2154⟩,⟨(R u63 Z3127 63),(R (R Z7054 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4682,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1400,(R (R Z5385 u86 86) u102 102),Z1400,Z1400⟩,⟨(R Z2397 u112 112),(R (R Z6532 u94 94) u122 122),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3294 127),(R Z7244 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z691,Z4902,Z691,Z691⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5736 u124 124),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2652,(R (R Z6757 u68 68) u104 104),Z2652,Z2652⟩,⟨Z3581,(R (R Z7491 u24 24) u88 88),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3845,(R (R Z7642 u94 94) u122 122),(R u1 Z36 1)⟩,⟨Z951,Z5061,Z951,Z951⟩,⟨Z2016,Z6108,Z2016,Z2016⟩,⟨(R Z2882 u24 24),(R (R (R Z6948 u24 24) u88 88) u94 94),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4247 u124 124),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1177 u88 88),(R Z5238 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2236 u108 108),(R (R (R Z6360 u24 24) u88 88) u94 94),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3195,(R (R Z7089 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z507,Z4757,Z507,Z507⟩,⟨Z1428,(R (R Z5415 u86 86) u124 124),Z1428,Z1428⟩,⟨(R u49 Z2524 49),(R Z6600 u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3376,Z7288,Z3376,Z3376⟩⟩,⟨⟨(R Z722 u94 94),(R Z4935 u124 124),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u100 Z1752 100),(R Z5802 u102 102),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u100 Z2692 100),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3635,(R (R (R Z7511 u24 24) u88 88) u122 122),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3882,(R (R Z7690 u94 94) u104 104),(R Z87 u68 68)⟩,⟨Z985,Z5115,Z985,Z985⟩,⟨Z2083,Z6164,Z2083,Z2083⟩,⟨(R u113 Z2952 113),(R Z6975 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z364,Z4318,Z364,Z364⟩,⟨(R u90 Z1316 90),(R (R Z5283 u102 102) u124 124),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2304,(R (R Z6396 u24 24) u88 88),Z2304,Z2304⟩,⟨(R (R Z3229 u94 94) u122 122),Z7133,(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨Z579,(R Z4796 u86 86),Z579,Z579⟩,⟨(R Z1495 u94 94),Z5601,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2544 49),Z6690,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3458,(R Z7343 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z752 79),(R Z4957 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1847 100),(R Z5850 u124 124),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2745 113),(R Z6815 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3682,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4058 u86 86),(R Z7728 u94 94),(R Z167 u36 36)⟩,⟨Z1048,(R Z5146 u124 124),Z1048,Z1048⟩,⟨Z2136,Z6220,Z2136,Z2136⟩,⟨(R u63 Z3037 63),(R Z7009 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4466,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1366,(R (R Z5350 u86 86) u124 124),Z1366,Z1366⟩,⟨(R u48 Z2352 48),Z6454,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3258 127),(R (R Z7203 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4870 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5679 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2595 49),(R (R Z6724 u68 68) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3527,(R (R (R Z7410 u24 24) u88 88) u122 122),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z787 79),Z5001,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1918 u102 102),(R Z5978 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2779,(R (R Z6855 u68 68) u122 122),Z2779,Z2779⟩,⟨Z3741,(R (R Z7562 u24 24) u88 88),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R Z7615 u104 104),(R u65 Z21 65)⟩,⟨(R u90 Z904 90),Z5039,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1940,Z6050,Z1940,Z1940⟩,⟨(R u127 Z2847 127),Z6899,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z263,Z4158,(R Z7819 u104 104),Z263⟩,⟨(R Z1100 u24 24),(R Z5196 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2169,Z6302,Z2169,Z2169⟩,⟨(R u127 Z3152 127),Z7074,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4722 u124 124),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1404,(R Z5390 u86 86),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6564,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,Z7257,Z3318,Z3318⟩⟩,⟨⟨Z695,Z4910,Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5750 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2668 u36 36),(R Z6766 u68 68),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3598,(R (R Z7495 u24 24) u88 88),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,Z7650,(R u1 Z40 1)⟩,⟨Z965,Z5072,Z965,Z965⟩,⟨(R Z2028 u104 104),(R (R Z6116 u24 24) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2886,(R (R (R Z6952 u24 24) u88 88) u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z320 15),(R Z4266 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1235,(R Z5249 u102 102),Z1235,Z1235⟩,⟨(R u48 (R u44 Z2243 44) 48),(R (R Z6370 u24 24) u88 88),(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨Z3199,(R (R (R Z7094 u24 24) u88 88) u122 122),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z531 15),Z4767,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1445 u124 124),(R Z5441 u124 124),(R Z1445 u124 124),(R Z1445 u124 124)⟩,⟨(R u113 Z2529 113),Z6616,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3397,(R Z7296 u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z732 15),(R Z4940 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1765,(R Z5810 u102 102),Z1765,Z1765⟩,⟨(R u49 Z2705 49),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3642,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3978,(R Z7701 u94 94),(R u1 Z104 1)⟩,⟨Z998,(R Z5125 u124 124),Z998,Z998⟩,⟨Z2107,Z6176,Z2107,Z2107⟩,⟨(R u113 Z2958 113),(R Z6982 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z379 u24 24),Z4338,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R (R u90 Z1335 90) u94 94),(R Z5290 u124 124),(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨Z2326,Z6412,Z2326,Z2326⟩,⟨(R u63 Z3241 63),Z7150,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u44 Z585 44),Z4805,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1502,(R Z5618 u102 102),Z1502,Z1502⟩,⟨(R u49 Z2548 49),(R Z6706 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3488,(R Z7381 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z757 79),Z4979,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u108 108),(R Z5860 u124 124),(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R u100 (R Z1868 u68 68) 100) u108 108)⟩,⟨Z2756,(R (R Z6822 u68 68) u104 104),Z2756,Z2756⟩,⟨Z3690,(R (R Z7542 u24 24) u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4074,(R Z7741 u104 104),(R u1 Z200 1)⟩,⟨Z1069,(R Z5159 u102 102),Z1069,Z1069⟩,⟨(R u44 Z2140 44),(R Z6232 u122 122),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3062 127),(R Z7019 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4494,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,(R Z5360 u86 86),Z1375,Z1375⟩,⟨(R u48 Z2360 48),Z6462,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3263 127),(R (R Z7207 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4876,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5692,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),(R (R Z6730 u68 68) u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3538,(R Z7433 u122 122),Z3538,Z3538⟩⟩,⟨⟨(R Z810 u112 112),Z5009,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1923,(R Z5992 u68 68),Z1923,Z1923⟩,⟨(R Z2801 u86 86),(R (R Z6867 u68 68) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3760,(R (R (R Z7566 u24 24) u88 88) u122 122),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R Z7582 u94 94),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5023 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1929,(R Z6016 u68 68),Z1929,Z1929⟩,⟨Z2806,(R Z6879 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z226 65),Z4110,(R (R Z7753 u104 104) u122 122),(R u65 Z226 65)⟩,⟨Z1075,Z5166,Z1075,Z1075⟩,⟨(R u44 Z2147 44),Z6256,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u44 Z3083 44),Z7032,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u65 Z452 65),Z4542,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,(R Z5366 u86 86),Z1388,Z1388⟩,⟨Z2368,(R Z6490 u122 122),Z2368,Z2368⟩,⟨(R u63 Z3269 63),(R (R (R Z7214 u24 24) u88 88) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4884,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1628 u24 24),(R Z5722 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2632 113),(R Z6738 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3557,(R Z7441 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3826,(R Z7629 u122 122),(R u65 Z26 65)⟩,⟨Z925,(R Z5045 u124 124),Z925,Z925⟩,⟨Z1948,Z6070,Z1948,Z1948⟩,⟨Z2859,Z6914,Z2859,Z2859⟩⟩,⟨⟨Z275,Z4194,(R Z7839 u122 122),Z275⟩,⟨(R Z1150 u24 24),(R Z5202 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6344,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3164 127),(R (R Z7082 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4745,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1418 u26 26),(R (R Z5401 u86 86) u124 124),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2509 49),Z6578,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,(R Z7271 u122 122),Z3327,Z3327⟩⟩,⟨⟨Z710,(R Z4921 u86 86),Z710,Z710⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5793 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2673 u36 36),(R Z6781 u68 68),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3616,(R (R (R Z7501 u24 24) u88 88) u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R Z7669 u104 104),(R u1 Z45 1)⟩,⟨Z972,(R Z5081 u86 86),Z972,Z972⟩,⟨(R u48 Z2039 48),Z6132,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z6958 u24 24) u88 88) u122 122),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4290 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1265 90),Z5261,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u48 (R u44 Z2254 44) 48),(R (R Z6378 u24 24) u88 88),(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨Z3211,(R Z7107 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z550 79),Z4781,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1465,(R Z5492 u124 124),Z1465,Z1465⟩,⟨(R u113 Z2536 113),(R (R Z6652 u104 104) u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3417,(R (R Z7311 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z745 79),(R Z4946 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1796 100),Z5820,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2731 113),(R (R (R (R Z6805 u24 24) u68 68) u88 88) u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3651,(R (R (R (R Z7521 u24 24) u88 88) u94 94) u122 122),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4002,(R (R Z7715 u94 94) u104 104),(R u65 Z130 65)⟩,⟨(R Z1018 u88 88),Z5135,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2115,Z6186,Z2115,Z2115⟩,⟨(R Z2988 u26 26),(R Z6989 u94 94),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z4366,(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5305 u124 124),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2344,Z6428,Z2344,Z2344⟩,⟨(R u127 Z3251 127),Z7180,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4850 u102 102),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1510,Z5655,Z1510,Z1510⟩,⟨(R u113 Z2570 113),(R Z6716 u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3496,(R (R (R Z7400 u24 24) u88 88) u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z764 15),Z4988,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1879,(R Z5960 u68 68),Z1879,Z1879⟩,⟨Z2772,(R (R Z6837 u68 68) u94 94),Z2772,Z2772⟩,⟨Z3703,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3774,(R Z7590 u104 104),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5028 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1933,(R (R Z6028 u68 68) u122 122),Z1933,Z1933⟩,⟨(R u63 Z2815 63),Z6886,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4122,(R Z7765 u122 122),(R u65 Z238 65)⟩,⟨Z1084,(R Z5176 u124 124),Z1084,Z1084⟩,⟨(R u44 Z2151 44),Z6272,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u44 Z3091 44),(R (R Z7039 u24 24) u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z481,Z4630,Z481,Z481⟩,⟨Z1393,(R (R Z5382 u86 86) u102 102),Z1393,Z1393⟩,⟨Z2393,(R Z6512 u94 94),Z2393,Z2393⟩,⟨(R u63 Z3273 63),(R Z7231 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z688,(R Z4892 u124 124),Z688,Z688⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5730 u124 124),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2636 113),(R (R Z6747 u68 68) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3575,Z7486,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3832,(R (R Z7636 u94 94) u104 104),(R u65 Z31 65)⟩,⟨Z948,Z5055,Z948,Z948⟩,⟨(R Z1999 u47 47),Z6096,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2876,Z6943,Z2876,Z2876⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4242,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1167,(R Z5213 u102 102),Z1167,Z1167⟩,⟨(R u44 Z2191 44),(R (R Z6354 u24 24) u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3183,(R (R Z7086 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨Z503,Z4751,Z503,Z503⟩,⟨(R u90 Z1423 90),(R Z5409 u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2515 49),Z6590,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3357,(R (R Z7277 u104 104) u122 122),Z3357,Z3357⟩⟩,⟨⟨Z719,Z4930,Z719,Z719⟩,⟨(R Z1735 u36 36),(R Z5799 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u100 Z2685 100),(R Z6791 u68 68),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3620,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R Z7677 u122 122),(R u65 Z69 65)⟩,⟨Z979,(R (R Z5086 u86 86) u124 124),Z979,Z979⟩,⟨Z2046,(R Z6144 u104 104),Z2046,Z2046⟩,⟨(R u49 Z2920 49),Z6969,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4308 u86 86) u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1274,(R Z5279 u102 102),Z1274,Z1274⟩,⟨Z2295,(R (R Z6390 u24 24) u88 88),Z2295,Z2295⟩,⟨(R (R Z3226 u94 94) u122 122),(R (R Z7127 u94 94) u122 122),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4790 u86 86) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,Z5593,Z1491,Z1491⟩,⟨Z2541,Z6668,Z2541,Z2541⟩,⟨Z3452,(R (R Z7318 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z749 79),(R Z4951 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1800 100),(R Z5837 u124 124),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2739 113),(R (R Z6811 u68 68) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3672,(R (R Z7528 u24 24) u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4046,(R Z7720 u94 94),(R Z164 u36 36)⟩,⟨Z1023,Z5140,Z1023,Z1023⟩,⟨Z2133,Z6200,Z2133,Z2133⟩,⟨Z3018,Z6998,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z415 1),Z4438,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1356,(R (R Z5325 u86 86) u124 124),Z1356,Z1356⟩,⟨(R u48 Z2349 48),Z6444,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3255 127),(R Z7195 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z618,Z4858,Z618,Z618⟩,⟨Z1520,(R Z5661 u124 124),Z1520,Z1520⟩,⟨(R u113 Z2577 113),(R (R Z6720 u68 68) u94 94),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3521,(R (R (R Z7404 u24 24) u88 88) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4993 u102 102),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1912,(R Z5970 u68 68),Z1912,Z1912⟩,⟨Z2776,(R Z6846 u68 68),Z2776,Z2776⟩,⟨Z3726,(R (R Z7555 u24 24) u88 88),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R Z7611 u122 122),(R u1 Z18 1)⟩,⟨Z887,(R Z5034 u124 124),Z887,Z887⟩,⟨Z1937,Z6042,Z1937,Z1937⟩,⟨(R u127 Z2840 127),Z6893,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z249,Z4142,(R Z7800 u104 104),Z249⟩,⟨Z1094,(R Z5192 u124 124),Z1094,Z1094⟩,⟨Z2155,(R (R Z6294 u24 24) u88 88),Z2155,Z2155⟩,⟨(R u63 Z3128 63),(R (R Z7068 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4686 u124 124),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1401,(R (R Z5387 u86 86) u102 102),Z1401,Z1401⟩,⟨(R (R Z2398 u102 102) u112 112),Z6536,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3299 127),Z7249,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z692,(R Z4905 u86 86),Z692,Z692⟩,⟨(R Z1657 u88 88),Z5737,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2654,(R Z6760 u68 68),Z2654,Z2654⟩,⟨Z3586,(R (R Z7492 u24 24) u88 88),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3847,Z7644,(R u1 Z37 1)⟩,⟨Z952,Z5062,Z952,Z952⟩,⟨(R Z2024 u104 104),Z6110,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2883 u24 24),(R (R Z6949 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z300,Z4250,Z300,Z300⟩,⟨(R Z1179 u88 88),(R Z5245 u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2237 u108 108),(R (R Z6362 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3196,(R (R Z7091 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z512,(R Z4759 u102 102),Z512,Z512⟩,⟨(R u90 Z1431 90),(R Z5416 u86 86),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2525 113),(R Z6604 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3378,Z7290,Z3378,Z3378⟩⟩,⟨⟨(R Z723 u94 94),Z4936,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u100 Z1753 100),(R (R Z5805 u102 102) u124 124),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2695 u124 124),(R (R (R (R Z6795 u24 24) u68 68) u88 88) u94 94),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3637,(R (R (R Z7512 u24 24) u88 88) u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z88,Z3885,(R Z7694 u94 94),Z88⟩,⟨Z986,Z5116,Z986,Z986⟩,⟨Z2095,(R Z6168 u122 122),Z2095,Z2095⟩,⟨(R u113 Z2953 113),Z6979,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z366,Z4322,Z366,Z366⟩,⟨(R u90 Z1317 90),(R Z5284 u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2313,(R (R (R Z6398 u24 24) u88 88) u122 122),Z2313,Z2313⟩,⟨(R u63 Z3232 63),Z7135,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4797 u86 86) u124 124),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1496 u94 94),Z5605,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2545 49),Z6696,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,(R Z7344 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z753 79),Z4959,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5851,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨Z2750,(R Z6816 u68 68),Z2750,Z2750⟩,⟨Z3684,(R (R Z7537 u24 24) u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z194,(R Z4060 u86 86),(R (R Z7729 u94 94) u122 122),Z194⟩,⟨Z1063,Z5147,Z1063,Z1063⟩,⟨(R u44 Z2137 44),Z6222,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3056 127),Z7012,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4470,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,(R Z5352 u86 86),Z1369,Z1369⟩,⟨Z2357,Z6456,Z2357,Z2357⟩,⟨(R u127 Z3259 127),(R (R (R Z7204 u24 24) u88 88) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4873 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5680,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2596 49),(R Z6727 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3528,Z7411,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z789 79),(R Z5003 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1919 u102 102),(R Z5980 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2781,(R Z6861 u68 68),Z2781,Z2781⟩,⟨Z3756,(R (R (R Z7563 u24 24) u88 88) u122 122),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3814,(R (R Z7617 u104 104) u122 122),(R u65 Z22 65)⟩,⟨(R u90 Z905 90),(R Z5040 u124 124),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1941,Z6054,Z1941,Z1941⟩,⟨(R u127 Z2849 127),Z6901,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z267,Z4178,(R Z7828 u104 104),Z267⟩,⟨(R Z1102 u24 24),(R Z5197 u86 86),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2171,(R Z6308 u94 94),Z2171,Z2171⟩,⟨(R u127 Z3153 127),(R Z7075 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z492,Z4738,Z492,Z492⟩,⟨Z1411,(R Z5394 u86 86),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6566 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,(R Z7258 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z702,(R Z4912 u102 102),Z702,Z702⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5751,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2669,(R (R Z6772 u68 68) u104 104),Z2669,Z2669⟩,⟨Z3602,(R (R Z7497 u24 24) u88 88),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R Z7651 u122 122),(R u1 Z41 1)⟩,⟨Z966,(R Z5075 u86 86),Z966,Z966⟩,⟨Z2029,Z6120,Z2029,Z2029⟩,⟨Z2896,(R (R Z6953 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z328 79),(R Z4270 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1259 u26 26),Z5251,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2246 44),(R (R Z6372 u24 24) u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3200,Z7097,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z539 79),(R Z4768 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1447,(R Z5455 u102 102),Z1447,Z1447⟩,⟨(R u113 Z2530 113),Z6622,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3399,(R (R Z7307 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4941 u86 86),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1783,(R (R Z5814 u102 102) u124 124),Z1783,Z1783⟩,⟨(R u49 Z2706 49),(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3644,(R (R (R Z7516 u24 24) u88 88) u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3982,(R Z7702 u94 94),(R u65 Z126 65)⟩,⟨Z1000,Z5127,Z1000,Z1000⟩,⟨Z2108,(R (R Z6178 u24 24) u88 88),Z2108,Z2108⟩,⟨(R Z2961 u122 122),(R Z6983 u94 94),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4342,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5292,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2327,Z6414,Z2327,Z2327⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7168,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z594,Z4827,Z594,Z594⟩,⟨Z1503,(R (R Z5623 u102 102) u124 124),Z1503,Z1503⟩,⟨(R u49 Z2549 49),(R Z6710 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3489,(R Z7387 u122 122),Z3489,Z3489⟩⟩,⟨⟨Z758,Z4980,Z758,Z758⟩,⟨(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u108 108),(R Z5868 u124 124),(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u108 108),(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u108 108)⟩,⟨Z2763,(R Z6827 u68 68),Z2763,Z2763⟩,⟨Z3691,(R (R Z7543 u24 24) u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4078,Z7744,(R u1 Z201 1)⟩,⟨(R Z1070 u86 86),(R Z5160 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2142,(R (R Z6238 u24 24) u88 88),Z2142,Z2142⟩,⟨(R u127 Z3063 127),(R Z7020 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4502,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,(R (R Z5361 u86 86) u124 124),Z1376,Z1376⟩,⟨(R u48 Z2361 48),(R Z6468 u104 104),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3264,(R (R (R Z7208 u24 24) u88 88) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z656 79),Z4877,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5701,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),(R Z6733 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3540,(R Z7434 u94 94),Z3540,Z3540⟩⟩,⟨⟨Z811,(R Z5010 u124 124),Z811,Z811⟩,⟨Z1925,(R Z5994 u68 68),Z1925,Z1925⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R (R Z6868 u68 68) u104 104) u122 122),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3761,(R Z7567 u94 94),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R Z7584 u94 94),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5024 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1930,(R Z6018 u68 68),Z1930,Z1930⟩,⟨(R u63 Z2808 63),(R Z6881 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4114 u124 124),Z7755,(R u65 Z227 65)⟩,⟨Z1081,Z5169,Z1081,Z1081⟩,⟨(R u44 Z2148 44),Z6260,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u44 Z3085 44),Z7034,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z455,(R Z4546 u124 124),Z455,Z455⟩,⟨Z1389,(R Z5370 u86 86),Z1389,Z1389⟩,⟨Z2380,(R Z6492 u122 122),Z2380,Z2380⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7219,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z669,Z4886,Z669,Z669⟩,⟨Z1629,(R (R Z5723 u102 102) u124 124),Z1629,Z1629⟩,⟨(R u113 Z2633 113),(R Z6742 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3559,Z7445,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,Z7630,(R u65 Z28 65)⟩,⟨Z926,(R Z5049 u124 124),Z926,Z926⟩,⟨Z1950,(R Z6076 u104 104),Z1950,Z1950⟩,⟨Z2860,Z6917,Z2860,Z2860⟩⟩,⟨⟨Z284,Z4202,Z7849,Z284⟩,⟨(R Z1151 u24 24),(R Z5203 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2187 u122 122),(R Z6346 u122 122),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3165 127),(R (R Z7083 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z500,Z4748,Z500,Z500⟩,⟨(R Z1420 u26 26),(R Z5402 u86 86),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2510 49),Z6580,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3351,(R Z7272 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z712,Z4924,Z712,Z712⟩,⟨Z1712,(R (R Z5794 u102 102) u124 124),Z1712,Z1712⟩,⟨(R u100 Z2679 100),(R Z6783 u68 68),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3617,(R (R Z7502 u24 24) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R Z7670 u104 104),(R u65 Z66 65)⟩,⟨Z973,(R Z5082 u86 86),Z973,Z973⟩,⟨Z2040,Z6136,Z2040,Z2040⟩,⟨(R (R Z2910 u88 88) u104 104),Z6959,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4294 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1267 90),(R Z5266 u124 124),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u48 (R u44 Z2255 44) 48),(R (R Z6380 u24 24) u88 88),(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨Z3217,Z7116,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z551 79),(R Z4782 u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,Z5493,Z1470,Z1470⟩,⟨(R u113 Z2537 113),Z6658,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,(R (R Z7312 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z746 79),(R Z4947 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1797 100),(R Z5821 u124 124),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2732 113),(R (R Z6807 u68 68) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3661,(R (R Z7523 u24 24) u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z155,Z4006,(R (R Z7716 u94 94) u104 104),Z155⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z5136 u124 124),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2116,Z6188,Z2116,Z2116⟩,⟨(R Z2989 u26 26),Z6993,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z4422,(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1341,Z5306,Z1341,Z1341⟩,⟨Z2345,Z6436,Z2345,Z2345⟩,⟨(R u127 Z3252 127),(R Z7181 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4851,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1514,Z5656,Z1514,Z1514⟩,⟨(R u113 Z2571 113),(R (R (R Z6717 u24 24) u68 68) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3505,(R (R Z7401 u24 24) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z4989 u124 124),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1894,(R Z5962 u68 68),Z1894,Z1894⟩,⟨Z2773,(R Z6840 u68 68),Z2773,Z2773⟩,⟨Z3704,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3793,Z7595,(R u1 Z9 1)⟩,⟨Z864,Z5029,Z864,Z864⟩,⟨Z1934,Z6030,Z1934,Z1934⟩,⟨(R u63 Z2826 63),(R (R Z6887 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4126 u86 86),Z7766,(R u65 Z239 65)⟩,⟨Z1085,Z5177,Z1085,Z1085⟩,⟨(R u44 Z2152 44),Z6280,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3093,Z7045,Z3093,Z3093⟩⟩,⟨⟨(R Z482 u26 26),Z4638,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1394,(R (R Z5383 u86 86) u102 102),Z1394,Z1394⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6520 u94 94),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7236,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z689,Z4897,Z689,Z689⟩,⟨(R (R Z1654 u88 88) u94 94),Z5731,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2645,(R Z6748 u68 68),Z2645,Z2645⟩,⟨Z3577,(R (R Z7489 u24 24) u88 88),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3842,(R Z7640 u94 94),(R u65 Z34 65)⟩,⟨Z949,(R Z5056 u124 124),Z949,Z949⟩,⟨(R Z2001 u47 47),(R Z6098 u122 122),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2880,(R (R Z6946 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4245 u124 124),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1168,(R Z5220 u124 124),Z1168,Z1168⟩,⟨Z2229,(R (R Z6356 u24 24) u88 88),Z2229,Z2229⟩,⟨Z3189,(R (R Z7087 u24 24) u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u90 Z504 90),(R Z4752 u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1425,(R (R Z5410 u86 86) u124 124),Z1425,Z1425⟩,⟨(R u49 Z2518 49),Z6596,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3359,(R Z7282 u122 122),Z3359,Z3359⟩⟩,⟨⟨(R Z720 u94 94),Z4931,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1736 u36 36),(R (R Z5800 u102 102) u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2686,(R (R Z6792 u68 68) u122 122),Z2686,Z2686⟩,⟨Z3632,(R (R Z7509 u24 24) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,Z7685,(R u65 Z70 65)⟩,⟨Z980,(R Z5087 u86 86),Z980,Z980⟩,⟨(R u48 Z2050 48),Z6148,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u49 Z2921 49),Z6972,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z349,(R Z4310 u86 86),Z349,Z349⟩,⟨Z1280,(R Z5280 u102 102),Z1280,Z1280⟩,⟨Z2300,(R (R Z6392 u24 24) u88 88),Z2300,Z2300⟩,⟨(R Z3227 u94 94),Z7129,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z562,(R Z4791 u86 86),Z562,Z562⟩,⟨Z1492,(R Z5596 u124 124),Z1492,Z1492⟩,⟨(R u49 Z2542 49),(R Z6670 u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3455,(R (R (R Z7319 u24 24) u88 88) u122 122),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z750 79),Z4953,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1808,(R Z5841 u124 124),Z1808,Z1808⟩,⟨(R u113 Z2743 113),(R Z6812 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3677,(R (R Z7529 u24 24) u88 88),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4050,(R (R Z7722 u94 94) u122 122),(R Z165 u36 36)⟩,⟨Z1025,Z5141,Z1025,Z1025⟩,⟨Z2134,Z6202,Z2134,Z2134⟩,⟨(R u63 Z3024 63),Z6999,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4458,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1363,(R Z5341 u86 86),Z1363,Z1363⟩,⟨(R u48 Z2350 48),(R Z6446 u122 122),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3256 127),Z7198,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4868 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1525 u26 26),Z5662,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R Z2593 u122 122),(R Z6721 u68 68),(R Z2593 u122 122),(R Z2593 u122 122)⟩,⟨Z3522,(R (R Z7408 u24 24) u88 88),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z785 79),Z4995,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1913,(R (R (R Z5974 u24 24) u68 68) u88 88),Z1913,Z1913⟩,⟨Z2777,(R (R Z6847 u68 68) u122 122),Z2777,Z2777⟩,⟨Z3733,(R (R (R Z7556 u24 24) u88 88) u122 122),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R Z7612 u104 104),(R u65 Z19 65)⟩,⟨(R Z888 u26 26),Z5036,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1938,(R (R Z6046 u24 24) u88 88),Z1938,Z1938⟩,⟨(R u127 Z2841 127),(R Z6894 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z261,Z4146,(R Z7801 u104 104),Z261⟩,⟨Z1095,(R Z5193 u86 86),Z1095,Z1095⟩,⟨Z2156,(R (R Z6296 u24 24) u88 88),Z2156,Z2156⟩,⟨(R u63 Z3140 63),Z7069,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u90 Z488 90),Z4698,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1402,(R (R (R Z5388 u86 86) u102 102) u124 124),Z1402,Z1402⟩,⟨(R (R Z2400 u102 102) u112 112),Z6548,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R (R Z3316 u112 112) u124 124),Z7255,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨Z693,Z4908,Z693,Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5741 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2656,(R Z6764 u68 68),Z2656,Z2656⟩,⟨Z3589,(R (R Z7493 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3848,(R Z7645 u104 104),(R u1 Z38 1)⟩,⟨Z960,(R Z5064 u102 102),Z960,Z960⟩,⟨(R Z2025 u104 104),Z6112,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2884 u24 24),(R (R Z6950 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4254 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),Z5246,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2238 u108 108),(R (R Z6364 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3197,(R (R Z7092 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z518 15),Z4761,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1432 90),(R (R Z5417 u86 86) u124 124),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2526 113),Z6608,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,(R Z7292 u122 122),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z726 15),(R Z4937 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1754 100),(R Z5806 u102 102),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2700,(R (R (R Z6796 u24 24) u68 68) u88 88),Z2700,Z2700⟩,⟨Z3639,(R (R (R Z7513 u24 24) u88 88) u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R (R Z7696 u94 94) u122 122),(R u1 Z91 1)⟩,⟨Z990,(R Z5118 u102 102),Z990,Z990⟩,⟨Z2096,Z6172,Z2096,Z2096⟩,⟨(R u113 Z2955 113),Z6980,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z377 u24 24),Z4326,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u90 Z1322 90),Z5285,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2318 u47 47),(R (R (R Z6400 u24 24) u88 88) u122 122),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3234 63),Z7148,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4798 u86 86),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1497 u94 94),(R Z5606 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2546 49),(R Z6698 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3464,(R Z7349 u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z754 79),Z4960,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R u100 (R Z1866 u68 68) 100) u104 104) u108 108),(R Z5852 u124 124),(R (R (R u100 (R Z1866 u68 68) 100) u104 104) u108 108),(R (R (R u100 (R Z1866 u68 68) 100) u104 104) u108 108)⟩,⟨Z2753,(R (R Z6817 u68 68) u122 122),Z2753,Z2753⟩,⟨Z3686,(R (R (R Z7538 u24 24) u88 88) u122 122),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4062,(R Z7730 u94 94),(R u1 Z195 1)⟩,⟨Z1064,(R Z5157 u102 102),Z1064,Z1064⟩,⟨(R u44 Z2138 44),Z6228,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3057 127),Z7014,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4478 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1370,(R (R Z5354 u86 86) u102 102),Z1370,Z1370⟩,⟨Z2358,Z6458,Z2358,Z2358⟩,⟨(R u127 Z3260 127),(R (R Z7205 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4874 u102 102) u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5686,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6728 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3531,Z7424,Z3531,Z3531⟩⟩,⟨⟨(R u79 Z790 79),Z5005,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1920 u102 102),(R Z5982 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2790,(R (R Z6862 u68 68) u122 122),Z2790,Z2790⟩,⟨Z3758,(R (R Z7564 u24 24) u88 88),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,Z7621,(R u65 Z23 65)⟩,⟨(R Z913 u86 86),Z5041,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1942,Z6056,Z1942,Z1942⟩,⟨(R u127 Z2850 127),(R (R Z6903 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z270,(R Z4182 u124 124),(R (R Z7829 u104 104) u122 122),Z270⟩,⟨Z1129,(R (R Z5199 u86 86) u102 102),Z1129,Z1129⟩,⟨Z2180,Z6318,Z2180,Z2180⟩,⟨(R u127 Z3154 127),Z7076,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4740,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1412,(R (R Z5395 u86 86) u124 124),Z1412,Z1412⟩,⟨(R u48 (R u44 Z2465 44) 48),(R Z6568 u122 122),(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,⟨Z3324,(R Z7265 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z704,Z4914,Z704,Z704⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5752 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2670 u36 36),(R Z6775 u68 68),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3613,(R (R Z7498 u24 24) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R Z7660 u104 104),(R u1 Z42 1)⟩,⟨Z967,(R Z5077 u86 86),Z967,Z967⟩,⟨(R u48 Z2032 48),Z6122,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2906 u104 104),(R (R Z6955 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4278 u86 86) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1260 u26 26),(R Z5256 u124 124),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u48 (R u44 Z2248 44) 48),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨Z3201,Z7099,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z543 79),(R Z4775 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1452,(R Z5462 u124 124),Z1452,Z1452⟩,⟨(R u113 Z2531 113),(R Z6628 u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,(R (R Z7308 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4943 u86 86) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1787 u36 36),(R Z5815 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2707 49),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3645,(R (R (R Z7518 u24 24) u88 88) u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3986 u86 86),(R (R Z7704 u94 94) u122 122),(R u65 Z127 65)⟩,⟨Z1005,(R Z5129 u102 102),Z1005,Z1005⟩,⟨Z2110,(R (R Z6180 u24 24) u88 88),Z2110,Z2110⟩,⟨Z2977,(R (R Z6985 u94 94) u104 104),Z2977,Z2977⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4350,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5296 u124 124),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2328,Z6416,Z2328,Z2328⟩,⟨(R u127 Z3248 127),Z7173,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z603,(R Z4836 u124 124),Z603,Z603⟩,⟨Z1504,(R Z5636 u124 124),Z1504,Z1504⟩,⟨(R u49 Z2550 49),(R Z6712 u122 122),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3491,Z7392,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z760 15),(R Z4982 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u108 108),(R Z5872 u124 124),(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u108 108),(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u108 108)⟩,⟨Z2767,(R (R Z6829 u68 68) u94 94),Z2767,Z2767⟩,⟨Z3696,(R (R Z7544 u24 24) u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4086 u102 102),Z7746,(R u1 Z213 1)⟩,⟨(R Z1071 u86 86),(R Z5162 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2144,(R (R Z6240 u24 24) u88 88),Z2144,Z2144⟩,⟨(R Z3068 u124 124),(R (R Z7021 u104 104) u122 122),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4518 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1377,(R Z5362 u86 86),Z1377,Z1377⟩,⟨(R u48 Z2362 48),Z6470,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3266 63),(R (R Z7211 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4880,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5707 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),(R (R (R Z6734 u24 24) u68 68) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3543,(R Z7435 u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5011,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1926,(R Z5996 u68 68),Z1926,Z1926⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6872 u68 68),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3762,Z7576,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3771,(R Z7585 u94 94),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5026 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1931,(R Z6022 u68 68),Z1931,Z1931⟩,⟨(R u63 Z2811 63),(R (R Z6882 u68 68) u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4116 u124 124),(R Z7758 u122 122),(R u65 Z232 65)⟩,⟨Z1082,Z5172,Z1082,Z1082⟩,⟨(R u44 Z2149 44),Z6264,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3086,(R Z7035 u122 122),Z3086,Z3086⟩⟩,⟨⟨Z459,Z4550,Z459,Z459⟩,⟨Z1390,(R (R Z5371 u86 86) u124 124),Z1390,Z1390⟩,⟨Z2381,(R Z6500 u94 94),Z2381,Z2381⟩,⟨(R u63 Z3271 63),(R Z7220 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z671,(R Z4887 u124 124),Z671,Z671⟩,⟨(R Z1630 u24 24),(R Z5724 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2634 113),(R Z6744 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3560,(R Z7470 u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R Z7633 u94 94),(R u65 Z29 65)⟩,⟨Z935,Z5050,Z935,Z935⟩,⟨Z1977,Z6078,Z1977,Z1977⟩,⟨Z2871,(R (R Z6918 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R Z294 u86 86),Z4206,(R Z7850 u122 122),(R Z294 u86 86)⟩,⟨(R Z1153 u24 24),(R (R Z5206 u86 86) u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z6350 u24 24) u88 88),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 Z3166 127),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4749 u124 124),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1421 90),(R Z5405 u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2511 49),Z6586,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3352,(R Z7274 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z715,Z4926,Z715,Z715⟩,⟨(R Z1733 u36 36),(R Z5796 u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2680,(R (R Z6786 u68 68) u104 104),Z2680,Z2680⟩,⟨Z3618,(R (R Z7503 u24 24) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R Z7671 u104 104),(R u65 Z67 65)⟩,⟨Z974,(R Z5083 u86 86),Z974,Z974⟩,⟨(R u48 Z2044 48),Z6138,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6962,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4302 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1268 90),Z5267,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u48 (R u44 Z2261 44) 48),(R (R Z6386 u24 24) u88 88),(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨(R Z3224 u122 122),(R Z7118 u94 94),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4787 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,(R Z5497 u124 124),Z1471,Z1471⟩,⟨(R u113 Z2538 113),Z6660,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z747 79),(R Z4949 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1798 100),(R Z5826 u124 124),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2733 113),(R Z6808 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3663,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z158,Z4018,(R (R (R Z7717 u94 94) u104 104) u122 122),Z158⟩,⟨(R (R Z1021 u68 68) u88 88),Z5137,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2121,Z6196,Z2121,Z2121⟩,⟨(R Z2990 u26 26),(R Z6994 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z406,Z4426,Z406,Z406⟩,⟨Z1343,(R Z5310 u124 124),Z1343,Z1343⟩,⟨Z2347,Z6438,Z2347,Z2347⟩,⟨(R u127 Z3253 127),Z7184,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4856,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1515,Z5658,Z1515,Z1515⟩,⟨(R u113 Z2573 113),(R Z6718 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3510,(R (R Z7402 u24 24) u88 88),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z766 15),Z4990,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1896,(R Z5964 u68 68),Z1896,Z1896⟩,⟨Z2774,(R Z6842 u68 68),Z2774,Z2774⟩,⟨Z3706,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3794,(R Z7598 u104 104),(R u1 Z12 1)⟩,⟨(R Z885 u26 26),Z5030,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1935,Z6034,Z1935,Z1935⟩,⟨(R u127 Z2834 127),Z6888,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z244,Z4130,(R Z7767 u122 122),Z244⟩,⟨Z1086,(R Z5185 u124 124),Z1086,Z1086⟩,⟨Z2153,Z6288,Z2153,Z2153⟩,⟨Z3124,(R Z7046 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R Z483 u26 26),Z4646,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1399,(R (R Z5384 u86 86) u102 102),Z1399,Z1399⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6528 u94 94),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3292 127),(R (R Z7241 u94 94) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z690,(R Z4901 u124 124),Z690,Z690⟩,⟨(R Z1655 u94 94),Z5735,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2647,(R (R (R Z6750 u24 24) u68 68) u88 88),Z2647,Z2647⟩,⟨Z3579,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3843,(R Z7641 u94 94),Z35⟩,⟨Z950,(R Z5057 u86 86),Z950,Z950⟩,⟨(R Z2002 u47 47),Z6104,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R Z2881 u24 24),(R (R Z6947 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4246 u124 124),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1176 u88 88),Z5236,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2230,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2230,Z2230⟩,⟨Z3194,(R (R (R Z7088 u24 24) u88 88) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u90 Z505 90),Z4756,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1426,(R Z5411 u86 86),Z1426,Z1426⟩,⟨(R u49 Z2522 49),(R Z6598 u122 122),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3373,Z7287,Z3373,Z3373⟩⟩,⟨⟨(R Z721 u94 94),Z4934,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1737,(R Z5801 u102 102),Z1737,Z1737⟩,⟨(R u100 Z2689 100),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3633,(R (R Z7510 u24 24) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R Z7687 u122 122),(R u65 Z71 65)⟩,⟨Z984,(R Z5093 u102 102),Z984,Z984⟩,⟨(R Z2053 u36 36),Z6156,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u49 Z2932 49),Z6974,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,(R Z4311 u86 86),Z353,Z353⟩,⟨Z1287,(R Z5282 u102 102),Z1287,Z1287⟩,⟨Z2303,(R (R Z6394 u24 24) u88 88),Z2303,Z2303⟩,⟨(R (R Z3228 u94 94) u122 122),Z7131,(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨Z565,(R Z4792 u86 86),Z565,Z565⟩,⟨(R Z1494 u94 94),(R Z5599 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2543 49),(R Z6672 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3456,(R Z7336 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z751 79),Z4955,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,(R Z5845 u124 124),Z1817,Z1817⟩,⟨(R u113 Z2744 113),(R Z6814 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3680,(R (R (R Z7530 u24 24) u88 88) u122 122),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4054,(R Z7727 u94 94),(R Z166 u36 36)⟩,⟨Z1026,Z5145,Z1026,Z1026⟩,⟨Z2135,Z6212,Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R Z7000 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4462 u124 124),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1364,(R (R Z5343 u86 86) u102 102),Z1364,Z1364⟩,⟨(R u48 Z2351 48),(R Z6450 u94 94),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3257 127),Z7199,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4869 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5673 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,(R Z6723 u68 68),Z2594,Z2594⟩,⟨Z3525,(R (R Z7409 u24 24) u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z786 79),(R Z5000 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1917,(R (R (R Z5976 u24 24) u68 68) u88 88),Z1917,Z1917⟩,⟨Z2778,(R Z6854 u68 68),Z2778,Z2778⟩,⟨Z3735,(R (R Z7561 u24 24) u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,(R Z7614 u104 104),(R u65 Z20 65)⟩,⟨(R Z889 u26 26),Z5037,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1939,(R (R Z6048 u24 24) u88 88),Z1939,Z1939⟩,⟨(R u127 Z2846 127),Z6898,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z262,(R Z4154 u102 102),Z7813,Z262⟩,⟨Z1096,(R Z5195 u86 86),Z1096,Z1096⟩,⟨Z2167,Z6298,Z2167,Z2167⟩,⟨(R u127 Z3151 127),Z7072,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z489,Z4706,Z489,Z489⟩,⟨Z1403,(R (R Z5389 u86 86) u102 102),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6556,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,(R Z7256 u122 122),Z3317,Z3317⟩⟩,⟨⟨Z694,Z4909,Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5745 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2665,(R (R (R Z6765 u24 24) u68 68) u88 88),Z2665,Z2665⟩,⟨Z3591,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3849,Z7646,(R u1 Z39 1)⟩,⟨Z964,(R Z5071 u124 124),Z964,Z964⟩,⟨(R Z2027 u104 104),(R (R Z6114 u24 24) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2885 u24 24),(R (R Z6951 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4262 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1181,Z5247,Z1181,Z1181⟩,⟨(R Z2240 u108 108),(R (R Z6368 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3198,(R (R Z7093 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z519 15),(R Z4766 u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1434 90),Z5432,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2527 113),Z6614,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R (R Z7293 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z728 15),(R Z4939 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1763 u102 102),(R (R Z5809 u102 102) u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2701 49),(R (R (R Z6797 u24 24) u68 68) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3641,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3911 u86 86),(R (R Z7698 u94 94) u104 104),(R u1 Z92 1)⟩,⟨(R Z992 u24 24),Z5120,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2104,Z6174,Z2104,Z2104⟩,⟨(R u113 Z2956 113),(R Z6981 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4334 u102 102),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u90 Z1328 90),Z5289,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2319 u47 47),Z6404,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3238 63),Z7149,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4804 u102 102),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1499,Z5607,Z1499,Z1499⟩,⟨(R u49 Z2547 49),(R Z6700 u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3465,(R Z7350 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z755 79),(R Z4964 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u104 104),(R Z5855 u124 124),(R (R u100 (R Z1867 u68 68) 100) u104 104),(R (R u100 (R Z1867 u68 68) 100) u104 104)⟩,⟨Z2755,(R (R Z6818 u68 68) u94 94),Z2755,Z2755⟩,⟨Z3688,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4070,(R (R Z7731 u94 94) u122 122),(R u1 Z199 1)⟩,⟨Z1065,(R Z5158 u102 102),Z1065,Z1065⟩,⟨(R u44 Z2139 44),(R Z6230 u122 122),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3061 127),(R Z7018 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4482,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,(R Z5355 u86 86),Z1371,Z1371⟩,⟨(R u48 Z2359 48),Z6460,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3261 127),(R (R Z7206 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4875 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5691 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6729 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,Z7431,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z792 79),Z5006,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1922 u102 102),(R Z5984 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2800 u102 102),(R (R Z6865 u68 68) u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3759,(R (R (R Z7565 u24 24) u88 88) u122 122),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3817,Z7627,(R u65 Z24 65)⟩,⟨Z917,Z5042,Z917,Z917⟩,⟨Z1943,Z6066,Z1943,Z1943⟩,⟨(R u127 Z2852 127),Z6907,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z272,Z4186,(R (R Z7831 u104 104) u122 122),Z272⟩,⟨Z1141,(R Z5200 u86 86),Z1141,Z1141⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6322 u104 104),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 Z3162 127),Z7078,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4742 u102 102),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1413,(R Z5397 u86 86),Z1413,Z1413⟩,⟨(R u48 (R u44 Z2466 44) 48),Z6570,(R u48 (R u44 Z2466 44) 48),(R u48 (R u44 Z2466 44) 48)⟩,⟨Z3325,Z7266,Z3325,Z3325⟩⟩,⟨⟨Z706,(R Z4919 u124 124),Z706,Z706⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5789 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2671 u36 36),(R (R Z6778 u68 68) u122 122),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3614,(R (R Z7499 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,Z7665,(R u1 Z43 1)⟩,⟨Z969,(R (R Z5079 u86 86) u102 102),Z969,Z969⟩,⟨Z2033,Z6124,Z2033,Z2033⟩,⟨(R Z2907 u88 88),(R (R Z6956 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4282 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1262 90),Z5257,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u48 (R u44 Z2249 44) 48),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨Z3202,(R Z7100 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z544 79),Z4776,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1454,(R Z5473 u102 102),Z1454,Z1454⟩,⟨(R u113 Z2533 113),(R Z6640 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3413,(R (R (R Z7309 u24 24) u88 88) u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z743 79),(R Z4944 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1788 u36 36),(R (R Z5816 u102 102) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2719 49),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3647,(R (R (R Z7519 u24 24) u88 88) u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3990,(R (R Z7712 u94 94) u104 104),(R u65 Z128 65)⟩,⟨Z1011,Z5130,Z1011,Z1011⟩,⟨Z2112,Z6182,Z2112,Z2112⟩,⟨Z2986,(R Z6986 u94 94),Z2986,Z2986⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4358,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5297,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2342,Z6418,Z2342,Z2342⟩,⟨(R u127 Z3249 127),(R (R Z7174 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z612 u68 68),Z4838,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1508,(R Z5650 u124 124),Z1508,Z1508⟩,⟨(R u49 Z2551 49),(R Z6713 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3493,(R (R Z7398 u24 24) u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z761 15),Z4983,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1871,Z5886,Z1871,Z1871⟩,⟨Z2768,(R (R Z6833 u68 68) u94 94),Z2768,Z2768⟩,⟨Z3697,(R (R (R Z7545 u24 24) u88 88) u122 122),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4098,(R Z7750 u104 104),(R u65 Z221 65)⟩,⟨(R Z1072 u86 86),(R (R Z5163 u102 102) u124 124),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2145,Z6244,Z2145,Z2145⟩,⟨(R u44 Z3081 44),Z7024,(R u44 Z3081 44),(R u44 Z3081 44)⟩⟩,⟨⟨(R u65 Z449 65),Z4522,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,(R (R Z5364 u86 86) u102 102),Z1381,Z1381⟩,⟨(R u48 Z2363 48),Z6472,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7212 u24 24) u88 88),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4881 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1606,(R Z5717 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2623 113),(R Z6735 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3553,(R Z7438 u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5021 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1927,(R Z5998 u68 68),Z1927,Z1927⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6873 u68 68) u122 122),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3763,(R Z7578 u94 94),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29793 ok29793)
