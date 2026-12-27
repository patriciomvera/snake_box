import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s29622 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 8117450201319434911804) (lf 57349)) (node (lf 2214830097) (lf 123151745351704) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385855918146) (lf 1135020364117164108) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1884328) (lf 8707754990291166740488) (lf 1884328) (lf 1884328))) (node (node (lf 1006739467) (lf 3309941) (lf 1006739467) (lf 1006739467)) (node (lf 1417261) (lf 774711499985092648) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 891789698409218060) (lf 53331750395977) (lf 53331750395977)) (node (lf 112434676557187077582389300) (lf 747678904554389524) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 7674566190327676371080) (lf 1335408) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 29140480991253) (lf 8043744281021662281772) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 14966669354) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 114852675792889672121417788) (lf 936842186350477348) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627475) (lf 981863889644355600) (lf 12550627475) (lf 12550627475)) (node (lf 1126003273486450842) (lf 13825065032) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103053717661) (lf 16376389748) (lf 139103053717661) (lf 139103053717661)) (node (lf 3293453) (lf 8117396152626348228658) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3490127) (lf 9003074060844199149628) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 756690504405811228) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132458688581) (lf 1117015860944044108) (lf 51132458688581) (lf 51132458688581)) (node (lf 9224444023324234301610) (lf 7453151215494289850380) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 7315234829) (lf 927833889731887144) (lf 7315234829) (lf 7315234829)) (node (lf 123159329751184) (lf 1004400583371014164) (lf 123159329751184) (lf 123159329751184)) (node (lf 8121147495) (lf 7305712375291212873748) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 79168327057424) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 14362001460) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357895706) (lf 1004418177973239864) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104127525053) (lf 936849882931986468) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85837127663781805736280076) (lf 8265105194513416765456) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916332482716) (lf 116562057658446) (lf 103916332482716) (lf 103916332482716)) (node (lf 1843297) (lf 7453151213295266594824) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 9002920932959310135346) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 8707854102468317904964) (lf 10000375941)) (node (lf 12282290311) (lf 10469572636) (lf 12282290311) (lf 12282290311)) (node (lf 100344827939109294114947140) (lf 8265105231896812109908) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 97865930522636) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 1008895937198424092) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040419495) (lf 102266124582956) (lf 16040419495) (lf 16040419495)) (node (lf 133605092909203) (lf 122606955348004) (lf 133605092909203) (lf 133605092909203)) (node (lf 1693419988264583224) (lf 8707709960891962720276) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 954848892909928580) (lf 756683909751963664) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1107986125593821334) (lf 138546787221556) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332555817037) (lf 14966882372) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105583) (lf 13288128548) (lf 2105583) (lf 2105583))) (node (node (lf 121506572181645) (lf 92362466721816) (lf 121506572181645) (lf 121506572181645)) (node (lf 55530505183301) (lf 138553095848026) (lf 55530505183301) (lf 55530505183301)) (node (lf 942183) (lf 1062924286098178056) (lf 942183) (lf 942183)) (node (lf 3326247) (lf 7305793459875714990136) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355901063) (lf 3539297) (lf 9003074068540780544074) (lf 13355901063)) (node (lf 12416524455) (lf 85769423781916) (lf 12416524455) (lf 12416524455)) (node (lf 8781650092566125297862) (lf 630578720997998600) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577896691) (lf 8117450174931155845132) (lf 16577896691) (lf 16577896691))) (node (node (lf 1695887) (lf 13087719478) (lf 1695887) (lf 1695887)) (node (lf 92487031301390908245950482) (lf 94565516771372) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672045589) (lf 134155384815652) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599019) (lf 8707800032884510294036) (lf 16980599019) (lf 16980599019))) (node (node (lf 31338296188937) (lf 1008885487811067920) (lf 31338296188937) (lf 31338296188937)) (node (lf 1531963) (lf 100060658991158) (lf 1531963) (lf 1531963)) (node (lf 51132995575837) (lf 945870277333106768) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249050873) (lf 108862791794726) (lf 17249050873) (lf 17249050873))) (node (node (lf 188431) (lf 7516618776) (lf 188431) (lf 188431)) (node (lf 127008023109831) (lf 963886874261880904) (lf 127008023109831) (lf 127008023109831)) (node (lf 6778560549) (lf 9002812823478508863496) (lf 6778560549) (lf 6778560549)) (node (lf 3506487) (lf 114361557975096) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 9002902924058358759484) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 123151745384472) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233317385788735498) (lf 1117009263874179148) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 8707773004689676255240) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033385995) (lf 3424633) (lf 5033385995) (lf 5033385995)) (node (lf 7315234859) (lf 102265856147496) (lf 7315234859) (lf 7315234859)) (node (lf 53331750395921) (lf 1004413776973873164) (lf 53331750395921) (lf 53331750395921)) (node (lf 112434676557187076642734132) (lf 882786895388770324) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1204243) (lf 10939367496) (lf 1204243) (lf 1204243)) (node (lf 33538930286613) (lf 1008900882047959084) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104422856248573974) (lf 1004403883919212594) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139105067180253) (lf 846774590507466788) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698373275) (lf 963849490866470928) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504349) (lf 15033172040) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135030266232520860) (lf 6936606350433440595976) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3277077) (lf 7305757427780161077298) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3195219) (lf 8117477227315245695044) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 774704902915325980) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 51132458688525) (lf 8265096221399022469198) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727060930637) (lf 765688905285795852) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42334217707533) (lf 3539327) (lf 42334217707533) (lf 42334217707533)) (node (lf 59927477723149) (lf 837764092583641132) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020456222141603906) (lf 891794096455729172) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130803) (lf 9002812830075578630164) (lf 16712130803) (lf 16712130803))) (node (node (lf 29139004497941) (lf 981863889643962384) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 16643981364) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 909830485197799484) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513899808129212) (lf 1098979471933243428) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914386186389) (lf 8265123208911926280208) (lf 103914386186389) (lf 103914386186389)) (node (lf 516155) (lf 136353267253326) (lf 516155) (lf 516155)) (node (lf 12987084341976450596896) (lf 9002677715489687502856) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3440927) (lf 115460666966066) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3178845) (lf 8117477228414757322822) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 117658213859356) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929465358) (lf 9298167936022699835476) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958123) (lf 7674674273965792755724) (lf 1958123) (lf 1958123))) (node (node (lf 774704907479523466) (lf 107213927055404) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 15973302438) (lf 116559775957036) (lf 15973302438) (lf 15973302438)) (node (lf 8929188018558074372242) (lf 122608163455012) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775554745) (lf 7748515297854340235284) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838675991) (lf 774698305577123856) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136309) (lf 963886874261880884) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605909) (lf 1004418178912763974) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056415) (lf 990906273405468708) (lf 2056415) (lf 2056415))) (node (node (lf 8117288054694580748428) (lf 94562832187416) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 97926681115943859833552900) (lf 16912449648) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 8117315064743311228936) (lf 1892515) (lf 1892515)) (node (lf 3260715) (lf 107764488110136) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13745036271623) (lf 3342691) (lf 134154378182736) (lf 13745036271623)) (node (lf 1400875) (lf 8043735265026314502172) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 945830694914506760) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 7674755338759085572108) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140957193) (lf 589891) (lf 1140957193) (lf 1140957193)) (node (lf 133603213598867) (lf 981879282807177260) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510330785941) (lf 1004411579695415334) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846315707) (lf 9002956945263654748180) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330428896601853558792) (lf 9150404794865009737744) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124558541550600218) (lf 8265123229802647207990) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 105180088500219139439820828) (lf 14093639762) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3162371) (lf 103365502009386) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 12482723864) (lf 1319063) (lf 1319063)) (node (lf 1035945575395639430) (lf 981902372551442504) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958119) (lf 7674674271766769500168) (lf 1958119) (lf 1958119)) (node (lf 3440955) (lf 115461069619256) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 114361826410556) (lf 1335429)) (node (lf 123156108116112) (lf 1008919572671741976) (lf 123156108116112) (lf 123156108116112)) (node (lf 981897982089117834) (lf 117655261069388) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846266603) (lf 9002947931467330224136) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 33538124898317) (lf 116559507521576) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843385361) (lf 14966423564) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104933028053) (lf 1062930883167944724) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5570453523) (lf 123156241842252) (lf 5570453523) (lf 5570453523)) (node (lf 64325255864341) (lf 100060658843700) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951430) (lf 1004413779524010034) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224719069) (lf 936846584397053988) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 18143888187405) (lf 7822347307946563190800) (lf 18143888187405) (lf 18143888187405)) (node (lf 33538661785629) (lf 13825065036) (lf 33538661785629) (lf 33538661785629)) (node (lf 794719) (lf 666607514057605128) (lf 794719) (lf 794719)) (node (lf 3408153) (lf 107764085456946) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483134469) (lf 3342675) (lf 8707800059272789360708) (lf 2483134469)) (node (lf 56627600613383) (lf 85766739230748) (lf 56627600613383) (lf 56627600613383)) (node (lf 44535388872717) (lf 963883577471844430) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016382146554406048989228) (lf 9395535884) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 81000834017453136196747268) (lf 954870333050617872) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130304812884109) (lf 963864884029063212) (lf 130304812884109) (lf 130304812884109)) (node (lf 102158438020456222074355730) (lf 936830092729516052) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880279) (lf 7674674278363839266836) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801187861) (lf 6198808649475800924176) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 116553870278708) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855771) (lf 12617244732) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056863) (lf 1062952873400696868) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730843) (lf 85765396856856) (lf 121508719730843) (lf 121508719730843)) (node (lf 614467) (lf 123159530176596) (lf 614467) (lf 614467)) (node (lf 1013431976714698912) (lf 828737101985251336) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195173) (lf 9003074055346641010738) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3342685) (lf 129755660517446) (lf 4765048839)) (node (lf 22542605918217) (lf 136349911810076) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858300559) (lf 1008923971792142422) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211053) (lf 7231970430594467725324) (lf 7584211053) (lf 7584211053))) (node (node (lf 5301739535) (lf 954870334929666092) (lf 5301739535) (lf 5301739535)) (node (lf 3020234769) (lf 136350985551916) (lf 3020234769) (lf 3020234769)) (node (lf 51132995625029) (lf 122609103093796) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114361) (lf 9002893894868871446548) (lf 16712114361) (lf 16712114361))) (node (node (lf 14429642899) (lf 774698308261478416) (lf 14429642899) (lf 14429642899)) (node (lf 31339638497305) (lf 1135023662652096564) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725718605853) (lf 945866978798223434) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058960071049438) (lf 15838576676) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 8117414157133615890572) (lf 1135001672419213336) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630279) (lf 119852807848008) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 8117333079141820743688) (lf 1990851) (lf 1990851)) (node (lf 3244337) (lf 7674737348549831868472) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79791760605864921497911300) (lf 3342701) (lf 120960372670546) (lf 79791760605864921497911300)) (node (lf 11611234443) (lf 8043744272225569259548) (lf 11611234443) (lf 11611234443)) (node (lf 62127843434573) (lf 990866691188293640) (lf 62127843434573) (lf 62127843434573)) (node (lf 16309182643) (lf 114358605185036) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907356971112272592904) (lf 622659) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1089973376418857106) (lf 7822347323339725979692) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134705007206597) (lf 11140849702) (lf 134705007206597) (lf 134705007206597)) (node (lf 2072701) (lf 8707854076080038838292) (lf 2072701) (lf 2072701))) (node (node (lf 3959660571) (lf 9664299024) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393267) (lf 117660227125306) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103322218715) (lf 1062972121699680338) (lf 139103322218715) (lf 139103322218715)) (node (lf 3285391) (lf 114360618450986) (lf 3285391) (lf 3285391))) (node (node (lf 1269903) (lf 14227767320) (lf 1269903) (lf 1269903)) (node (lf 44535120453641) (lf 119854284357704) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 7674692286165279014920) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 129754720993336) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 129754989428796) (lf 1335431)) (node (lf 417827) (lf 1008926169741606936) (lf 417827) (lf 417827)) (node (lf 44535388921925) (lf 119854284357708) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943787) (lf 8707854069482969071624) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 3441021) (lf 11476885643) (lf 11476885643)) (node (lf 3020201997) (lf 11275206696) (lf 3020201997) (lf 3020201997)) (node (lf 15034097870) (lf 122605478903828) (lf 15034097870) (lf 15034097870)) (node (lf 138554908754132) (lf 93468420816916) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 14161191059) (lf 1008926176385433690) (lf 14161191059) (lf 14161191059)) (node (lf 64324987297813) (lf 589876) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 14966734898) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224522429) (lf 846777889042399268) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51131384569877) (lf 9298086833846011674640) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399599773) (lf 15033172044) (lf 103916399599773) (lf 103916399599773)) (node (lf 1843423) (lf 6789068426640514777096) (lf 1843423) (lf 1843423)) (node (lf 3244315) (lf 8117459203021131530290) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630814725) (lf 3473751) (lf 9002956971651933814852) (lf 4630814725)) (node (lf 11342766215) (lf 85769423585308) (lf 11342766215) (lf 11342766215)) (node (lf 59929625468997) (lf 981897975981359182) (lf 59929625468997) (lf 59929625468997)) (node (lf 138554371817644) (lf 7674611223571009454092) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 95118293049483) (lf 1335320) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062952877763674252) (lf 1135001672419278892) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 133605361361107) (lf 14966489108) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577650871) (lf 8707691946493453205524) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670533) (lf 7895909104260166680592) (lf 117108525670533) (lf 117108525670533)) (node (lf 828762948696850582) (lf 116553870311476) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956933029609626) (lf 936856481008582724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974943) (lf 13153894436) (lf 974943) (lf 974943))) (node (node (lf 103914654638221) (lf 954848888546885656) (lf 103914654638221) (lf 103914654638221)) (node (lf 1663171) (lf 119861129461846) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 909801896485879816) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 103366441533496) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 8707800062571324244042) (lf 13355786375)) (node (lf 2751766537) (lf 954848888547278876) (lf 2751766537) (lf 2751766537)) (node (lf 131405532717255) (lf 9298276023513268551766) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 8707709956493916209164) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892722831) (lf 1335348) (lf 13892722831) (lf 13892722831)) (node (lf 167128720539664) (lf 954857684640268332) (lf 167128720539664) (lf 167128720539664)) (node (lf 46734814781461) (lf 778276) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615707) (lf 8117477200926966628372) (lf 8389615707) (lf 8389615707))) (node (node (lf 963870385950048390) (lf 79169669464080) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136901614297257) (lf 12214435894) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057741) (lf 990902975072010314) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658067553) (lf 97867675353126) (lf 8658067553) (lf 8658067553))) (node (node (lf 778273) (lf 5100699672) (lf 778273) (lf 778273)) (node (lf 98530627489893313900199942) (lf 963883575726948424) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693637) (lf 7453286321284087955464) (lf 7315693637) (lf 7315693637)) (node (lf 3424565) (lf 8117477220718175928376) (lf 3424565) (lf 3424565)))) (node (node (node (lf 92368171745412) (lf 3506545) (lf 129757136912476) (lf 92368171745412)) (node (lf 12550758539) (lf 8265123215508996046876) (lf 12550758539) (lf 12550758539)) (node (lf 44535523123217) (lf 122604942032908) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727597867061) (lf 129751768203276) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 88520417976457) (lf 14362894422) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325255864371) (lf 9150512896649229615148) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653364932) (lf 1004413778987139114) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329235005) (lf 11140382756) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361555) (lf 136349106503696) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109995) (lf 138550948364346) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766813) (lf 15838576735) (lf 139103053766813) (lf 139103053766813)) (node (lf 3350935) (lf 7305739413381651562546) (lf 3350935) (lf 3350935))) (node (node (lf 1826959) (lf 917528) (lf 1826959) (lf 1826959)) (node (lf 1477224663142137864) (lf 981897974504865868) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 15503777959) (lf 107761266884616) (lf 15503777959) (lf 15503777959)) (node (lf 3260741) (lf 9003074058645175894072) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 8707746011679214305340) (lf 90117)) (node (lf 6509830173) (lf 7516782616) (lf 6509830173) (lf 6509830173)) (node (lf 99739700883462732043010058) (lf 963886874261880908) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16644882600) (lf 7674755336560062316552) (lf 16644882600) (lf 16644882600))) (node (node (lf 2885787659) (lf 3342709) (lf 2885787659) (lf 2885787659)) (node (lf 3020251173) (lf 11274715176) (lf 3020251173) (lf 3020251173)) (node (lf 62127843418185) (lf 1004411577950584844) (lf 62127843418185) (lf 62127843418185)) (node (lf 112434676557187077582258228) (lf 801722100888141844) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 936828446616682632) (lf 1597552) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987412517) (lf 8265105209906579554348) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269653250196) (lf 990885382885965866) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139105067245805) (lf 11408850980) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698111123) (lf 1008885487811231760) (lf 14698111123) (lf 14698111123)) (node (lf 1126003273486385306) (lf 14227767368) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1135030266232520916) (lf 1062970465587028060) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3326221) (lf 8707691962986127622194) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3539279) (lf 108864805060676) (lf 1597587)) (node (lf 88255274414894044227608610) (lf 774704901304713244) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 59928551710789) (lf 1135030259721961548) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 81373255860236) (lf 1941613) (lf 1941613))) (node (node (lf 42333143932939) (lf 3408255) (lf 42333143932939) (lf 42333143932939)) (node (lf 33538124849165) (lf 1008898683024703528) (lf 33538124849165) (lf 33538124849165)) (node (lf 15034097808) (lf 828743701672427540) (lf 15034097808) (lf 15034097808)) (node (lf 8121147479) (lf 7674647256766074994708) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161436819) (lf 9663873040) (lf 14161436819) (lf 14161436819)) (node (lf 93694038668630720082395158) (lf 14630469684) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733439179) (lf 14966784056) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345131228) (lf 12348489764) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663780156267462668) (lf 963849492611383312) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138551150198956) (lf 119860592590926) (lf 138551150198956) (lf 138551150198956)) (node (lf 12986944728738600452128) (lf 7674512142180183867400) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3490077) (lf 7748569357542543196210) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 9003002007648207601732) (lf 13221601413)) (node (lf 15503646887) (lf 10469605404) (lf 15503646887) (lf 15503646887)) (node (lf 100344827939109294114947084) (lf 963886876006727764) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211047) (lf 8707664920497642422284) (lf 7584211047) (lf 7584211047))) (node (node (lf 6346382602072256233604) (lf 13087604776) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040419471) (lf 11543314476) (lf 16040419471) (lf 16040419471)) (node (lf 133605361344659) (lf 122607492284452) (lf 133605361344659) (lf 133605361344659)) (node (lf 1693423836756623416) (lf 9002857866071852417044) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 116558702747780) (lf 774698304234946576) (lf 116558702747780) (lf 116558702747780)) (node (lf 1515577) (lf 954876376337989684) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 990899676537126980) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105567) (lf 1098987168514752548) (lf 2105567) (lf 2105567))) (node (node (lf 121508719730837) (lf 11274616856) (lf 121508719730837) (lf 121508719730837)) (node (lf 97926090784102505085681668) (lf 15033303136) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106994141370981130044981282) (lf 1098953083654012936) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162411) (lf 7453367412465659838520) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 115462680232016) (lf 13356032135)) (node (lf 11342766217) (lf 1116978477548535836) (lf 11342766217) (lf 11342766217)) (node (lf 8191291231262545068174) (lf 666607518017028104) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 8707745985290935238668) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 13087752250) (lf 1187857) (lf 1187857)) (node (lf 92487031319405306755432466) (lf 927836086473424940) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135043605) (lf 1004396186532397094) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599003) (lf 9002947938064399990804) (lf 16980599003) (lf 16980599003))) (node (node (lf 84626873552489231146975240) (lf 79172353818640) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94902964506261946789871642) (lf 981884780365316150) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718556701) (lf 13959422032) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050849) (lf 114360350015526) (lf 17249050849) (lf 17249050849))) (node (node (lf 778263) (lf 138546787024920) (lf 778263) (lf 778263)) (node (lf 1035945575865442498) (lf 1008922871206674504) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892455) (lf 6936804508817045258248) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 8117504242315940200504) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 111063291478076) (lf 1106053)) (node (lf 10805813393) (lf 136347495530520) (lf 10805813393) (lf 10805813393)) (node (lf 129207314800843) (lf 1135023662652096588) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742763) (lf 7748569334452799012872) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033517067) (lf 3449251) (lf 5033517067) (lf 5033517067)) (node (lf 33538124898341) (lf 11274879016) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843418129) (lf 1004417075508805644) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104933028083) (lf 891794094777729044) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1812111379) (lf 123156241842248) (lf 1812111379) (lf 1812111379)) (node (lf 64325524332597) (lf 9298167914032467279916) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804116164807) (lf 1004406082942500914) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067180221) (lf 882803388063301668) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8043618171440365453450) (lf 981863889644388368) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 917576) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135028616763703452) (lf 7231754255613330292744) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3293461) (lf 7674692309255023198258) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483101701) (lf 3227987) (lf 8707773037675025088580) (lf 2483101701)) (node (lf 1368103) (lf 7822194192156302082076) (lf 1368103) (lf 1368103)) (node (lf 59928551710733) (lf 954876378217087054) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930605) (lf 828739301008506892) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42334217805837) (lf 10939924496) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460059277) (lf 11543150636) (lf 103915460059277) (lf 103915460059277)) (node (lf 102157552558725185994768402) (lf 1004411578487455764) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130791) (lf 6936804515414115024916) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190542357) (lf 1008885487810838544) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 16912449588) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 1004413780195098684) (lf 121510733373595) (lf 121510733373595)) (node (lf 9335178535360133824700) (lf 936852081955274788) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121506572230805) (lf 981863891120898064) (lf 121506572230805) (lf 121506572230805)) (node (lf 516151) (lf 138552290541646) (lf 516151) (lf 516151)) (node (lf 141302345474257) (lf 747672307484622856) (lf 141302345474257) (lf 141302345474257)) (node (lf 3490079) (lf 120958225186866) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764803079) (lf 3244381) (lf 114362497499206) (lf 4764803079)) (node (lf 1384489) (lf 119857237147676) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 8265123247394833252438) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 101164465455116) (lf 16040911055) (lf 16040911055))) (node (node (lf 774704907278172292) (lf 927836092177694764) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 15973302414) (lf 117659287601196) (lf 15973302414) (lf 15973302414)) (node (lf 8929206032956583854226) (lf 122608700391460) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130745) (lf 107762072190996) (lf 16712130745) (lf 16712130745))) (node (node (lf 5838659591) (lf 774698305845559312) (lf 5838659591) (lf 5838659591)) (node (lf 31339772715033) (lf 981901273039798324) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398294557) (lf 13288333382) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 1062963868517138468) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615939732) (lf 94563100622872) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14228693186) (lf 113254932774984) (lf 14228693186) (lf 14228693186)) (node (lf 1990891) (lf 7453250292487068925960) (lf 1990891) (lf 1990891)) (node (lf 3309867) (lf 8117450199120411656248) (lf 3309867) (lf 3309867)))) (node (node (node (lf 22541666230281) (lf 3178861) (lf 8707854109065387671632) (lf 22541666230281)) (node (lf 10994736873683535806474) (lf 8265096193911231774748) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1712209) (lf 9127321608) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 111060070252556) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361882121) (lf 1597512) (lf 44531361882121) (lf 44531361882121)) (node (lf 837769598262853778) (lf 1008900880974053420) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704470319301) (lf 1004413778718703654) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846250203) (lf 120956211920916) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428900450345598984) (lf 102264245534736) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 94905178124557991190806554) (lf 12482838586) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 105181121531399715726983196) (lf 14966997074) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3187075) (lf 8707709972986590625834) (lf 3187075) (lf 3187075))) (node (node (lf 1319055) (lf 102259682131992) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 1008923970718318664) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2023655) (lf 101164197019656) (lf 2023655) (lf 2023655)) (node (lf 3506491) (lf 8117513249515194957880) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 8707800054874742849596) (lf 1597573)) (node (lf 303139) (lf 981901273039798296) (lf 303139) (lf 303139)) (node (lf 1053955576127045770) (lf 1117010363385823308) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726091) (lf 120955406614536) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723179) (lf 117659019165736) (lf 59927477723179) (lf 59927477723179)) (node (lf 62128917192721) (lf 1062972117002059788) (lf 62128917192721) (lf 62128917192721)) (node (lf 1135043461982863572) (lf 1098959680723779604) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10134659219) (lf 10939662412) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 12482723892) (lf 33538661720085) (lf 33538661720085)) (node (lf 999917328870719638) (lf 1004417078058942514) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304224719037) (lf 11945787428) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51129505521685) (lf 7896134284241535614992) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723570810925) (lf 14227767372) (lf 68723570810925) (lf 68723570810925)) (node (lf 778331) (lf 6124985639985762959368) (lf 778331) (lf 778331)) (node (lf 3424537) (lf 8707746006181656166450) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 9002947964452679057476) (lf 4630618117)) (node (lf 10846928731713944436742) (lf 85767007666204) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 59929625501773) (lf 9150548944137946316878) (lf 59929625501773) (lf 59929625501773)) (node (lf 110016824868412175078228012) (lf 1062926485121433612) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 81000834017453136398098436) (lf 1008895936393117712) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103365704237196) (lf 981879282806980652) (lf 103365704237196) (lf 103365704237196)) (node (lf 120410953392339) (lf 945837291984273428) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880247) (lf 7748461254658811691028) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840614172431630340) (lf 702640710196887568) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 100617327796375) (lf 123151745351732) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 14966816828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 1098981670956531748) (lf 1007735) (lf 1007735))) (node (node (lf 88521223348365) (lf 10469212184) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 14227996756) (lf 680003) (lf 680003)) (node (lf 1153045214564941984) (lf 846751500763168776) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227941) (lf 7231970454783723536440) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 134153707094086) (lf 9597689991)) (node (lf 2751782921) (lf 138548935098396) (lf 2751782921) (lf 2751782921)) (node (lf 131405666967751) (lf 9298167937122211463254) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194641) (lf 7453331359479384997900) (lf 7584194641) (lf 7584194641))) (node (node (lf 5301723143) (lf 963877534184423468) (lf 5301723143) (lf 5301723143)) (node (lf 7583670313) (lf 138550008840236) (lf 7583670313) (lf 7583670313)) (node (lf 64327672045651) (lf 114355585286180) (lf 64327672045651) (lf 64327672045651)) (node (lf 17249018041) (lf 108861583835156) (lf 17249018041) (lf 17249018041))) (node (node (lf 12282159239) (lf 9150359758868735950864) (lf 12282159239) (lf 12282159239)) (node (lf 66524279119913) (lf 1008923970718318644) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332555767885) (lf 1004418179181199434) (lf 53332555767885) (lf 53332555767885)) (node (lf 2105473) (lf 16375513124) (lf 2105473) (lf 2105473))) (node (node (lf 270363) (lf 102258474123288) (lf 270363) (lf 270363)) (node (lf 47834058006599) (lf 123151745384520) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990819) (lf 8707628889501600137224) (lf 1990819) (lf 1990819)) (node (lf 3162419) (lf 108863999754296) (lf 3162419) (lf 3162419)))) (node (node (node (lf 92918464454791) (lf 3285391) (lf 129756465823826) (lf 92918464454791)) (node (lf 15772000427) (lf 8265105201110486532124) (lf 15772000427) (lf 15772000427)) (node (lf 44535523155985) (lf 666609717040283660) (lf 44535523155985) (lf 44535523155985)) (node (lf 9224480056519836713138) (lf 8117504218126684389388) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724190736521) (lf 1597516) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538930286643) (lf 7896134299634698403884) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510330671253) (lf 14966636582) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926889558125) (lf 9003001981259928535060) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107144219) (lf 116557896908816) (lf 6107144219) (lf 6107144219)) (node (lf 103916399583387) (lf 123157785346106) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890977949) (lf 1099000918718709842) (lf 123709890977949) (lf 123709890977949)) (node (lf 3293443) (lf 8707800044979138199594) (lf 3293443) (lf 3293443))) (node (node (lf 1826971) (lf 14362001432) (lf 1826971) (lf 1826971)) (node (lf 44535120437257) (lf 123152819290184) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 103363220307976) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 134152767569976) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 134153036005436) (lf 1597575)) (node (lf 1368227) (lf 119854284357656) (lf 1368227) (lf 1368227)) (node (lf 51132727140427) (lf 1117012562409111628) (lf 51132727140427) (lf 51132727140427)) (node (lf 16846250187) (lf 9003074032256896827400) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624369291) (lf 3506557) (lf 13624369291) (lf 13624369291)) (node (lf 7315234853) (lf 136350717116456) (lf 7315234853) (lf 7315234853)) (node (lf 123159329751184) (lf 747678908379611156) (lf 123159329751184) (lf 123159329751184)) (node (lf 138555110105300) (lf 6789203541226405904404) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 12013723795) (lf 123156241973344) (lf 12013723795) (lf 12013723795)) (node (lf 93089501971846011145191444) (lf 622644) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1794139) (lf 1062972119552196658) (lf 1794139) (lf 1794139)) (node (lf 139104664527069) (lf 882806686598234148) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51131384569869) (lf 7896161305839299887120) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021037) (lf 917580) (lf 139100906021037) (lf 139100906021037)) (node (lf 1827035) (lf 6936642379230459625480) (lf 1827035) (lf 1827035)) (node (lf 3375389) (lf 9002902918560800620594) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3539287) (lf 120959433146436) (lf 9463472261)) (node (lf 15503532199) (lf 100066027552796) (lf 15503532199) (lf 15503532199)) (node (lf 51132458639373) (lf 1117005965339525198) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906717868) (lf 93467883945996) (lf 15906717868) (lf 15906717868))) (node (node (lf 86321394720901) (lf 1597464) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062952877763674252) (lf 100067101294636) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 120410819158163) (lf 990873288258060308) (lf 120410819158163) (lf 120410819158163)) (node (lf 2039929) (lf 9002839851673342902292) (lf 2039929) (lf 2039929))) (node (node (lf 85771907383428) (lf 6346436645261274316816) (lf 85771907383428) (lf 85771907383428)) (node (lf 1107986675685277862) (lf 119852807847988) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956382669815962) (lf 1004417079266902084) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 1062957271447273508) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506840682637) (lf 981870486713761816) (lf 121506840682637) (lf 121506840682637)) (node (lf 1728707) (lf 123159664394326) (lf 1728707) (lf 1728707)) (node (lf 876645) (lf 936823494652755976) (lf 876645) (lf 876645)) (node (lf 3162407) (lf 8117414170323392626744) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 120959835799626) (lf 11208351879)) (node (lf 31338833158153) (lf 963856087936237596) (lf 31338833158153) (lf 31338833158153)) (node (lf 113813078204559) (lf 1008926170815397978) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 7453367388276404027404) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171595) (lf 548916) (lf 1171595) (lf 1171595)) (node (lf 1369155862324903952) (lf 963864884029227052) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 64327135158293) (lf 1826852) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615675) (lf 8707773011286746021908) (lf 8389615675) (lf 8389615675))) (node (node (lf 31337759301653) (lf 79169937899536) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416630952) (lf 116560447045686) (lf 12416630952) (lf 12416630952)) (node (lf 53332555702301) (lf 1062960569982378058) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658034801) (lf 7674674288259443916838) (lf 8658034801) (lf 8658034801))) (node (node (lf 221207) (lf 116553870114840) (lf 221207) (lf 221207)) (node (lf 98531217785703672605851654) (lf 981897974504865864) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 7674647250169005228040) (lf 7315693605) (lf 7315693605)) (node (lf 3359031) (lf 8707773031077955321912) (lf 3359031) (lf 3359031)))) (node (node (node (lf 92368641532038) (lf 3178869) (lf 134155183489116) (lf 92368641532038)) (node (lf 15772115115) (lf 9298140883638609985564) (lf 15772115115) (lf 15772115115)) (node (lf 62128917192783) (lf 1004396184787566604) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528306044981) (lf 134149814779916) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 114908697043081) (lf 14631329882) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538661834789) (lf 7896161321232462676012) (lf 33538661834789) (lf 33538661834789)) (node (lf 990909030104334484) (lf 936842187357421610) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68726792364093) (lf 990883183660941348) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361547) (lf 138548129792016) (lf 10537361547) (lf 10537361547)) (node (lf 138001260044443) (lf 102259682246714) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103322218709) (lf 15839518828) (lf 139103322218709) (lf 139103322218709)) (node (lf 3211529) (lf 7453313365971596410930) (lf 3211529) (lf 3211529))) (node (node (lf 999887088542466190) (lf 16643981336) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1663051) (lf 1008919572671742028) (lf 1663051) (lf 1663051)) (node (lf 16711999657) (lf 9002893888271801679880) (lf 16711999657) (lf 16711999657)) (node (lf 3293509) (lf 7453367414664683094076) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 9002893916859104002108) (lf 155653)) (node (lf 2214797329) (lf 116553870311448) (lf 2214797329) (lf 2214797329)) (node (lf 99740291179273090748661770) (lf 981901273039798348) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2031784) (lf 111059801817096) (lf 2031784) (lf 2031784))) (node (node (lf 5033271307) (lf 3252619) (lf 5033271307) (lf 5033271307)) (node (lf 4094009387) (lf 92363808997416) (lf 4094009387) (lf 4094009387)) (node (lf 44535388905489) (lf 909804095509356556) (lf 44535388905489) (lf 44535388905489)) (node (lf 112434528969722038816768052) (lf 828743699055018004) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 936836693155233932) (lf 16644595832) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 64324987412501) (lf 9298122878036193493036) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 1062972119015325738) (lf 1761367) (lf 1761367)) (node (lf 139105067245789) (lf 1062942977795899428) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550627467) (lf 79172353982480) (lf 12550627467) (lf 12550627467)) (node (lf 1126002723126591642) (lf 14362001480) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1008927827197329564) (lf 6567671468958578475016) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3457297) (lf 9002839868166017318962) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 7674755369545411149892) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 94568469331996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 42336231399437) (lf 1135043453861691468) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722712141) (lf 8117234002149041668108) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 24740957921293) (lf 3441023) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477723173) (lf 1134999473396514856) (lf 59927477723173) (lf 59927477723173)) (node (lf 1728595) (lf 882786897200971796) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 97866467393556) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 79169669234704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 15033172020) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139091) (lf 882808887433527356) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345131196) (lf 990893079265738788) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85837127663781805736230924) (lf 9150548910053085855760) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138551150198940) (lf 123159127523406) (lf 138551150198940) (lf 138551150198940)) (node (lf 12987084341976450695200) (lf 81372987424776) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522845) (lf 114361155321906) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 9003074065242245660740) (lf 13221666949)) (node (lf 15503515783) (lf 113260167282716) (lf 15503515783) (lf 15503515783)) (node (lf 1695823) (lf 8265123246295321624660) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 6936804511016068513804) (lf 7584211023) (lf 7584211023))) (node (node (lf 702640716170477700) (lf 11544059948) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040386703) (lf 11543347244) (lf 16040386703) (lf 16040386703)) (node (lf 8929206034056162730178) (lf 101161445556260) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1693423836756607032) (lf 7305793440084505690132) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 1237015) (lf 6715389541134645952528) (lf 1237015) (lf 1237015)) (node (lf 31339772813353) (lf 1008919572671742004) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555816989) (lf 1062957271447494724) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056439) (lf 1062960569982205988) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730829) (lf 94561490010136) (lf 121508719730829) (lf 121508719730829)) (node (lf 97926681079912863791333380) (lf 138553498501216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 7674593206973476683784) (lf 1925351) (lf 1925351)) (node (lf 3195179) (lf 7674728341350577111096) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7305658333200028598407) (lf 3228003) (lf 120960238452816) (lf 7305658333200028598407)) (node (lf 12416524425) (lf 1134992876326453276) (lf 12416524425) (lf 12416524425)) (node (lf 8781650092566125297806) (lf 1004384089891045384) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662547) (lf 7674737324360576057356) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973581) (lf 589859) (lf 1140973581) (lf 1140973581)) (node (lf 102816619585683) (lf 954857684640301100) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510330785989) (lf 1004400584578973734) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980598971) (lf 115458653700116) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330320810210796666888) (lf 100065222246416) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 94905178124558541550665770) (lf 1008906378532192310) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718491165) (lf 14966980688) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249018081) (lf 101166478721066) (lf 17249018081) (lf 17249018081))) (node (node (lf 86441664369572614215221262) (lf 12214255640) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 963883583311200390) (lf 116555749425224) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7986798663) (lf 7231952413996934955016) (lf 7986798663) (lf 7986798663)) (node (lf 3359035) (lf 8707800052675719594040) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 8117477222917199183932) (lf 1138821)) (node (lf 15100813469) (lf 138546787221528) (lf 15100813469) (lf 15100813469)) (node (lf 120410416439435) (lf 981902372551442508) (lf 120410416439435) (lf 120410416439435)) (node (lf 7181262891) (lf 114358336749576) (lf 7181262891) (lf 7181262891))) (node (node (lf 9597722763) (lf 3506553) (lf 9597722763) (lf 9597722763)) (node (lf 24741897609229) (lf 11274911784) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192777) (lf 1004418175020449804) (lf 62128917192777) (lf 62128917192777)) (node (lf 136905641320661) (lf 936830091722522644) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3422724115) (lf 116559171977292) (lf 3422724115) (lf 3422724115)) (node (lf 31339638464533) (lf 12214255668) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 1004410480989077554) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067049149) (lf 891810587452260388) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1286173) (lf 1008885487811264528) (lf 1286173) (lf 1286173)) (node (lf 68723570860077) (lf 16643981384) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135030266232471708) (lf 7674476113383164837896) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3326229) (lf 103366038880306) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3277139) (lf 114362363281476) (lf 4630585349)) (node (lf 30239321546759) (lf 8264916049926136627228) (lf 30239321546759) (lf 30239321546759)) (node (lf 51132727140421) (lf 8043744299713359953998) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129722466349) (lf 846753699786424332) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 81000834017446539126980612) (lf 13087408144) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884139) (lf 94563100688428) (lf 130304812884139) (lf 130304812884139)) (node (lf 102158438002440724053245970) (lf 909808494965243924) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130775) (lf 7231952420594004721684) (lf 16712130775) (lf 16712130775))) (node (node (lf 29138736029701) (lf 79172353589264) (lf 29138736029701) (lf 29138736029701)) (node (lf 101717107957911) (lf 5100863540) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855819) (lf 936852082962071612) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872510601273245884) (lf 12616957988) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 103914386186381) (lf 1008885488885170192) (lf 103914386186381) (lf 103914386186381)) (node (lf 565315) (lf 117661971955796) (lf 565315) (lf 565315)) (node (lf 123709890896033) (lf 765686706262540296) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522847) (lf 129754318340146) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617368583) (lf 3277149) (lf 9002947965552190685254) (lf 2617368583)) (node (lf 2751782949) (lf 123155772080156) (lf 2751782949) (lf 2751782949)) (node (lf 114912858300615) (lf 981902374027870294) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958119) (lf 8707691942095406694412) (lf 1958119) (lf 1958119))) (node (node (lf 774704907479523460) (lf 927848737165393964) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15973269646) (lf 123156845821996) (lf 15973269646) (lf 15973269646)) (node (lf 8929206034056095482002) (lf 122608834625572) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018101) (lf 8117450179329202356244) (lf 17249018101) (lf 17249018101))) (node (node (lf 5838921751) (lf 7600833256674315042832) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136297) (lf 1008922871206674484) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605901) (lf 14966898758) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023647) (lf 1098992666072973348) (lf 2023647) (lf 2023647))) (node (node (lf 8117414157133615939724) (lf 927836086473162776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13222035588) (lf 116553870311496) (lf 13222035588) (lf 13222035588)) (node (lf 1925315) (lf 7674611221371986198536) (lf 1925315) (lf 1925315)) (node (lf 3326251) (lf 8707746009480191049784) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40133852274697) (lf 3244397) (lf 9003002014245277368400) (lf 40133852274697)) (node (lf 90068884532266470469812234) (lf 954848890426392604) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535523156041) (lf 9127583752) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846315731) (lf 8117477196528920117260) (lf 16846315731) (lf 16846315731))) (node (node (lf 5435957261) (lf 622627) (lf 5435957261) (lf 5435957261)) (node (lf 1089973376620322978) (lf 94565516804140) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 117112149942421) (lf 945847187588923430) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846250171) (lf 129752305074196) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345582600) (lf 837748700360425488) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103916399648939) (lf 12482871354) (lf 103916399648939) (lf 103916399648939)) (node (lf 105181121517887267174711324) (lf 990907373118521426) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3219847) (lf 7674728333653995716650) (lf 3219847) (lf 3219847))) (node (node (lf 1826977) (lf 589848) (lf 1826977) (lf 1826977)) (node (lf 44535120453701) (lf 117655261069384) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892551) (lf 9002839845076273135624) (lf 1892551) (lf 1892551)) (node (lf 3522875) (lf 9002956965054864048184) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 9002947960054632546364) (lf 1138823)) (node (lf 319523) (lf 1008922871206674456) (lf 319523) (lf 319523)) (node (lf 1053962173196812426) (lf 1135024762163740748) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906726059) (lf 129751499767816) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964941) (lf 119858042454056) (lf 59926403964941) (lf 59926403964941)) (node (lf 101553901283135817486237712) (lf 1099000914021089292) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 138555110105330) (lf 7231871355800711905300) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 10403094675) (lf 1008922875703066708) (lf 10403094675) (lf 10403094675)) (node (lf 64325524299813) (lf 102259413696564) (lf 64325524299813) (lf 64325524299813)) (node (lf 1108007568553951382) (lf 1004418177570586674) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224653533) (lf 1062947375842476068) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 33537050976269) (lf 8265069165716397735952) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810909) (lf 14362001484) (lf 68723570810909) (lf 68723570810909)) (node (lf 778327) (lf 6272559592575707807752) (lf 778327) (lf 778327)) (node (lf 3490073) (lf 9002893911361545863218) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3408215) (lf 115461874925636) (lf 2483200005)) (node (lf 10847144904496058220550) (lf 963856087936040988) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 51132727140365) (lf 9298122896727891165262) (lf 51132727140365) (lf 51132727140365)) (node (lf 139104127639725) (lf 6789167508031340363788) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 86321394720907) (lf 94568939094040) (lf 86321394720907) (lf 86321394720907)) (node (lf 129754989961386) (lf 1008900880973856812) (lf 129754989961386) (lf 129754989961386)) (node (lf 133605092925651) (lf 1004418175557320724) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577781975) (lf 101165002326036) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980840616371454885892) (lf 85771570872336) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135801968418983) (lf 7516782644) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 990895278490615868) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007711) (lf 891820483057057828) (lf 1007711) (lf 1007711))) (node (node (lf 103914654638229) (lf 85766739034136) (lf 103914654638229) (lf 103914654638229)) (node (lf 1614019) (lf 136353669906516) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005126304) (lf 882780298319003656) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3260709) (lf 7453331383668640809016) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 114362765934666) (lf 10134560903)) (node (lf 31338833174537) (lf 954848888547246108) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912858267791) (lf 1117010363386036310) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161132323242064) (lf 7674692288364302270476) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9731956871) (lf 1135014320024813612) (lf 9731956871) (lf 9731956871)) (node (lf 7583670289) (lf 94563100852268) (lf 7583670289) (lf 7583670289)) (node (lf 51132995624981) (lf 115455096930340) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153058410315284664) (lf 9002902902068126203924) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429642887) (lf 819734300642934800) (lf 14429642887) (lf 14429642887)) (node (lf 66524279119897) (lf 123152819290164) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725987057749) (lf 13556768842) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067577) (lf 1098999263142838308) (lf 8658067577) (lf 8658067577))) (node (node (lf 270359) (lf 426008) (lf 270359) (lf 270359)) (node (lf 56630687899719) (lf 7516815432) (lf 56630687899719) (lf 56630687899719)) (node (lf 1089999768120737954) (lf 6789203534629336137736) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3309875) (lf 9002902921859335503928) (lf 3309875) (lf 3309875)))) (node (node (node (lf 92918464454789) (lf 3457393) (lf 134154512400466) (lf 92918464454789)) (node (lf 102815948431499) (lf 963856089681149980) (lf 102815948431499) (lf 102815948431499)) (node (lf 53331750412361) (lf 1004384090159480844) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 8707800028486463782924) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059469) (lf 13826023502) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638579237) (lf 8265069181109560524844) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206549) (lf 1004400584847409194) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329366109) (lf 9003074038853966594068) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107389979) (lf 123154966773776) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393259) (lf 12483166266) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766869) (lf 14764728412) (lf 139103053766869) (lf 139103053766869)) (node (lf 3318163) (lf 129753781469226) (lf 3318163) (lf 3318163))) (node (node (lf 1237135) (lf 14630469656) (lf 1237135) (lf 1237135)) (node (lf 1477224663142154308) (lf 954876376337989708) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16577781959) (lf 9002857859474782650376) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 8707854095871248138296) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 8707854098070271393852) (lf 1204363)) (node (lf 1400995) (lf 123152819290136) (lf 1400995) (lf 1400995)) (node (lf 59928820162635) (lf 1135026961187029068) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846250155) (lf 6567707499954620760076) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 3539325) (lf 13624500363) (lf 13624500363)) (node (lf 4094009357) (lf 138549740404776) (lf 4094009357) (lf 4094009357)) (node (lf 14027440272) (lf 765693306889125908) (lf 14027440272) (lf 14027440272)) (node (lf 2023543) (lf 6936777493816350752788) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 702640708586242064) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 13825065012) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133398278219) (lf 1099000916571226162) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527037) (lf 891813885987192868) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85835946946058649289785356) (lf 954842293356625936) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139100906021021) (lf 16643981388) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827031) (lf 7231790284410349322248) (lf 1827031) (lf 1827031)) (node (lf 3391773) (lf 111062620389426) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 129755526299716) (lf 10000343173)) (node (lf 100616656707719) (lf 819740899189112860) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928551661581) (lf 1135020364117442638) (lf 59928551661581) (lf 59928551661581)) (node (lf 138554371817644) (lf 8707628891700623392780) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 95117487743109) (lf 878296495806578716) (lf 95117487743109) (lf 95117487743109)) (node (lf 129754989961356) (lf 7600878308063751618604) (lf 129754989961356) (lf 129754989961356)) (node (lf 133604958691475) (lf 1099000914557960212) (lf 133604958691475) (lf 133604958691475)) (node (lf 13872528070710259515448) (lf 7674692292762348781588) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 116558702747794) (lf 92368640737296) (lf 116558702747794) (lf 116558702747794)) (node (lf 1107986675685277846) (lf 123151745384500) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1810525) (lf 945863680263340100) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 1098986069003108388) (lf 2105595) (lf 2105595))) (node (node (lf 121508719763613) (lf 1008892084880637976) (lf 121508719763613) (lf 121508719763613)) (node (lf 1613893) (lf 123159932829786) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 9127100424) (lf 942181) (lf 942181)) (node (lf 3211559) (lf 8707709980683172020280) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 129755928952906) (lf 13355835527)) (node (lf 3825541129) (lf 981870486714155036) (lf 3825541129) (lf 3825541129)) (node (lf 131405532717199) (lf 9150593986731289870426) (lf 131405532717199) (lf 131405532717199)) (node (lf 8255332403) (lf 7674728317161321299980) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892706443) (lf 1597492) (lf 13892706443) (lf 13892706443)) (node (lf 1466419) (lf 981879282807144492) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 120952655151140) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255135803) (lf 114359142055956) (lf 8255135803) (lf 8255135803))) (node (node (lf 31337759301641) (lf 927820693310439440) (lf 31337759301641) (lf 31337759301641)) (node (lf 16644513974) (lf 12214730806) (lf 16644513974) (lf 16644513974)) (node (lf 68725987057693) (lf 1062972121162809418) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034785) (lf 101166210285606) (lf 8658034785) (lf 8658034785))) (node (node (lf 221199) (lf 117653515960344) (lf 221199) (lf 221199)) (node (lf 98531217821732469624815622) (lf 1008919572671742024) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 97865662087176) (lf 7852564549) (lf 7852564549)) (node (lf 3408183) (lf 9002920936257845018680) (lf 3408183) (lf 3408183)))) (node (node (node (lf 92368641532036) (lf 3228021) (lf 134156257230956) (lf 92368641532036)) (node (lf 15771984011) (lf 9298167905236374257692) (lf 15771984011) (lf 15771984011)) (node (lf 53331750412305) (lf 1004400582834143244) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528305913909) (lf 8707854071681992327180) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114909770817677) (lf 15033720928) (lf 114909770817677) (lf 114909770817677)) (node (lf 33538661834773) (lf 8265096202707324796972) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098999269653364884) (lf 945849386612178986) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 114852675792889672658419804) (lf 828755793682972708) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550643867) (lf 79169938063376) (lf 12550643867) (lf 12550643867)) (node (lf 846779546229620890) (lf 954865381221662778) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709890928797) (lf 16375513151) (lf 123709890928797) (lf 123709890928797)) (node (lf 3178765) (lf 7674674294856513683506) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 5100863512) (lf 1318945) (lf 1318945)) (node (lf 50033081294923) (lf 113257214492748) (lf 50033081294923) (lf 50033081294923)) (node (lf 2031846) (lf 7453376393276635529224) (lf 2031846) (lf 2031846)) (node (lf 3342661) (lf 7674728343549600366652) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90119) (lf 3293511) (lf 108864268189756) (lf 90119)) (node (lf 6509830169) (lf 119852807847960) (lf 6509830169) (lf 6509830169)) (node (lf 99740291233316286277107722) (lf 1008922871206674508) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1925227) (lf 8117477194329896861704) (lf 1925227) (lf 1925227))) (node (node (lf 2885804043) (lf 3375481) (lf 2885804043) (lf 2885804043)) (node (lf 3020251149) (lf 100066832859176) (lf 3020251149) (lf 3020251149)) (node (lf 62128917192781) (lf 909804096918732812) (lf 62128917192781) (lf 62128917192781)) (node (lf 112434676543674628493180980) (lf 846758097832935444) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 936836693155233928) (lf 16913031292) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 33538930286629) (lf 8265123224305089069100) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104422856248672278) (lf 828760194346844210) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105067245757) (lf 828760191729549348) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698111115) (lf 927820693310636048) (lf 14698111115) (lf 14698111115)) (node (lf 1548349) (lf 14630469704) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811344028) (lf 6789032397843495747592) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3178773) (lf 7231970451485188653106) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 3162451) (lf 111063828348996) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 774704902646890524) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59929625469003) (lf 7896161339924160348238) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722662989) (lf 8707529812508821061644) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 42333143965709) (lf 3506559) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403915789) (lf 819749693805723692) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033618231379) (lf 1004410478975811604) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986667575) (lf 8707664924895688933396) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 954842291477086224) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 917556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439131) (lf 1004411581171810364) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513900345000124) (lf 1062950674377408548) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86322065875085) (lf 9298122862643030704144) (lf 86322065875085) (lf 86322065875085)) (node (lf 138551150084252) (lf 13825343566) (lf 138551150084252) (lf 138551150084252)) (node (lf 106390194929471084095471648) (lf 8707529810309797806088) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3359007) (lf 9002947954557074407474) (lf 3359007) (lf 3359007)))) (node (node (node (lf 882786900221427845) (lf 3539291) (lf 7674755370644922777670) (lf 882786900221427845)) (node (lf 127005875298439) (lf 116558702215196) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535523139655) (lf 9298140914424935563348) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 7305739392490930634764) (lf 16040943823) (lf 16040943823))) (node (node (lf 774698310208405636) (lf 13087637548) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11409866894) (lf 113261241024556) (lf 11409866894) (lf 11409866894)) (node (lf 8043744303020015894674) (lf 103360468844580) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130805) (lf 7453367392674450538516) (lf 16712130805) (lf 16712130805))) (node (node (lf 3691192343) (lf 94567664025616) (lf 3691192343) (lf 3691192343)) (node (lf 31339772813337) (lf 113257214492724) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398294605) (lf 1099000917779185732) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056431) (lf 13959299108) (lf 2056431) (lf 2056431))) (node (node (lf 6936696433977169445004) (lf 11543085080) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 97926681115941660810297348) (lf 16643981424) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 91268592222216) (lf 1990887) (lf 1990887)) (node (lf 3244331) (lf 7748515317645549535288) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3260771) (lf 129756331606096) (lf 1122313)) (node (lf 101166412513416) (lf 8265069172313467502620) (lf 101166412513416) (lf 101166412513416)) (node (lf 8781650092566125265038) (lf 909801897895477256) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 108861046964236) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973577) (lf 1335368) (lf 1140973577) (lf 1140973577)) (node (lf 133603213631667) (lf 963864884029259820) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206611) (lf 882796792805621798) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315739) (lf 8117513229723985657876) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428900450345598996) (lf 819734301850910736) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 94905178124558541550665754) (lf 1116992771199696950) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105181121531399715726983244) (lf 990906273606893648) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 141304157634784) (lf 7674692304856976687146) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1319067) (lf 100060658843672) (lf 1319067) (lf 1319067)) (node (lf 1035941177349128326) (lf 1135023662652096584) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6912794663) (lf 7453313342881852227592) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 9002947957855609290808) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 8707773033276978577468) (lf 1204357)) (node (lf 15100813457) (lf 981897974504865816) (lf 15100813457) (lf 15100813457)) (node (lf 1053962173398212802) (lf 1008923970718318668) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040960235) (lf 8707800026287440527368) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403029131) (lf 3187075) (lf 10403029131) (lf 10403029131)) (node (lf 59926403964965) (lf 113260972589096) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750363153) (lf 9396019212) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664576213) (lf 9932406804) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5570207763) (lf 116561319460940) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864357) (lf 100060390408244) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 1004411580500721714) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719085) (lf 909824986230177828) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15944730714125) (lf 79172354015248) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860061) (lf 16912449608) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 76974940848136) (lf 1826911) (lf 1826911)) (node (lf 3375385) (lf 9002857882564526833714) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409392645) (lf 3293523) (lf 8117504248913009967172) (lf 1409392645)) (node (lf 56628540153895) (lf 10469408796) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928820162629) (lf 8265105228598277226574) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 936825693676011532) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81000834017453136398098442) (lf 954852740864573456) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130303739125901) (lf 954857684640104492) (lf 130303739125901) (lf 130303739125901)) (node (lf 102158438020455122562727954) (lf 1004413777510744084) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130743) (lf 7453313349478921994260) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801155093) (lf 1116971880478343184) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669491) (lf 113254932742196) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410684874907) (lf 1004418178241675324) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056887) (lf 990895278289027108) (lf 1056887) (lf 1056887))) (node (node (lf 121506572230797) (lf 774704900767711256) (lf 121506572230797) (lf 121506572230797)) (node (lf 581699) (lf 119860995244116) (lf 581699) (lf 581699)) (node (lf 1153045214564942032) (lf 801715503818375176) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178789) (lf 134152364916786) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764852231) (lf 3293533) (lf 120959567364166) (lf 4764852231)) (node (lf 31338833174565) (lf 10469900316) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405666967755) (lf 9298140915524447191126) (lf 131405666967755) (lf 131405666967755)) (node (lf 1958095) (lf 9002839847275296391180) (lf 1958095) (lf 1958095))) (node (node (lf 1171471) (lf 954857689941966892) (lf 1171471) (lf 1171471)) (node (lf 130853293572238) (lf 11543642156) (lf 130853293572238) (lf 130853293572238)) (node (lf 1744981) (lf 111057050353700) (lf 1744981) (lf 1744981)) (node (lf 141303956283577) (lf 8707745989688981749780) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159251) (lf 8264916043329066860560) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136281) (lf 116555749425204) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398229021) (lf 936859779543466058) (lf 51133398229021) (lf 51133398229021)) (node (lf 1958111) (lf 14764703780) (lf 1958111) (lf 1958111))) (node (node (lf 8117414155484147122316) (lf 954857684640038936) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 116561454579844) (lf 117653516157000) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925283) (lf 93467615510536) (lf 1925283) (lf 1925283)) (node (lf 3211569) (lf 9002893914660080746552) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40134926082057) (lf 3260781) (lf 9003074071839315427408) (lf 40134926082057)) (node (lf 12550774955) (lf 9298113862040845713436) (lf 12550774955) (lf 12550774955)) (node (lf 53331750412365) (lf 14966390792) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846315699) (lf 8707773006888699510796) (lf 16846315699) (lf 16846315699))) (node (node (lf 5435957257) (lf 1335372) (lf 5435957257) (lf 5435957257)) (node (lf 1089971177395601554) (lf 1135001672419475500) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470319253) (lf 1004418176765280294) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846119099) (lf 134150351650836) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 9664266256) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 116560715481146) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890978005) (lf 1062964968028889170) (lf 123709890978005) (lf 123709890978005)) (node (lf 3227907) (lf 7674737340853250474026) (lf 3227907) (lf 3227907))) (node (node (lf 1269911) (lf 622616) (lf 1269911) (lf 1269911)) (node (lf 40136939708425) (lf 1008926169741606984) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892519) (lf 7453331357280361742344) (lf 1892519) (lf 1892519)) (node (lf 3350935) (lf 120958627840056) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 120958896275516) (lf 1204359)) (node (lf 352291) (lf 116555749425176) (lf 352291) (lf 352291)) (node (lf 8634058124478159274122) (lf 1008926169741606988) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 134149546344456) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 4094009381) (lf 123156577386536) (lf 4094009381) (lf 4094009381)) (node (lf 123709085573265) (lf 81370236092436) (lf 123709085573265) (lf 123709085573265)) (node (lf 136355885498580) (lf 91269397528596) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 12013707411) (lf 1008926174237950042) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299797) (lf 954865381221548084) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108007568553853078) (lf 11946156082) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224653501) (lf 1098976173398310948) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51129237020685) (lf 9150512881256066826256) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570745373) (lf 14630469708) (lf 68723570745373) (lf 68723570745373)) (node (lf 778319) (lf 6567707497755597504520) (lf 778319) (lf 778319)) (node (lf 3522841) (lf 108863597101106) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 8117513256112264724548) (lf 4630683653)) (node (lf 12282306727) (lf 1008892084880834588) (lf 12282306727) (lf 12282306727)) (node (lf 59928820162573) (lf 8265123242996786741326) (lf 59928820162573) (lf 59928820162573)) (node (lf 16913375466) (lf 6936741460621285212172) (lf 16913375466) (lf 16913375466))) (node (node (lf 95117487743115) (lf 107213926793240) (lf 95117487743115) (lf 95117487743115)) (node (lf 129753983303820) (lf 94565516607532) (lf 129753983303820) (lf 129753983303820)) (node (lf 118211795902611) (lf 9932890132) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577781943) (lf 8117396136133673811988) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670547) (lf 7822122127965194256400) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 113254932774964) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675162) (lf 909834883244310596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974959) (lf 936856480001851428) (lf 974959) (lf 974959))) (node (node (lf 121506840682645) (lf 85767007469592) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630403) (lf 138552693194836) (lf 1630403) (lf 1630403)) (node (lf 1153045214564843680) (lf 891787497707962376) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3309861) (lf 7674692312553558081592) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 8117504252211544850506) (lf 11208302727)) (node (lf 3825541157) (lf 927827290380402716) (lf 3825541157) (lf 3825541157)) (node (lf 131405666967695) (lf 1135024762163953750) (lf 131405666967695) (lf 131405666967695)) (node (lf 1990771) (lf 103363488743436) (lf 1990771) (lf 1990771))) (node (node (lf 1187983) (lf 426019) (lf 1187983) (lf 1187983)) (node (lf 7583637521) (lf 927836086473392172) (lf 7583637521) (lf 7583637521)) (node (lf 64327135158341) (lf 122609640030244) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 111060607123476) (lf 2056315) (lf 2056315))) (node (node (lf 14429905047) (lf 9664102416) (lf 14429905047) (lf 14429905047)) (node (lf 66524279021593) (lf 12214403126) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555767837) (lf 14966931530) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067569) (lf 1099008059235991588) (lf 8658067569) (lf 8658067569))) (node (node (lf 270351) (lf 4832264216) (lf 270351) (lf 270351)) (node (lf 56630687883271) (lf 136347495530568) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852630117) (lf 6936777487219280986120) (lf 7852630117) (lf 7852630117)) (node (lf 3391797) (lf 111063023042616) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79174032212100) (lf 3482023) (lf 9003002015344788996178) (lf 79174032212100)) (node (lf 129205167038635) (lf 9298122869240100470812) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843434569) (lf 76972189581324) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727597867093) (lf 120955675049996) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114908697059465) (lf 14228676692) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638579221) (lf 927836088755142700) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 882798991828877354) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329366077) (lf 936839987327189028) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85232590957988797898440714) (lf 9664593936) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 102816351084699) (lf 136351925076026) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733455517) (lf 14967079004) (lf 121510733455517) (lf 121510733455517)) (node (lf 3326211) (lf 6936804531906789441586) (lf 3326211) (lf 3326211))) (node (node (lf 1826967) (lf 15033171992) (lf 1826967) (lf 1826967)) (node (lf 1477224663142154248) (lf 963883575726948428) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16577781927) (lf 7674728314962298044424) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 9003002001051137835064) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597579) (lf 3457359) (lf 9003002003250161090620) (lf 1597579)) (node (lf 1466531) (lf 92369446043676) (lf 1466531) (lf 1466531)) (node (lf 44535388921869) (lf 123152819290188) (lf 44535388921869) (lf 44535388921869)) (node (lf 15772246187) (lf 7231790286609372577804) (lf 15772246187) (lf 15772246187))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7315365933) (lf 92366493548584) (lf 7315365933) (lf 7315365933)) (node (lf 123159329751184) (lf 801722103908155412) (lf 123159329751184) (lf 123159329751184)) (node (lf 8121147507) (lf 7231925398996240449556) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013756563) (lf 774698303697911824) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 14227767348) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 1004406083345154104) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664395965) (lf 909828284765110308) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663781805736280084) (lf 8043744265628499492880) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100905906333) (lf 16912449612) (lf 139100905906333) (lf 139100905906333)) (node (lf 1827023) (lf 7305577260705321746440) (lf 1827023) (lf 1827023)) (node (lf 3440925) (lf 8707773027779420438578) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 134153572876356) (lf 13221568645)) (node (lf 127005875314855) (lf 102265050841116) (lf 127005875314855) (lf 127005875314855)) (node (lf 59929625468941) (lf 8043744303011894837332) (lf 59929625468941) (lf 59929625468941)) (node (lf 16913375404) (lf 7674647252368028483596) (lf 16913375404) (lf 16913375404))) (node (node (lf 95118293082253) (lf 13087506460) (lf 95118293082253) (lf 95118293082253)) (node (lf 11476983951) (lf 7896026213243641315372) (lf 11476983951) (lf 11476983951)) (node (lf 133605361377491) (lf 93464864047140) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259515448) (lf 103364025614356) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 116558232961156) (lf 756683907336044560) (lf 116558232961156) (lf 116558232961156)) (node (lf 1107986675685179542) (lf 7516815412) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332555817045) (lf 13154115652) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105591) (lf 936857579513495588) (lf 2105591) (lf 2105591))) (node (node (lf 103914386137229) (lf 85769423388696) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412161093) (lf 136354072559706) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 990866690986508296) (lf 876647) (lf 876647)) (node (lf 3309863) (lf 9002857885863061717048) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 8707854105766852788298) (lf 11208417415)) (node (lf 101716168335497) (lf 1008892084881031196) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532684431) (lf 9298167939321234718810) (lf 131405532684431) (lf 131405532684431)) (node (lf 7718199347) (lf 107761535320076) (lf 7718199347) (lf 7718199347))) (node (node (lf 1171591) (lf 12215148598) (lf 1171591) (lf 1171591)) (node (lf 32439284441139) (lf 1008900880974020652) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995510293) (lf 129757338239012) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599027) (lf 8117504222524730900500) (lf 16980599027) (lf 16980599027))) (node (node (lf 31337759285257) (lf 954842291477315600) (lf 31337759285257) (lf 31337759285257)) (node (lf 16644513960) (lf 136351656640566) (lf 16644513960) (lf 16644513960)) (node (lf 68725718556749) (lf 1099000918181838922) (lf 68725718556749) (lf 68725718556749)) (node (lf 8657969249) (lf 9002893904764476096550) (lf 8657969249) (lf 8657969249))) (node (node (lf 778267) (lf 123151745187864) (lf 778267) (lf 778267)) (node (lf 98531217821735768159698950) (lf 113257214492744) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564517) (lf 8707664918298619166728) (lf 7852564517) (lf 7852564517)) (node (lf 3424567) (lf 7748569360841078079544) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1138699) (lf 3277173) (lf 1138699) (lf 1138699)) (node (lf 8633913990596238000266) (lf 94569274638376) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843434513) (lf 1004406080392364044) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727329169461) (lf 9003074034455920082956) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 720655664502898824) (lf 15033983072) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325524299827) (lf 9298113870836938735660) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098995421161226388) (lf 1004418177033715754) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 114852675792889672658288700) (lf 846770192460890148) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698127515) (lf 954842291477479440) (lf 14698127515) (lf 14698127515)) (node (lf 1126003273486450858) (lf 622664) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139103322218653) (lf 16375513183) (lf 139103322218653) (lf 139103322218653)) (node (lf 3244301) (lf 101167015591986) (lf 3244301) (lf 3244301))) (node (node (lf 2214830105) (lf 116553870278680) (lf 2214830105) (lf 2214830105)) (node (lf 58829979623499) (lf 1117005965339246668) (lf 58829979623499) (lf 58829979623499)) (node (lf 16644882600) (lf 108860778528776) (lf 16644882600) (lf 16644882600)) (node (lf 3162439) (lf 107764756545596) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p29622 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ea29bc59b0a6d14d62cd85348a73166c29c508f8772423a2d8c5990b6116be2cc85ae8b6b16642da43eb876e0faa8b9c3bb22e545a610e9168a18f167486350fd843e43f28d2c0430f8942ce10d90b289ef011427b51a382ce468642c879391161e4a8cfc1190281467601b83c6a33717fc8ccc5c70d291f7e44587dea32f09bc1be51958d0a0f1c3fd8880a32704348be51918f1622028c7c18702850fae03185f907d5463606f80db0049460688e9180878f0eb41e3518b8af616ca4bbc2d105a625da8c4d18909b6135c76551899dca138c81a503789b640da8c3c20310c2067c3d2c7f10f4946160ba86dd094e147a2d4c5910b51460e42c8889911622228c0c5910406155c2d250778bde17fa821cef32086136483b517f8e7e1d14391517d875a00dc0999143078d45ee0bd80b9038d45e61dc861f0ba91f363f787cca2ef0464265517580ae09228b9c59b0b3a13122f9c5f70be61d421bfc26f06fd0b8610c82e089930eec08c84c8a2e31b941c0516f877613228b6c6e5070545ae0be81cca2d3187c04e827ea2cf15fc25151658eaa19e437f5163841602fc08251618592457e32686490ba90f0e1d683c284db085c041826ca2bb45748af8e61084639f28afd15d22be1084731515f884e45767378e6d0872396a8acc4350862107c8144d8781da03bc6c34b5f96be4564586915b869e2ca28accb5f13a9455e3ab86fea2ab198c3338384a2a710a42129040a2a300cc8a5514f8cc6199c1bf514d842e022c136514b8bb20f223fdc8530ff5452608780350632136c86487c302651e2e429878a905b177c109882d104e21cc44787b510f6089c8a3c3570d09451638e8694a2871ff43c6c7ef0f19427e2fc909ea28304c40cf513f8bde4462122c747048a0b3a232c599092e0364232513d81ae041289dc5910ebe124c2d3472d817e02e4396805b004944e61d6842f0bb20f123b5c5db0c16085c041876b21c944de40087aea26b44643b08750a2670edc2cf859d07d544c610780cca25f1b2c3698750a25b09c413984148fa7223c3e94f3b9e76177c2ed90449e773cec2eb8f3ca25717543458636a253048c266432787560c9a3bdc77b0fe9449e01683c4a24b40b421c9064a24740b421e8e70a243024c208511f8b3a4294012817903f5447642b911b912e1e7288cc6e10dbe1752066c0d7020d0326064800d0199445e0498412a13f086c84f5111a22e40c48889024a22f445c21284231ce9445e82c843d1cd1383e6fb8e0f0846380a88ac6d10bfd444e37185790e51444621584231cb942ae2cf80e12155443e0498414a21b1b9c25c8536a217442c818843b1ce9442e21c843f1cb94426739906b087a40ba883c6130c75040e06b810290bb217c42e5105808242b401251038dba05d41b351018b3215f42d943cd808a0f3287fc6910e4d43f6338812305dd074633085d50d561a5a0e7c1cf03ce074287dc30509c6043409a43dd8bce01441ee50f984a243de11290f580e21ec43bdc8910ef543ce020813aa1df045c87750f1831a146c378858aa1df01040df813aa1db0a0406550eb8dea10fc31950e98dea138434350e7811609aa872c21300620a9c11450e384260c541458228a1c3182c14a8630a1bf18cc86ec7f710db221443650db837203e406150d98dee1a1a86bc6b902ae0cf2407c80f111e1fca86ac0e91bd5434e00a800d00ed434600a800d01f601da867c5dd006e138c1e450cd8cde1bbc17850cb89b6043c09a50c98bbe0c6411450c78d72055c28a50c5826a1f0e3da878990e61e223b5c7af0ed61f0c13550c3901e223c3be50c18d8e1b343a850bf82921a8c85ec16b21771b0c85cc79510be223285bc1eb03d20b343a5833ea16b0eac0a386a506521b0c3ed88a1110d050e3718536827b050c007813c80fb0244061407b80fa002c03d45b78b3216da857c3b9215d42ce2f782610662017c12450b1a15a04ea857c61f013a104a856c115022607ea855c64f08c942162cf864f08d11cb60d381b3017207ec08990848e571cac39e872ca10b086c0628025034e06cc8425091843e42423e0c59f08c91de63bc87c0a1531efc403c853100d21ae447880e8fff1dac3ff44f7876a13da400c88f0f851dc63b8882c8edb1db440047758eea1f2a40ac633101e223c43547c5876a0f3227bc4f7079d1dd63ba88148f7b1ef444887c48f77223c3dd47c7910a1f1a853c85b0f0b21dc3c250a582a2055401250a382a6053c01250a18dc605fc29b509f80c6092284ec7e51142224a84dc11705dd426603980750049425e13882ca96bf2d7c1aa834913c92d7e5af834713f5425614d8299050638f2849cf51054238c2848c1170cce0bba847c17b02fe1052846c43d1ff5422e0f581f103993c967fb83151e493e16195835c844b084c1124bdd9f0a422c5ee5087a10e423417983071e2142367c582f51e55422e8458f3305ea3e3a7c2cf8506160bcc1838f16a1170be41878f0897bb2f747c2cf8505fe0c547834f859e520bec7c24bdd9e323ddc1818fbe932b26545ee908912fb2f4c249897ca113123423b8bfa932b265460f898f091e2f524cac995130b2fcc2448984932b1204242846d13292f76241848708e22f72843cf7d1e420bec7db508580be07ea841c043079d42060208140a0ff41fc73c843b20f141fe21e84391ced) (ReplayFast.packedGroup 6 0x442a92bd18d059949561dd83b90a69494e07082cca4a31a9c1935235891e48d2927d0ab22d244fa926c0170275208e3d38822a4971cf43a08539249307c43e052478e7e1d0491e52458f461faa44ec1710db622740d052438f4a1bfa920c04101851e762ae879ca47f07c429c523b846e0b24163874b247548f611b82cd247707d419f523984de44fe070913ea46f02b43c187fca46b0d1c8f55233a0363afc2718ffea21344242d2523183e2041a917c03f079d48b61df902ca457045c09f52298b961a5a913c83f10ad48968f183c68aff1d8c2bf522383d616da910c747239920ce41988550b51487e12082e50049487643a8654a35f1d8c8d7521b82f205ec84c521984de45b288fc0bb223d47b60b891eca42f05e40bd8024a42b06040fd51ed871e47b2909c14702d548461e88468a41f05e409b81caa41b1cfc3a28728a41718cc438c78310e148263b186e50e51481e35887508cd719ac3a851f382fa47ca902c0330161480e3768382a4031b8c2b88728a3ff198434b51fd846e0b228fdc26f239a47e60f8916ca3ef0abc06451f58aba1d6425651f384de47348f8c747070547be0b891ed8db60da2406c80d10b547ae104806d23d316a48d0816aa3cf0b1c166864904fd47960b881a12236215c2d151e38f721ff28f0c5710b65477e36e83fd0a4147761398620a3b7428c19f51d988d616ba8ebc6ef0a75475605e80b70049474e1e986a7029a14228d6c6452359474602080c485d31ba40c082e90709473e06b91cd84de0b2a8ddc6290eae15940b986d907fa1c048dd8520a3971e4c0b3489d8e021e963d2889ca393036408351c782ea1b741b451c582ea14828e1c0d722c5442e88584ac8aff08342bf85b4a38308342db51bf82fe14e28dec5f907d146ee3f7889aa37306243778538a36f04ac0cf51b5840612b28d9c59d096642828d8c0d7059546be2bf914aa35b0344224519583424474256518b8dc614e28c2c64507a6112a8adc7690fe5454e10785b2a2a3083c2db514b841a16ca8a4c3d307ed44fe32782caa25b1e143d051278ee21fe2885c701221321fc42b47a98f9a1ea287fc05300aa07ea87dc5dd2329170e43985c2a1f31d642ae85a4a1d7036c16350e98fda2182873c1230ce20bc2871c00b002e050286dc6ff0bae1c02396c0410e5920b6187882ca19300ac87c50b58bae43a2454c5d721d5229e1a790b4914b442c88448a38b32462a450c5932309227e2159152912f10f48a84895868e456a448c21b227d223e109914891170eb48a5476b854e1daa442c3ad224d21de30690e690bf0ee48964853806a4322422c5df21c51fc601d90da8b4f00dc87d44098ec243fa110c213044109ae10b826a87630ec420444ad8b22169a194c3ab065108d610a823484670854119440587621012192c3ab06490c8e1d5832286cb0ea41b242278426089a111c213044508a6109822885c7086417143c5875a0f121e4c3ad07910f661d984ac875f0ebc1ec43db875e0f6a1efc3af07bd12a61d984a889630ecc25844ab876612aa290c5930a4111262cb84488f4f1fc43d347ed8fe21fb23f1c7f10fc51e5e3f8879683cb217c0f247a390be1e8a410c85f10411fbe42f88448f2b217c3ca40098fde00223dcc7ef0f711e0e3f787828ee7214c3b9484f90a6213a3c0c8530f0120be429882e90eb21dc43a481f90ee207a406c87710191f6644587d8906f222c41b480b9116202a43fc897112920fe44b883e9033225c40c47e7912e1f9a3ebc8970fad218e45088628eef22843bb483d914220f2419c8a11065206e450881a8fcb22843f247db91421f6a439c87310fd2136439884c82ef22140bb484b910a212a408c88510211f4644287d08eff22143bf4825912220923e7c8910f9d1eae44787aa8ed3223c3b44827911e209a39dc8a90e7521a6451873a90cf229c39d4865914a1cea431c89f0e75170e43385c28f5b21942e147ab90c6170a3d4c8690b8507963d581e48f4f1eb40f247998f5207923bbc7a703c905de3cc817680131ddc00447738ee600223b7c76f00111da63b480088f3b080c2c885a710ae225c3ce8171033e225436d86ff10aa46ae45087e5060a0d9a8d4c04509e60f3a1b5c3a906d50d8e1d4836286cf0ea41b3436987520da228fc5930a3d141e2ca85068a131654284444b8b2e112a844c4832111100e1d88402880f0ec4203440187621002257c3b3095d16962c885a48b4716442d1518f8b36463a0a1c59b028545d610d9174a1070ed48415179843a45e28bbc3bb22ed44ee104913aa29b18348a6424581be0912890c3b9224144a63389128a21f0ee488750cf875a433a872c5db21c944061069100a19b087c86651038752440a88bc3b9222d0f761d783dc879b0ed41e6510d8b364432850c579214111a62cf8468a34f0ee484145338b3614ca1e7c3b5079d0f2e1da83ca882f0ee420b441187721042207c3b9081d426e10f909a88c7167c23144618b3e1182233c59f08cd13161dd84c48493086c124427f843a09fa175c21f05d50bbe10f82ee899b0eec26644c78776131a1f4c3b707d114662ce85188a2f167428b45158b3a1452176c21f05d90bc610f82f087cf0edc1f343e3876e0f8a1f2c3b707c9104e1dc8412882b0ee420a44cb8776132a288c59d0a21144e2ce85128b6716642d9453b8b36)) (q (ReplayFast.packedGroup 6 0x171430383b30f961f1c41787730f5a0f6428283d7271131966328dab9b560c0c1828d909b57365c18c8dae98cb187c30985cb0b8a19641d982f105de0d846328d911b8236b40878311042e020c9b18db10f960cac41787731b560f64028850527130fa46db4c658c3e186c30b86130b8a0c642ef830f18ca369c6ca8d99054e4d8c40087af044a092c301538784da0d841784603a25e180a9c2c6370b8a1844307912f0bf94c1e0428609260d4e0e2f683e6a6ef0a8c9bb47878f0e04d2862d0c521c91e1e25788270f0d367e1f48d9e9ba3374470c5381862a0a8c1144e19807e01146d24dd19c3237449b7537f862e06548654dd19ba242d29bec6e30a6543c628e8c049ba3136c32c810f007e009c10983190bbe43c49be90cb0f0e1e243c588270f6a220425788530d0e0a0414686f10c7a18543098dd10a3a372a9bed0f1007e065c709537b8c2a0ab431e50f18426009c8789374a6f3185431d50f18bbe0c6426d8659021e43c29bbc313032a431411453738c26104a70cc03f004e00349b78e19216b00fc6de4e198bbe0c6426d8659021e42d49b98e1926ee43c63d787b70f6a209c3c58873095e432c8788686a6ef084c9bac29910a54dce18c821309b61964087819721961e1c3c488270f6a12bc429851b0a3a0a347048dd326e3187c20a50b58bbe0c6426d90b4a6df00fc70b4081810207929b6c39f05794c469af931126d7021421580aca6d3160c2c6936782fe14ea9b2c36d05e14d7e042860926bd42d632c810f21ca1ebc3db87b5104e1e2c43984af21961a1c85a851b031a1bc42c58e12a1b30c5c86c819511021e2c86553638c160a541365361865609229afc42b08094d7619582eea6b718a45f252a38d724a8a9acc01508254d5e01c8228902b0214304842b102a10126c5c0310056362a9aac275030a0df29a9c04102824d4600e80caa69f449c1e4534d849a08929a5c38f0d0d4d2600e80c6810f044432f84ae809b108c304863280130854043804d00114d1e2e58692a68b1eec11a5343802a031a985c03b26154376007801d018918c61e490dd0c614d06390863ca1b3136c32c90d8a67f08ac133533d854e0892454c60b11511df63be886b08094cee332916ea29b089c8f183c48ef72d5c1a78b8c80e300b41e3877b00e11ea630687a922994ce60518768a66f0d3c55d53358b8a18da999c81f10714cc62e58636a17342e40b3532f8c26445a996c71b0d254cae0c6858ca653148c262519389c6464a993c5cb0d294c96332811909de45ba991c00b002e04fa990d225044d4c7e0e282b4a63b020c056531b8c1a101298cc00f079d4c5e2e28412a62b147452e531386ce4532988c44501c61272987c82f0f6d4c36309910ea61701dc984c01501894c1e3d787b70f6621ac3c0886d080a02b423f863081631edc3c080b0a60b113485753038a46443a980c05907d1101e045860d080d4bfe04280b0a5fb1f843ca81668d031ed44398680a5f7184c31b47d584421dfc056434d8cb604341a682e10faa1f4c3c5887b228f451c099434d86960d3409991910d094be633382eca5ef007409f477f8efe1eca97ac1c121014bce2f683e8a5e313bc977c119027d4bb6114868525d721cc3da52e9807e1f12973c65b0d0945de3329176a5cb0ea436d8862a5c72c641c58b6aa5c3478c11244c18b8e0f9c26052df843a086c16444c189821462335c66f0cd50c9635282df06920c9296ec6db0e014b6e7588fe706323c8284bc025231a425a96cc03504414b5e347915ea5ab0b2c166827304761752969c7410b6d4b4615e92cf8c2a18da966c43d1d95498e10480d124c616a2965c1890dde14da964c7610d221b52963c7650da94b162be92c38eca452a960c1710db60d9a95fc39b22d94af635b8340a5771d9495cc49d0b6d4ade100885510b61ddc3c2818f01e14ad6104848f0b514ace353814d06514ac60a486a30a0d4abe2b2889ca55b17841e3524582e20e3c922489d871e2272922d24523dd1cde42c885b111221d436187370ca921862d492a90fc62182955d0a50a2d4416048821d220931262a8854b18914aa61a781470d4a0ca2953c2a1053638aa726ce4d05323c9a952c1990336388a849d09305360a6473c52a382ae1462950c6a30d7d2afe0a38149157d4a7e8ae889f205210f482f529d824204740fd529ba0ba39e4212903ca53315642ad854114f54a5e2598510a52b46840b1507fa0fe40ea949c5590ab6154c53751e9840e47a2948c00b002a032a947c20d0afa16c2946c17d0705484e0369212a51708dc16752898c9e03842335251829a4942943c1b521594a1692e8bdca5071b748e2528182fa45c293fc6670d2d491692281a0a43305f490c485f8c9e44fc07082cd10be08e411d83e908d149f606f8241059949ee259851481cf05c41d4820101ce067407280e90f331e643c9816281cf1e7c3cd87930eee039c0b15269a4d2060c1755279893a494e3279252a4ef0b1c93ac1f5068149a687e926905d949ce30e827ea4e304a40ff819ea4df1b6438047918fce1e42936d245033d433617890cd0ce214da935c7450d661ae42648536a4d319bc29b5267807a01da932c14f0671498e2249261903e216a92fc2df220549660a69258a4bb045c175525b82ae145a92cc59507521a9c16f83270e771f8c39d510b8eb2) (ReplayFast.packedGroup 6 0x3a86750830306023b52750cea106323e6a9d3c66b05e140362cf80d903f54006210851d010e15b4425882a9ff73fec21c842320193fee80084271ff54e969d293a7163e04a44f853a7826204ac4ea53a5936628bc0978a46a747129c2a58ee6a0db0b7c18e4f498c3e02742bc84149dbf3b7c7a4831920d94e8632385d4a73f1d1c3e0444b81a211fc322844aa73b026c29584149b3f00e46cf539b812209fa9ccc7410e8e1c8a9cbc54122754e56101819ea727080c0d052a18eba4a825fec41d088e2ff29c8c65b05c120ce3ae820710664ac29c7c319060a330a9c6c59d0b36156c2a28c0ca71716642ce859b14b629c42a08a72a7130abc0635387a242355a9bdc61505954dd624c8d64a6df199c34a4c7b851e31ea257c4af14d544de8a181348f87084c429913710ed04ce3e18132893716642cf849aa6cb06fc9205363a5d6089a099c03502654c860e085849a3f00e49904d099a120bd41838d0a9a13347c17d8d08a1e3134421090f08ee713bc3b9536186560bb29abc2ef07094d2e273878aa62700740a05311803a04ea864c04921913416153828d1a091c062cc859b0e014c1e08b813a9b4f111c6d352a987124d2a8f7c86b26bd46f60c686f10b0d36560e185990b3613d46ca51918c2a09fa8b9c4e90ee5298e53185451841208e4118448a2530a6466d50d980ae01e2417c59d0b3620ba85ac3031a31386602283ce9bfb16642cd854b1bf9380630a86389bfb155c60b40878a3a021a6f7c6671bb3045c1784dd38e3a4dea6e8c5e126ad373e33393649b97166c2cf912090cb22244324db98b32166c6d6c71b0b11369e02885e707b5220e32c88832195210607f849a8fdb081c3ae85a50147460c36140098cb61e342ee83ad060a169c08686870d0a07fc0b980a305c60b842a8851f071e051c42088470fbe1fb43d392a9001247ba6d0c357217d28ce59e8a330a8a2cea3d4c5990b361ea26cfc3c923c64d5a454c2951151366e2cd859f013a187c20b4d958e3e161a635c66705e131962cc859b16f71bc42c44a6f86da0e8a44dc59d0b361da244cc545140d224e01c92e10791223e21d83c891074644343487ba34a03fa417c11909991f2e2ce859b0212043c0868c8d18fa19c426647a98e36160a3b9c59d0b361dca3c5c66522e51dce08c84c68ed7323463e8769877644a2380c7210386161a32ec59b0b3e18c6309840e8a3701641f244af94de150c53443d78dde06241c14219856203220a5c6090bb218c2051c65d0db60b8a027c063237900fe01f8dbd01464dbc32c8dd1099e009c10985df0432386418c937707ae0b740a5804f051a214c3d787b70f6a2004413878b10e612bc86586870d0a063c0cb87550db21c0444d88930fde1f94989852082970c6432c84cf007e009c00690e50f5e209c257851b082a0c6487287af10d6084c0a58e04809f009c10c936f0bbe37442678e1926ee0c641098659007e0ecc3b48853111e1ebc3db87b5104e1e2c43984af07b2432c34386850b2605240c8818f032e1d5436c86a30e02226444d88370fde142429080850ee6013c63581e48ed30f5c013821926de177c6e884cf1c324ddc051803f001a0a046e7827f06da37ca1ebc21926de177c6e88e190632028c32c803f001a0f5c14082a7051a133c6ee8dcf04fe0d8417187d310f61a1c378863d1c290f5e01385df099e0c641098659007e214c44787af0f6e1ed43e988270f1621cc1ec90cb0d0e1a140c887551bba0b841a790be84db014411a42318bde4d8210cc045007e0862051c03f008a028c10cc10f1b49028e6e8936f0ed6172c3038659099e00fc0228027001e002c1d980a31b22368410985df010a0f5c3d782191b560c5418782f105de366c6cc836106da0cac6ca8d93051a09b411287a90f9608c43b943d78b8a181c1d988270f561da41ec850507ae367a10cd0e50452369c14686151b29028e85a936f0bbe374405183050432196426780270532214c44787af0f6e1ed43e988270f1621cc17083d921961a1c342834f03221d5485f40a3814642d42ef83190cb2133c44186850f5b1aec1eac5c50bf9028e85a803f01460f543dc937487ab084c10b8dc10c2a36b2051c03f0146084c6de40a38bae181c32c83b307aa028c3d543d58f5a009c2eb90d90b9600fc00787af01a636b46d793651b65034e153885281471eb401385d721b21dac2e28659099e00fc00583b310d6209c25783d90a0a0fa406980a30ed20f5c6db8dfd02970a9c21585d710a61edc983878126223832051c0851b7237646f78dcb1bfa0c64862836d07aa028c5bd40d38b2621ac1d491030dba05d43f587ef01a61da40428db90a420c640cb90c481a7052c1eb8db71bfa0c64862935f0322034c0f247ad8c0e0a5441782950106085c01385d70b96181c32c84cf007e003c00587af10a61eb46d7482f81061f1e400826a8ed7172c3038659099e00fc0228027001e002c309861f105e1dac6c88dc11b5a043c2eb8295042e020c3d6c7ad270d1dae005800f004e011401f84cf18ca187c30987c7021e369c3b58d949b2f1f9c1b3482f807e011485a87c70222043c6cb47c7899e177c005800f004e011401f8c650cb2184c30f87c70426181c1d987af0f56209c2e283d90a0a0fa4417876b1b9d20be6e98e0101060f5c3b447c7a1ca08a41468dd28f5b))) (q (q (ReplayFast.packedGroup 6 0x47a284acadf15ae11bc56a41e5a12a0792a3ec579237d51de85c86be94db04a453651a38eba16a28c3d1a30b453d2e0ab83409dfb04a41ca91f50aba216442b8793223605940ed939494db0e547a5414d829a141a51cc37323cd28ae5368a2b147129b6094812b169d28ae0978a6c94473bf45158a229dfb04a40958aae9dab127c6d44e35a30e12b2715c49308f625326d4ced51e9a3a341828f1082ef36a40bb488d911a38ac1418e34911b0a641438efc87bb0f7413647958f2a223405952b3891a51da39dc3ab0d4e1cec959547b83ce14daa3cc20f0b6615ec31f429d852e0a747185477840e4872a3ad1af0c7d2b8e23b848315c520e61df83fd204d1e5e0a884ca8a13051c1e986a70a1220e441d881f0f2e46140eb816aa8e7051c9e248618eba081c4304ea18ebe16a2745cea11d1551c62e18686a8df15c429c546d80720f22a35d0ad02b151a63a7874b06820ddc0fd5467892e454290ec75f243a16a2a32caff0ab22b92a31c11f03f55186314929aa8bf11dc2468af4a8bb051c3af91e8960b2c143148ae6a857193ca15545ba0960fbc8165459a8b211dc246864f15e9516656f847b0c9e2b5aa2bc5e707bd5156211888aa8a7055c19f54518f720892a27c039044d4d169a287aea89b005c03b444b958e112c565544b88f22d1a225c3d30895510ea218ad708fe2522a24c39d0e5150ee01c943aa88f08242d490a7a14e03c2136c5e704d951160368946a887124423b894ca8833f146f483ef1fa150ae07f942b020550fe1df903ca87b4a74265543ba5c24f3aa1cc0310efe4c72a1bc031015e1dfe3bf82249b57385481e83ef20a136a66d58da906023782a1ac7410b654b4e10792d283a718a480c41a5a43a12b20d1c1a303a606920eac035044905b623585b682d305b40ea8168a7e3076c0cf4a81814e2a02721c3031c853d2e2ae91f5223a06927a1c94127e22b3a3cec7590f39000600083c495470b544b9496985aa25e24aac181213124be4978923069e0d544aa492f92d22ca41a3892e9543018c32793b2951f2a3c23d8a96950f2a1c4e1834715052a7e5508a9f1545218e02f824883cb07944314e8b9e863a2c1828f0c9c5f2e2c16a896e8187023c06149778126031a4a0c94112ee0b5449e42a19e960a84717541d9b7a3d1c1f98f38a8272e6c5e1846f174d503e0c48384953f11bc54f5405974e11d45e152e580be5072144cf5105123c0a85dc6a52176484a431cf05050e38ca3b7c0c706e7036ca0741e585420a2471441779b56370a096cdbb28263cda085c7470e825012044c1f106e60b1a034c6790eaa03442cb82050d7e2234443879510420794972886302ce05ac224810b01121b64094812d00d205dc3b753f3840e4fcaa19c14724694fce35281470eba50ca4a0d3f312ee2502a19c5a910b21e4c3ef8889278a059c18286bea863193c24c542f892e44c2a16c20b0932041aa15c20f093150a63aa86790d7d509e1b68340a84b38bc0748dbaa8471d74a10c2070b51500611b835c818706b40614807914604f23dfc04128011ef63de823487bb1efc40383dca83f193c24e541d86620922a0dc08f035a032aa0cd3a91291505e6e183ef1e8550566de8f3907de3d02a09c3ef1e7d203640685a886e70dcc04c91e681471d740514ab9957218a45565411838604f2a07c091058d5036094940ba34616a2a04c3d30a11501e0fa80fea80b15ec39154038c9e127aa00c1bf0276007406153ff838a03229fed29d0999417e2a683fd20bd028e05185a8a7f708dc19f53f995a22aac1aa89c6945704bc515536b8f024daa9fbc0d701fd02ce35286c2815f02cc00180aea7eb01649c153f385a22a6223ec47d15ed4fc64a382d714fd4fbe8c185a8a7db035c163521da43a216a729cbc7164e0d544fc4e519ca6108c72853eb818e032c9f4c0d70416041a9f3c4251cb14f9604880c6a7c7079c0f880fea7c3046c17753df81f64f7601d80c6a7b7082c0e353d9889e445a9ebc05907cd4f5610580fea7a704349c8472d84361cb2441c4db1105431601890c4869b0c441a65097a5be425a96ad15f25a9487e10f921ea7a3185c20a500189a240029bbc03126ed052e211814aa4c711f49315213840a484a8f5c48f23d51e761c5879ca76b17a49da4d9f8bc2367a99ec0312679034e10980d2a6ff00bc9bf488f8066223a026c5d9009931262a28c48a3e70e648f951df82ea477a8c2c47723094f3e2f093cea79b0a549e653b182a64ec26fec5611bf9362e01c8d8aa5830e3c9605219873648628fac20323e9228e3b188a2912f0eb444b4877842e21da429c21310a545de2779176a143166c85053cf80720f129e6c0830c1609aa9e5c52308294f268568140a4b71ae492d53c78bd217ac3a853bf8aee4efa9e2c6a5064d4f0e13783d6a783024404682caa77f12cc9dd53bd803a003c07e81bb01894eee0bf8536a77308342d84dff9bfe0fcc1f890229bff37fc1f68df88983005c0a884c0a76f185c20b53b58c1e17529d9c5f107cd307e3a5859d02aa145c4d6c05d03f526364c6848f091a12044c7498d983e26b4241898c983f12442428c1ea76308f419f53afa75e03bc0768d8ea75f38340748e70a75b4eb475282fb1d1d4eb618982fd1e254eae10580d503f54ea616a8ac29dab3b5418083191f4d3b5677183031d45) (ReplayFast.packedGroup 6 0x4152a4fc11909f152761aa8b18a7e338349f88fe0a613002c984549ba1ba0bc27bac7470e963dd241dc2df1075520674780311c4551e67e483ed1fa551de38d9152a8c71c842da546187122daa884c55d221125563a7811b28c520360c2895487ef20341fb545b8a8a2e5a7d3cfa705f63d327c5cf2b1f160c0c80a4323828e0c8aa2cc4251d9d5066a0c853a9e2b18a48854e919d220c1478a54438cce0bbaa1fcb2716ea0e245274ea786063a9a864c5e12191506629c84bb0b19504e1cc8dd8a81b012c87bc02b21ed3d8602580491ec11afe1aa86bea813080c10389b2a80f40fc1818f909bff37fca2d8e0ca7e3057c76e53e7841602fc07f53c9a2a612629d0c5f107c54b760f4940681ab03540a980648033006400a800b047a428c03252aba9264aaa4e7c1e9139d052e01c814aa54f27dc0ff8a4c919b199c4665277843a0ada936d055205a418c8789064a4a3504c9288ba508e22e62928c47b090e2e42918c7e506c548b62b28551182d46863a3874b0ba219cc25e8024a32b185c209518381b212628b2c08f011a07ea8a0c05d07cd42e60d380ca937b26f409889dea047079c9184fdf823204ea466c8cd09fd3bf647f88f308de23d2769c3551505232e0f488ca9d8b427496e4e978aae461a0cfc6d90aa205cc0cf4e8b8ab64652469c35511a53936351814921721b0a60fc551172d2cde315862d16812c1623b8483166d2bfe9538e4c81670d3c05948c392060b4c4614afb843a086c10f927695cf0d6436a41779b5205dc1f88e8a95cb136c7ef4abf8436099a3d2c4bf0ce50f5e1eb8584833f067c3d291649447051c352947693a307a428a45a58eb204a42d249cf83ea041a465c1f502090b9e3a3874b05ce232c1a040b3840e468c8c180b293970e2407340b38eba02ca4e4c4b50a2927160748efc935f04f475a46bf8eaa080c35f48d582e20e248a048cf827a3afa465c1ef07091e563ca81668b4b15742d248c98436087c19d48c5a3061b0235fc3950d7d22f61a088b5a1ce431a2d2c1ff0b4a216442b879322364fc40b346bf8aba19e435f85a490774b041c7817124d920e632593a08fc719d427f436b86d62b3a1eed1a102c90daea48836b266e0f743f1864f258a1d0410785b30af615bc3a5864d0c924b3441c8acb07c6103c561947901ae20ec8af868d258e099413080ff234a0dcc065804109fe19c476290511d162ae241dc013076a007c46a88c90196518241cd497292617523f1d33706d60f74a4886490c9a193c3a58ac7118a1a34a0c8aab258e0d0c1ac9497138e2aec55f83e315961a9c1e994091e82414c41d83030fc64942282d00f27ce400a1eed33706d65244324864d0c9e1d04916820f07ba16cc31d83cb0a0a0f8c45a88bd0ae2103c41c89cd139e52044e548bd919e27344e58b0513a122d61ee89c88a0b0f2c324864d0c9e1d2c45a88cb1392272c8d783bf138a04f44d781311d950f76a48836b245a083c96680d7266e1924326864f0e821d2c2d983cb15ca46bc2b8840f07ba0f8c2828839117a1a2c963813d14460994513cecb1da60fbc6d2483995f62bcc573883916011416324864f081e2b5c56c8ad5144e2b7409583fd027a3b5a1eed1af0e82083c1e586490c764b34125864d0c9e1d1c3a58505292652548af86650e4a4b1c09e8a23183e09941308ecb1da6369474b83ef07b92b961e586490c76193432788cb07c62b0c4678ae515fe3b161e98ac695ff408c1df8ac495cb2bc45728aff160b0f4c3149050919f2bec5738b05287d232e3a0820f0b664b3406b86490c9a193c3a3874b2926457ca4a8671097e19942c592c704ca098407f93ed038a06bc1c0939a917b1924326864f1196233c2ea83d3002622f446493c902560efc76253c98e9e4f22916cac90c9e5064a218ac5093a0f2c91651d3872a28928c2cff11f9210f4725513d87fa4172469c12f0cfa51da1b5c36b159922d645a9497139d0dae1b589c6889708dc1ac826686d71d2c327864d0c922b0ca2c844b01ae4b3499b82071d42216441b949106d6234c2e88ac723a62b2c2609185144a082ca169099016a126489e51858ebe2aac560c147040e0d1ca0648d3919617548e983bb076e234a1b5c2071d424b34327874b118e457c42a881b0fca216441b8ac7157608dc1ac949b27da0cfc19d8acb04d2051416e82e7230a502456081dd0e660daa225c64f0ebe2b0ca48874b128e4ad442a881b08964cdc4e3949b1576051c91a8aaaa93708dc1ac9452a9330d1c55548c5918a231c2ea5497896a525628a851102aa0f9aa49c3bb076e144299bc64d0bf9234699b8ad0919b087c1dd86710ba922de11b90b6916b22d445b85d49197232c46685d4919f233c46885d4a92319343004079807601e2a47c3171ea552361828f12a9171b740ba851ea91311b457648d38a22234aa43c4a50a014b3610e821b27d91cbe51189c5139e04c44d746c59dda4b3471146c18d8a1cbc36054858e3e1a6aa41c6490c7552061df83d320452bbe2a9855515dd1afe42c8857111221fc35f873322c951fe21f8e5e8f2f145c3cb8510984b309433e8b409eeb14ec0f7851885133dd4144541b840e051c8c346ff8db205cc37f87a5033d4f5e33f8b2886cb1b6c1b25109a2124b727bac28305363dd260fd3d707c60f9c005805d183e506c07f51e98eb2)) (q (ReplayFast.packedGroup 6 0x78e39c81d903c61cc485e55678e96116428c556581b2458a989c00d2625244e489890a980317ac35885d497ff300433b8bfe8007165c2c98002aac71d942d7530f89c232da306d30f2ab9022e2cb8593011618341d855618b8a18ea201c7630b5d000e40187ff10221fcc20180030789557e26e8d74aab3164c2c89558a24f135c1e391272abb164c2ca86590951403607c900caab7024c01255578b26165426b86592aae222aaacc6f50acd555e89384a8aaab10bc6bc5553811a024c3e044018b2e164c3048400aaa3065c2b4554f8b26165408784aa9093100c435884885c3197c170534d8bc24d32aa6c44d0bf1552e3af84aca28b4cc48a253718d5e1d426d0c69d0e960ca411582cc80d708140358da0a69302749b852738a1a40322fcc0630bf13a7e00793489d133a2418c83031d3d1e861028129014e068c3cf87a10f261e140b181e101e117e62fc83e69e171ad428b437586ea49ca744ce89060a3c2aa9ed53d0591552633582eca5db177c9764ecf9de23b3c2108edaa7af19dc9eb5547a15e5504209554585560322334c66d0cd21d42604cc0b167219e46045543a6e642bcaa0c0db059554fe27283caaa7b036c13f553b8bde0922a9cc6630cc21d42a9bc26120ed54d609b81392319348e69181faaa671aac35485d4aa6318d42ea552f8946493aa96cfe91fe6135c7e4552b8af616baa94c7610e45482e2ed920aaa4f3dfc7f983031e455496286806107d1548e3568516aa4353b42b6551f8bea1d42a8ed3c70bf9546ea888604a9574b8c5c75053a07e414c70b4fd5a9563f529d0c04f059a193c9d055198eca16caa8bd2df004a463402b82cc859f086c1675515892211fc597551387162dbaa84d50908c15446133950f8bde17f29d4c5c70bf938be6ff8bc78bda17f24a4ce2f12924ea45704aa395922a8c5d9496995a225a45e3550d964e0b544ab550b8b8e4502a84c3e900ba1f02a83c61b081d54162c0872aaa0722d486b55018eca16daa7fc5ed0c01180e2e286110c0553f612c933c90f30ff432287570c52153436c865510f21fbc410852103ba1122888c3b7222153ee3af8759179153e62719224a9c70704a7154db8c46536aa5cc2052971272635889c8a8df1b8ca3744c18d62130299ec5db267951f6371947ca8a71ae4a2953d98c2e4f62940c39d2501208e2cb8822a9ef114c9d951118be2175271bd1111c6e10bc21b841d1cb5535e10785b487bb081c1ee502b9c52535a0c5c527031538b607d82bc9c5338a47164eff8c2e103a71bce37083e10c48154e379cc610647374e2985520a4c1528e289c5b3bfc716828f1c6d3bfe1538efea9eb40b4a79c43b1ce153c67389055084a40b2a77c1ef0a6d53b642587f69cd3108473454eb8a9e156c622514d813614bc0c54a9f8bc200e48a64a8f951e2a7a0d2c75f03493a5e101812b1d2d3bfe14a82a91dfd53a621b841d1cd5461e103918682d701bc0b5531b81164c6aa73d1e31ba1463e8c79372a44b37442f0803924493ace7568ebb09ae3aca8bec10f09b245f2707cdd123c64f3a3e4c8730f9138267078419085e38227f6d4e709c613647f654e79f9e136c7e354e58cb61a1aa71c04109d2467a9a8c00f26a1538632c8686820f273c8118107201a450248dcdeb1e4609447ae491392361204246891292372444241891a9def38347a382511ec53716a708ef71b8a36ea77bc25504b63bdaa70cf5b1e4209446f44dc5849e371287ace8f02be3c8a113c02b21ea089aa6fd07d09ae41caa5ac21f296943ee01b84e321f552be33894ae8fab020c14687d4a9bb177ca1c520b8c160a54041920b0159536e2ec8f3a85430a8414d8e7505320a82a44c1e506d52b8e571948915ed536646889c6a9a7534ca6c8b99091a2dfaa6cc48709062e228f2c20323c92b5e56b847115a950262a28c0494470d3c51152a7a8124a9aa6bce591ed60a347984f739cea404c1488f72a9ab4a74263543d8e9617c4a4a93a0a80b1d3ca1e4ee79dce135c7665089a1125012a1dc5e12875534e5cd8b8b09022f0aa1cc28d28715346137817d07320e0aa67c26f07360ad2a66c6d902e6154428f51f59032215a874d1f521d247b2a0cd27b0b114fbe0c194189bdb37b40748e4ea5431d749f792a0a9973ad479183011efd53261f78e5ea98f185c227840ea53f4f140ed8366a2bb15d43914e8b84123a2a44fd15d253e227c21f843b205553162b9914aa8e70e2c5b64e8b814e3a2a8dbd3a51d69392672480e91bd101a61aa86a3029201a24e2c207138a29b26cbc563236d272e0948147069e0b7c0b889cb28e61cd46cb87dc9d8b3b148f654c383d216ca8dfc57b0e4d3ef61c4838b14a53ed62b991be9f673ecc7de84231f69530601d80c4833f0e540cf4c1f983e2e7aa5fc1c5229552f61898ee2a97715ec39454b983fe24d2a5bc69b1ddd20ee0ff81291075468e30786369e3308248d14eab9d563ddc1808f1896eb0e2c5ba46fd90fe1bf2a5ac9550049429e85384aca25b44b407854b38ca62272a58d0dd21e55276a4e89eca95f048c26554ad8ae21c8aa55cded07de3f3a4bcc95712f20d54491544786aa511aa54c12d061e40cc82683ef1c21529e24984891735515e0289456a94b00ec03b54478eba01b424791eb03c2511a829c3ef20a5528e6de83f11e81528681690670846) (q (ReplayFast.packedGroup 6 0x107433281df0a6e079c2d8445d88d616c420e868f0b2a16444e48c53181e29cc5a98565072a0e9469a41df82da10742e5859103be15bc27a84f10aee117452f8a09167a04a465b445d883a1c4431b8c3887c311845f887c083bf05b420e87110e821cf42c790c10d3505b620e846b03be05b432583e10cca198422e846521761452232c41d0b26163c2c88c450d1a4cdca9c445d883a0f84332864b0b1e11aca9c845917b5116e0948b4c87c311ac32583e108ba05b42c7859111fa116a22ec3bb07720edc375445b9072266cabb86e70baa102c3e088af0ea10f8622d864b02da077c20e85930b1e16442358919188a245c2738bdb07c220e42ea845d0e8a1ab4a8e445d8a2a07d43e0861b0ea1116e0b6845b0b2616445de445b8c9605b40ef841d0b2211ac22d91d7247e1994259850b122a117433b87c088bb191c888445b8c9605b40ef841d0b1e164423281f108ba116ca9c86770e8a14dc259891511651196205864b02da10742c8846b08ca24e433189130772175249cc58f083a192c4c0846b08ca102c1dc85d502da077c2c8893912292606332853703de559ca9c49398c9610742c784b30a6e07bcab395390c9611ac232840b077205b42c888fd0ba9243e37385d5081614e2325c64b02db47640b6890f0ade2f42487c16d03be16546018c4309062f82486c6630cca4eea484c69b0839117e0c486ef0701077e0ef845f0c9716542c88bba83bf117c2c9859508d616bc8e091511772117c2ca8571127227cc22f841d0e6a077c0ec87310b2a292433a864b072a2c82231c5ed2601117e22f85930b2205b45f7845f08c605b42c98591249105b623181eb02d9117e23181eb08d616dc231845f0cee1ab42c7841d2a72133c34b841c91670ee42359576916335d421684351a7e469c64748af8e8a142c5f8467781b207d42c7846b0ea219dc1db83e10b2222cc37346778a3214b4230445f88c607d43a5845f0a2d12fe25f8d43085e360a325c5632486365a25fc42d08663512232c64b07c2119a231c981083a163c235864f0f82119c1dc840b07c254e42ea9179059d10762358d7f1316534c23286770b5e16dc2b8856f03d207ac4cb88af179e0f2c3e084630e96192c32391a3076e145420e952b097e4e7c48485d4915f265ca69846b0cee16dc0f581e9131616bc2b7915108ca163c4578999121e24344e848af916222bc4e8c99b13a21d2c41c84bf0a29274637387510f821ac420585d49333534c2358677131616bc2b7848b090a2f924cbd4d3131611ac33b85af0ade45442cb8ba929a611ac33b898b0b5e15bc2b8915108ca35fc2cb858f132e1ab44e885250ea2468c1e5841d0b2e2e4220ecd7f1316534c23586770b5e2eac20e4997932e2ffc24589989757148cabc91a92afd2ea66158991134b122c5fa467788d6262ca6984650e7e2f344d285971742165ca698763134a2eac2cb8d7f29a61d944d286771751266661e86771875265e4cc8677132d2f9eaaa93f5273d2f362b7927b03d216c24d2c46b1316119439f94931336534c3b285fc9337171c2e483e12aed264e5f3935b17991196a6985970b2a11944c987410eca1d8c6198c5918aa304c24586292b0a26924c9c46b29a6165c2ca91511326534c4c5846b0b5e15bc8a8859517da266cab88c0297db534c235898b0b5e15bc6bf83cb2b051076643841d1a6d24e62ca89a718ae3052232d4d3131635fc2cb859508d63dd449c867708ca16bc2db857103d630d45e787c088cb35fc49c86771eea534c4c585970b2a1d8c61a8c152ada11945e7d5812af124e623594d31316165c2ca8939184e15bc2d8820f132730c44c9848b17ed24e6a69898b0b2a11acab9856f135616bc9dc85b12496083c97d8939131230442488bce9273165449c848509162fb249cc595134e268c49c86290aca360aac2c46525f635e2ab9c59517593dd635d94d3131635fc2ca846b0e8216bc8a885710ade3dd4ab9956d8d7619dcab68c578916315aac1d5792155560626783cf008a4c3c6ba85232aff32dc26d8d68aafb060c012557ba61e35d2abccd3f09ae13746b485231ae94c46006931097e7260c5f9848b17a555de41c846108ce102c0fa8f0b0ba9555669f83ed1a9554ae3a09491266e099436a539f9a7e0fcc63650bb83de07d49cf853a9873555469f4bf183e2116c29d4bdb8a2614440fa874b08cd0d3e1a790ba93a3540435689d097a316542c98bb893571d8ca95498baad655dc2cb85930b2a11ac4c087410eca262c5f48bdb08ce0f842fe498b8b2e164c23585fd0bda119c5fc848318712606ab5846b0b2645444c58bf113022f424c5d5791356120c4c55579890a124460c55778b2e164cabb957917b62f4406c898189162602abcc5970b26120c2488bf901b2262aabbc5970b2630e45f88c1901b212144d55575a5d2040aab5c5910b2655aa924c0d91352121460b523f88c2118c3a3923ea3af14cc29a8747249124460c491d6921712cc2ba937c9167242c4598485122155ce4cd95718916310a7bacc13182a19dc601441d883a3512643c42d09ae10c420c84e31ab2321c65694e31aa11bae7ba84608dcf1b9c37585d483c701bc0f1556f81b2119a0f1c35703c5449e2ee9126aadb269c33b89a4aad72fbc62dcc170906316aab4c7b9267942f699b85fd0bda119a39cc09b0829) (ReplayFast.packedGroup 6 0x227473788e307fa4eca89ec9030c5223d41dc9255227a23ea92ac57324a9506610288baa79f008c00d801f00264ee61fe88eea73f193c9cf53b3922223ea9cfc3b7077203842345381a0e240ec26b907aa4ab05fc92a508581c24212789c3151e254dee63590e7023e050a9bbc66d09894dae7f38f4d060e4052810d0e70a293c5e7608f310632408217ec2fd062a304a17ec2fd1d260bfc74142fd85fa0c5c78b5363a4a64ecc166511184de44429adc7150e121d429a2d4190b193b161c78ec4a67319a42654a69a05a41a42718edc8aa715042ad855314d1442e2ae820322154c062fa86ad26014c5e23a8b54a5c3083ca804aa592f62a9294fc60f0c221d42759ceb329ea10d472f50bb8bc242ea921d243164d492e4e182d7124549267778e8f06063a92921c95705ae2a0a91fc30f060e406a90ac2bf242a46427b8d15f26f617524dfca2b137e04c44f047c3a0d23b7482a8f470f863dc291bc6af2591489e30786152361481e79682991cad47660e093b888fb254423e8b08a3af494c8ca91d69e1f25c47878a8c84fb09f432491b0a3af42bc16451a78eca47028b5c27305692d765ae89f9068e2c9a25bc4b72247054443c5111874a0af286bc68b0ba942ee01c90baa18b2d542448962a1774b841e34105841e0412839d253215d3ea616b8a9096f30e545bc4fa1896e13fa7cdc74705913e6677684e320f93e3e218803307893dd62c685891eb3148c27f4f4b810a02b248bc5cb122d3c3e16b8b9a9e1b3f842178ff09d3b4f040654e8b9d3a3a2a759c42d29e53aa615e809105693a7620c84251ce13a2e82a84311cd5398e8c8809505990b4e54f93cf05a6539a68fc5e11a3d38f638d92fa9bbb1c6c31b4d4581ae0b32643c75f164d21e6356851488e311c443c4c5b8c2a0abc9cd450788924ccc2834c598c522c6a62bc6b91e95245e139916087d7245c1f54c3389ce30ca62ac61b0a521052621d349227e104261ec09708a2104261dc573027922ce29495068767092402d82ca805f10f47c8843f005e3a9470c84f31f55084e22687c50016003498b83e6805f00bc00687c4805f0f2c21f83b318763ea4459821300960f2c267843f1f563c4c278802f1f5d084e7cb8213087e10ac1e58c551166310c61e4c558b8a31543e2800b07ce11347ce4c559f3213c47cd4c3d8b8a1f14787800b187311341f3421384260f2c61c84e51f51084e21f82131f5522ce9748ddc842710dc7d283cb099e13c43e2803f042610ac61e8c431f4222cc7cd4c438796133c215802f00923d647ce954d1f2d30f678788b31e19084e02582131f5d0ece2728faa84273c4c017c10f076600bc109831901a6431499c87ae987710dc7d24c39887e3eaa619c6651863148c2654c2586060c5418c8e9c9827304c18083131f1d304e76182fb1d51302611b82cc97ff05c41c781a097eb09947f0497b953a0b5c4bd4bf389e252125f8ca2f1f7a28fa0a0c18d02812fb6291917697cf0b7c7bb48438b3a481a40fc56111a9075e1fe86dd02ea477c290884303ae207c2244be18a064f2c27f4bdb82ae1ae486b8341046e0d7a5e8c5df2701223e268888e979f082c0e5488f8bc2223a3c3c10f26ee0c4c2de8786979b07bc1c04521895a489c2904bbf89123a2a5ddc5c70d310d261c58348977314942624bab9fda3aca5d4cc0927ae3092477c8f311de00925a9c4350866398a170c11105c129ce309841493e727bc5ac8347163527462fd85d4935351ac0fd428b9c660a2c71e499b8c563062458c42f116126667e48fe909b23ad24cbd123086e10bc72f498b931653a482a842b1ce1262e8338e79083e41724c0c5c50bfd24e62e485fc8b9f173c31b49198b9a18da167c21d059d245e863909e922b1abc19e491381d202b2484d36b0f6d22ce226841291630ef44528431085a39f2457ceed207a136483946338c1618ca41aca591816157460347c7a46e22123dec5df26c653822dfc4872a9516e602180c484d716fc2dd85b90f7a09aa2dfc2250f821ebc2df87c68f834d14112434986920b7c35286db0f82221ca1447c18fb61f9494f46eb81c217e233bd28102fa45ac0e580412455198e35685108b6320fc41a44618d1a175222ec64d0ea110762f683e282db117420e846b02da262c23086770b6216bc0f387650cc61994275869288c305b422e898b0ade0f2a0b6c46102da165c5c046778ec615c42d746638a6e1cf42d74187830e55f2325c03b2ab512fe2c88597174911962e5869888c305b45f3445d8b2e16440b68ba483bf1c7431b416d82da1cfc232949308d6118422e81df0e8216444cd89130baa102c3e080d9131a2fca232c59508c216446078c5109062faa230c59508c22e5422e816d0ec61cf420e846b08ca15bc92585b10816079c31b853709d612fa232c16d0ec61d944844461883a077c0b687630eca11ac22e873f179a1a4a22ec5930b2211745f7845d0b26164462d445d883a077c0b6876308ba1aec34a445d82da55ac2c98765177d0f8610785b083bf05b40ef87652751077e2c881df0b2611ac0b68741083a19942ca8c4b17de172c60b8485135203643e0910f0e7e11ac465851483bf1074332816d0e821cf423583e103be4b2c29b93bb03ce07bc22e88b108c205b439e841d0cca077c29b81ef0e7e16542c88515181d11860b6846b0e7a))))) (q (q (q (ReplayFast.packedGroup 6 0x175277fd0af18863bfcaa0414b9af635946a08d570536194c0a54feb8026430430e84609f530b0415b94888f130c444398789228d3dae1d68f8f0066456a798c14307493c3693993829b2f080c6cb48d584062352043c4d1010d1fbe2ec87ee9dfb0e6c8fd42fd870e0bf2458c46b11613be6371915c977300e49a64a6d8d5229b20e9c03903a519b63368bb897a300c45e846a781221a9a658c16d196134e60b68d389acf05b46b34cfb82da33ea669c16d19a5353e0b68d4e9ac305b46b04d6382da358a737c01311564632004c593001138d61018e349c13082485349cb8712272a6cbc759221123362e991a08dff171c46645518aa21bfa696c3bd1c111f5601887d495f707fc6cb45a5872a1692536c5c7292d24060ff8a6c8e77165439d48fd8ac253aa473c35527e5237e3b1920091b31b5c39448b982da34b212ac2551df122ae45c92cd115522e696f874b15f6237c47e89010ebe236445c8147246a239a47ece6f11f93a2e7888f2105ee3a32450c6db0a9a0ff48e242cf81c2193c16745b18b622282737d2cd25be086c929821d058e07ac3a092b89cd71b8c39349198312246272fc20f114538ee106857d0391381e83993ec9c0b193c8ca4dd58bde098c8ba434d806e17741a64c258382024c8e84c0989be13647f54b4d969a124c4af494b8926121c4a545638a96158c2ab8c5e92e70e3c5954919843e08743778384920f080c2ad8489014e429a3c3c1950f0d24165d98fa912e5240e92589f891ff004c34692d48d4f0aac1ba414d8d4e053246ac55711a923ee13193ec91ef1d1c39348f58d5e0cfa3bbc7770f360672479c7450e4d129e7fd900f2006108480e434f8eb60d3a0a6c4a7029923be103940a91d7082c05f93f691c70d441ab8b2891c3035c60446fd8dfa215a46ec4990946231e06c84689187080c1dac47b076922fe35792c691770a0c14c8e3a915b07cc3a8408780721784210934f010d224e2f0944e90471abc19d47ef87da111c7c7880f26bd1f062f080390f8112c62ca859309611f7e0d18201225918ae2f088928ba33a2ca789027083e397a2e6c31506263bba238cf0d1f910c9694d8325204e10ac72f446f8b1224441d243bb9f920bd47c843b99efe0c0c7f943b78da24dba192c42306490e3601585e70f810c9621e8e6a83af37e470284231c29074e2f0822480e3177403840238e8a1cf436a401fa31240fc77784d920e9006e3a28724802723740eb832507760ee40e9891111f622fc4838395273e23d4011801b003e004c48191bb11dd074e0eb8325117e241c1ca83a5064a241c479891903a6240a192c903064a23ec45688f307720eec2ba88f70a7a244447181d7117e0e3447f82030b7e215c88d881f11b90c960eb88bf071a23fc2a28203064a188c9cf88f51dfa240c1dac64503490e364118763041e16cc9cf88f511e60e3447d83fd07690c960eb88bf273e23d441183250ec623cc1c688fb07fa153c1db83b58af623dc47983b5077223ac1df9026876f0ed41db83b90ba2535c814904901f6381c1f788ea871b15c4456432587720ed4479801f0026075c19280cb1c6e4e7c24c43258046006c00f801311de23fc0eb88bf0ab6080ca6788e3273e23d423785a310ae446c42a883d23be23ec456857511ee235446e41d7871a075c8d788fe83af4e7c41188f5064a0e34481864511e6470c235875f03ad0e361c688fb120e240c9cf847111e90e36411832523864e7c92a8498864b208c1c68907064a231c9cf88f501ae007c2e689030c7218ac3ef823727da35148f3874b11760db419d8359266d0e362e6863b273e208c47a88f3064a231c06b801f120618b43f7839d118608dc8f34325864a231c9cf88f50b9a240c1c688f30c7618b43f7c3b928fa23ec46388f307fa403c1dc82971e890e3648183250b9a241c31c939f11ea231c31583b907761fbc1c688e3122223ec238c47111e51fbe411939f11ea007c2e683b90776403c470827f23621d1c9b387ee91c34e7c47a80230036007c00983b9077624449dc88fa9177231c00f85cd07720eec45d8f31201e0a0c4708f6a91770ee41dd8297071a3d1445d88e291c309fc45dc9110fdf4f3c47d47df9186231a192c8c71186238400f85cd07720eec192827f12220e7447d88dd1046241c463939f11ea082c06b85cd120618e431587df038a03fc45d834704ca2bfa3efc3b920be23ca2e8c3b50772227c47943259046231c2e8802323621d1c3ef832502fa4d5a3efc5cd038a4d040f243259046238c1dc83bb23621d1c9b388fb01ae0b1c1158741070e23849cf88f511ba0e8c92f87e90fd61f7c3f78325120a309434888f711e6151c8ef4c258b9a18ec3914c13984a304a642c3011ba923e6211905680d71d6c03548ad87720eec9be489d84de0aca411c903115a0b54463939f11ea191423f88f3104623fc24f82090ebe22740eb89070c5215640d241d7a73e23d41dd90a1243223ec471854103ad2276456820911e6191423f801f076a004c1dc88bf018a156c71b86230349208e47988ad11ea240c00f801307720eeca0c889d235e22fc062882311f61b8c2b88532904722b4053864508fe03441db83b907760ff40b98c85104622ec0a281490a2623e244ec8f311ea240c48389190eae18a489e88f3115a007c00983b9077622fc0628565014e) (ReplayFast.packedGroup 6 0xc4e66d8543010e35dc59d84f51a660c4c65c4b3b83ee1b44179927f1a31150e6c08d33062a336a118c26104610bce17982fb19b507de0fb854285e7329c69982f319711d36005924c85e7021c6bb8d9519b60c0c6c041f7994232d466d830706861d340fb82f3067a021c6bb8b3b0e3e34ca59dc667010e35dc34c84f519710bce1798b3a996b0c3466d42f38686021c6bb90911b2a342466182f3199132866c0830f19b532661829192991716742cf83e498fb0af415b827784ee0e9260dca8b06a227b260ccc6f07de350259dccdb061a32e2531cc6f07e23592530c7691a9128ce01e813a94534f0401248998bde1802447c59d0b3e107209ac037026a450c1e147c780624bb2075c0eb0f8d1e2e2ef830329c9147632c865b0a3a335a3b9c59d0b3634443b48d528e9316742cd8d1b0ed235c23a1d46d23c6224a28ec89b19850a3e44985e123c651b20f9c4471aad07366888d13088e343a0c9d1291921021e2cd8c8b11320a3c3b9808703261d2460d87430a7a1ca43a781f903da07cc0e682af05950a3e2cd859f0e92306c3a1853d03261ca4318872703da07cc28e8cf90f1619dc14781cb1bde32f228ec53d1916226460d81930e921d0c39386750e52166c2cf86310b3207b40f98409111e14740e58a29249628cc5308ca114c5223e2ce859b0b3e30345fc8b3b183211ec44741938b36322c0c9889898372264645859b105e22640438c8b0b360e7c0c94899991632d2447c6750d22328460d482fa8b6290a3b9c899136d15b65ce89ef06aa2c6a28ec7731aae14746b5454383f207dc0f681f31a450a3e0f681f3210638640e44087991616645cc80871916166ca2d40879916021c65a8c8b0b36064e5cf8543172d021e3788c990326322c29e859d0b36167c67084cf1a3a021c992869119b635046b580390bc20f243fc884d0ada14746ab865d1b36103c6bd828f1a01021e29e8c8b032632646708d1d026e133c37887490e86166c2cf87230e4e18c414281bf073a2c6c41782f1010e335c6618ccb20023342043c88f060635cc6a380871abd223e63e8d151a223434447851d2a41347609b87490e8613dc39187271b02336c142839d16360bc485a4ce1991632d42cd8b930a7e2e5a65eccdb1a8234646b580871aad32d62cc8b9891df05244774c999916290a0c9cc8b0a7a07b40f98193039232645214ca1840e0d549504c998a7a07cc0f681930392166c6458ca10a8a32e464c8a32994332e429e81f303da064c0e48c8b0b32297c5198129141130166578a650a8629720c9ccb91916064c6028ca0995f15142ae8c1c980b226c6bd8cdb180a3464653c30119b53286650859b0b3e4e1a650cd6b1916166c28e8b96993304a45034c0585362ab2519cc8b0b32166c51941938b36167c8908c8b0b3a064c58d8c990ed2349c8418ca1194e30146af831919a1329e6b9831919ad301628e84d5180932862cd8caf196a43c46534c9999c232f464c8303194133869c78d1d06023382693c53d032613f2530c47b14c2151460c4cf99916166c6fe8a5794ae155ca044a5794ba14fc52c42858b9618ea0c9c63f0c46166c29e859d03da07cc38e863b039617142e5861526a24a4426691330a7a07b40f981cb0b36167c8908c8b050a064c6558d271a92066498a41938a7a07b40f981cb1452111c0c94a29991616642cd859f17f22fec2a28a56832732e429e81ed03e6072c0c98c8b0b32166c60b8a5f0a3a066469741939ad6322c2cd859f0a3a306452e8bf90c8a064c90e428583e614f40f681cb191632bc6958cf903320a145144c8b991649546ab4c8b8b32167c20d84290842126469d91a51915495632e9254a4af002c9a152558b36167c8908d7b087e32426fec5990b3637f45358a5f0a8e29e26fec5990b3637f447e8c06a4974e349c54ea78eb247aa748ce9106323a9a91acbf51c190f6608784d907b1470e8e181510a253a6e18c8e9aa43f1ab436a521b89264a824d6c21b0da2099a030c061135946d63af91b4a42f451c0e4520182fa0e745e74f099e660c1478451fb818202e480151dba15617e2290c173040614828eac0912711116630985ed0f8a002c00683e707d2105422c8c010dce1d442fe876125f5471614d842f2875242614c80e900562424a7e51c38a22496c35882ee8c674bac111428f851e176c3fb886d0c661bc499351bb9c2a40f41f9906680cb17242f785ed00ca009285cc6e30e49023e04790b8a3431d5c314926ea31b15bc2d981e924f546261cf81cea2eb011408c84ed027d42a62f7821b0d9a4304a9c861d0ba93dc62f782630c0117c62f8951e8b63179c02883df215209b20a6c5b10299004e0098f70a1af004c86b5161802654c28afc01324ad245e009891693a3004c4e8446180261182325c0130c95243e009890e8dcf004c3734c01802630020c3c013030d45760099516a2b7004ca9a511f8026447a8a3c013242d44f60099532a26b004c8ed512d802652d2406c013101944ae009921a8033004c00c4839802620e288cc0132769442600992d6a12f004c84b510580264b52853c01322094296009915ea147004c90f50a18026475284cc01322c11cb6009872c9123004c448505f802644d2824c0132255074600981d0a053004c88c500f8026428a801c01321493fee0099098804b004c01245d58026)) (q (ReplayFast.packedGroup 6 0x1c9d5422f800e4f1a116c0072709089e003866a842f001c9434215800e429a0fdc007253907e600390fe83db001c2f941cd800e1cb20c9c007225d0646003905e831f001c860414b800e42c209ac0072159043e0038750821b001c0fd4101800e19a49fe40ada27a1b52043c007034e42c2040c00700c20f9a03ec0070c323faa004d2991809001e66d859f0202001c00493f5044e0b4421880330326178403e8cab07da0f143fe87b90532374203ec22705a20024218819300fa367c894800880fb021c6bb82270bc20b4400484310066064c28d83c50ffa1ee46e890e5054601f46ca8d3280fb133c0438d7722e6089ca6f87011a6500260048c91099e001c0438d770b32166c9908cb88013002416882270202167c9fa807d07da353203ec59f02024fd40438d7719b602048b98227007200ec0c9874f1a3e4ab43f987d300fa35241268ce90436015c6ea831f05c202b4687407d9b9601f46ab40ad822e28a203ec2d1044e106466d8039255a111c3fa88250326489414080810e9e07e41658101010e35dc0e0803b05a2089c0c9807d01c60b4c24a4081800e32e2004cc7905a2089c08081930b36167c2f08009192618c464493f50832320c3a18d9f28da0fb422387f5104a07b2004c227007217840438d77000e31d48b98c8d05a2064c2cc859b085e222c6cf87f9054a21cc63f8d9503862dec64a4007844e064c00484d9000e366c32e8dcb1126336c6cf8d0518f6324a003c0071b020024087822709b2146c01b82d10326021c6bb8081085e10646ae8db91082063489b92ac8103355c113800909b200dc28d83c30fe61f4c3ff859f02024fd4168846b077a064c0fc8d4d1b4e33cc10d8dd50bde0c7c1708d190cce004c0a58cda8013223c003c2d1044e0204003842f0832224c00487728103089c2ee851b006e138c1e387f910e61ff43c6867507a5001e00382270bba146c01b84e3078e1fcc43587ff0b3e04049fa849b04960b440c9859b010200243a48d0f0c621dcc0c78da705e6339410e86150bde175432b90fb0d7641da004c2270bba146c01b84e3078e1fe443987fd0f1a1fcc3e9849b0202019c0c985990b3a166c32d8c19021a0d349c885a705c643ec34383ab255207fc3aa8009217e365c62540818ffe167c08093f50936146c168859d0b360b743b487491a9218c43b98da719de015c1188d2104ae335a003c2270bba146c01b84e3078e1fcc435859f02024fd42ce859b010202b400382170c1604d40c78dcb0ed5063e168846b0b3a166c3b9931b039a111c5304135844e177428d803709c60f1c3fc88730fe61f4c24d83ad0326196c60c810d272243ec34387ab0eaa08bc45340078102089c2ee851b006e138c1e387f910e61ff43c687f30fa6064c04380070cb6306408685a705c61a1c0ff9244800f02b411385dd0a3600dc27183c70ff221cc3f9886b0ffe167c08093f505a2064c1798d9b0ee6182409a86870b8235342238405000e0f6a09ac0ad0102089c28d84e30326021c6bb86f7113609440c681c50f9604d2056c2270bba146c01b84e3078e1fe443987fd0f1a1fcc413849b0202019c0c9810f0cb2432ca70917d0f120f6487d81ff0de642fa040c2270bba146c01b84e3078e1ff43dc80d3015a1ea404082150de606440c74215844e177428d803709c60f1c3fc887303261474343418f8b3e04049fa82d1044e33046cd87730fde3332040c215044e177428d803709c60f1c3fc88730ffa1e343f987d309360b440c9858f0cb6306408693910b4e0c84171868703fe0eac116818f23da3dac04087ea8323089c2ee851b006e138c1e387fd0f1a1fcc41387f9093604040338193021e1964865917d07b243ec3c48191217d1ea605682270bba146c01b84e3078e1fe443987fd0f1a1fcc3e986750b3e04049fa82d103260f4c6a687ef0f52375418f93d30ee6366c179c2f319fd02b611385dd0a3600dc27183c70fee21b43fe87830936020c870829505ae02b2449c22705a210c4217865d1b96324a447c0871aee36049a58d6a90830b441138419085e166c2cf8cdf0c6233423d4cceb1b36338a24dc49b19b5146e11382d1020216742cf851a89370b4411381010b3a167c24d851b87da146c6a6449b8326089c44987b70ff6178401b82d122723e3c54f849b192610646e58d5c8937167c2cd80871aee18c40c9822705a2347c54f84cf09c610643d48d5e87a7089c2718037024e0ef40c980871aee16642cd84a52196538427f91bc85a316642cf9374844f3504974810083e7171c30041ed85a60b4424a410187a631bc66d8193111e35340258101108235042f0849b01c6096411341018b32167c6b289951aca0f4c4478d4d03f207b408091a51a82298c2cd859f224207cc5e54a638b36167c20c938687a70f4c447884114c6353244dcd2f1136342a420c1f90b3207b42cf91a5108130662ee8c9896f72deca7043d3911e0f4a2a1c5c70d2d0f4e60c8d4c86272c841e98b1c85e7226c67a4251810e31946bb41f789e650420c9c2f31a32150c65c81170626021c6bb81c3194231bc66d81f728221d3487984cf09e6350464582311a9a33cc60c82510325328618982f3010e35dc2a18d191972045c0e18a328a87150c6c0831919b52cee153843d2875064e0c990ba8a870c4c0438d770e3e07dc17983b71a31) (ReplayFast.packedGroup 6 0x454a1e1c6151c02374c89e87170da90a5e6c794c91ccd09f61ec863a811f31d484988ab02360a04047826300e601d407c80fb01e64ba49f6837324a6351410a8ffb01961d0499b864d0c9242940fd81c51176535c230827d19422e0a13ed0891125023e66480d702360a0413e820f0eca454ca3381c5191227b46ab811b0502071494885fb04ce0a6c11b8041011e0f0ca7187f684fb33248d285fb01ae22ac08d828104fa03f424c913f24a6193c14b82610472354c9d086ad032234aa13eccc9234a17ec06b88ab02360a049f48ccd13da09f46abc2610da24fb451c8d1116320db43a8427da7d20a0414d804126a64fac74e827d0e821fd26a9c29b1a8e27b2664d3371a8a08dc1308b5f19913536210905c9913469408d82811a8e454ca339383038a4a4214dc51d05363222080c101021d352616082669a8f505414d8daa9a831d2c3a086d48ddb1ba437689d09a774e640c84d338bda3c2a666cccd283934be37483848fe33ce41f68f40818700ec06190d30fe2529220cc4191cd918e61ec86389a570e9c5ebc0b5223d2d86807835c8fe31fc40fc46ef8dde503a0cfc129033d28ae170916e942f2e3c58c8679171927f65b089fd11ce2f5a4dfca2b137e285a693c20b0391348e31f828899cb1c346724d2181fa03d40864d1f8d66043a68ec74506e20cf214fc015053d346e7948f07060a3a1268cd101093d3456929849e99833c9c6608eb89a271d841524d11a6a243ca687c2bf068134360f682489a1743f48e14d0989be167a682c59f09c6410a14fc00b053d210e42186b50ba9241e0ee89068ea349243a8948d1ea534062e5827e99ff081c49144b58ce607ec25a815899f30ba41c28cf58dda17523d2c6e70f4933ce097867f1ddd33be24e8dfe99d70b84674c1fb22dd339638c810e99c7516476d4ce19c3e389c2118e2099bf337c26f84e11f9d337e7e584e31fed336e26e8eb699af138c270903a99a312541f346b38d6e1acc2ea4a2994520b2229cc6e7030e14e2650cca1053622ba30dc61b021d333614d91ba9997471c84e926e87bb0f74a104cc99fe20a6c7914cc38eca16d2660c3011f0532f67cc903c99731b24367810e996b398c1644cab8c2a175245dcd450e8e1d2c039807501ae22ac1b980f91ff644b40fd8672850f22ec71882871e05329e39083a699433ce474784df1e9d326610b81b50352306264ac0e1093d1c2e3858717021d1a1e3438ffe99272d5c1a389ec98ff31fc6f9463d87b20f1431e4c91a7c64f6a644ce1519123fc2646d0af1c6d322e85783249913057c7764c8392460b544fc4c7f82be3afa63cc7610e490a7e00b915c80af098c02b411b853e046c63c4c7ba6f20f6ea4182c8823722ac140811b00f2520c14ed13f23621272141c1f103d6072a08dc283053a0a04a4193c127ba4f0401d915d050203e48d88c5b07b6060408d91710c7d0a0e14e91a5050622ac1408079290646c4a0e8948835f06ec0d7810c98f322ac14082850c76185484c429781fa0a5a63ac281169f489c31d429f85060a7c7964b4d969a2d3a637c8271d19319689f849e8b1f01642fc936280f3185403c43818e8e22ac01d80f900e620348968380852f01042c7808f00b50a0e14d82970506406260cc159021901e6609863880af015c03c4c13858230162f78be68f571eac80a4a8fa5122a3a5f3c5fd179744f40c84b7b8ec21b52141c283168f1854140863a968b1c3c1694b2f818e520c9e040c78086031a531c2d30ba92986007878885070a5c1414a2980764f924d4c3111e650a0e1418f68926f55842fe4927a93a2e32490c2e3018d0a7e14f8f50853b0a74903491d822e0092456c8ad124e2484098891c924f04ac0978932915b249c4af8129126d1ff663582ed029e1ff244dc76120521c8a449d06705363d1a099c13325b1146680185188a671b9c299488f861a0c447a9484182360562413c30d06223d32058c0b104411ff647a833f0eff17ac2fe477d86d60b3214cc2990efe16ec3be477f81da00c43bf87fc8efb03b4042877d0ff9209608d810c8ffb00c47a547f78d5a52523fac46101591fbe791824d1eb91f4e7a3906906063e923e5d49105991eae18c8ebc8f530c6480d4789844e0bba23dc47b0f1211dc98b478988f62d1c2468b448ee7186c20b45318a6222b23b5c6e70a71040637381008ea349243a7c3190e930c047d747438e860c3417a8ea28e873ac41808f7c8e5b0c041868f7e88f72cd4597847b16651c060c2818100491bce1f9825923891a1e6f983ef200d19ae27583ca84a309449484669a34a55d232ecc131e123a1a305c34717cd182660092aa84f309e40c291f10595180e1b690e68be71d8c8f0450b8a161494293810f000e53da02dc05f00b60432075c02d086203aa2f8c5dd2339170628b952323fd169e27a92f48b3f167c2d38ee909ba3b222d3c4d109a63b422cfcee71de5167604c810c8b370c64a7c45998826104430d85368b1f03f410a451da1ea36f228dd3a90d25018627883ca800f001c030449b800e42a224ac0070be11166003845888bb001c7f54405800e55221edc00724290f66003929e87a7001c99c43c5800e4d6a1e1c00713510eb6003845c869b001ca6a4321800e4e9a179c0072a390b8e003916485c3001c33442d3800e54e2168c0070c050a96003937084a3))) (q (q (ReplayFast.packedGroup 6 0x4a542df465d85fa1972849cb9f072a290a846c70f0e06347a734c43b1cd115160f7854496ab06f40d8810c95ef12045aa4475961211d457b505f86d6351267cc18119f1415e9d68fb91e5a0c3475f5055837206b40864d05904a49922cfc825004910ce682859f09c210ca821c6e5045d338e7b5846099c33384671842b087a3b1a81cd111056d402e8058b1aa06f04d409f4c31a796172c61845318a62355a815d443104b047c41250198c3610524f2c351138d1546a5c8550868b0d441a289e49f073e0c7a349ff93fe2cc40948a54a0170d444f74f599eb2140a803c6910c6d186e30b861a8ee71dcc9db82a4a00304a40b44fffa64e18da7fbce5d085240927f5c2eb1b513b4e17f83151e21306e60d8b189537119431b435386a6270c7698a9a9a1b0a946864fe584de0e927f1c07b1fb322647ded4911a893e664558190872f0e5c5954f83a87640b279bce8d1e9a43ec79b4f7f9c020bc27b5c61d0c3232e27b4c60309fd3d9e1a889f08aa304a42a8495b8d5e0f62367cb3f12b6124c59e46c98d9e1b227a8ce7120aa10a48324f4b9e0a18da7a0c7610e4d3cd63b080ac88bf117c9a44f338eca127a73bce77032a3baa793d16f003d3c2e8ca8c55021d3a8e1398ea29e1344fc8b490849e0f043415f88f49e0b17143004f0385ae25d277dd25309313bce576894b15d53ba676e8e71032a4042773c5170a2205446194ee3a10a126276dc5c70bfd3b4626890749d974b3c1594ec9aac2180275ec2d10c75119e41c84669d674294166427d8e1e09f2751c2430ba9332628184ff0ade133259bc74b06811dd60478ac4880f21dc3ba84068d931b241ec84608a8b07a40e34299883e0a62075c3f301d514862a2852091ff22ac47f40139156004a55ccb3715711066235841887230e446644caf8ab632ba742c54d234139ce96f915e8dff172c37f4e6d91564412733c8ab21310b6604782d885b7023c16d43718cde0dc2731c20321f109e606d8278977311fc8d64787811e2ee239bc75b0e6d19de1ce8676806b00d43c342d18c1e0b421b5c08f06d5367e156913e932f265c81e8e790862419a3f7d03b207e1384765442d885a367a238c7ef08e1396e27f85030aee1332143c28725b5395680a8ffd09c63af2728cfc51d62138c7f34e21851e40b2653c667194d067e0ff819e9be705c49384bc59be62f1270fcbc51732157c5d84e1584b238326a9cb9f0aba290a464c33d1192403a220c44123ea12b220dc41920ae39cc212902e8833106c20c45a5980e281452c85a5181534264f68129148110ce26a8d09207110b66a9842d08663f32700c2b706da0af26fecf2121763f126f9cb25072a2932293c58d0b12149c27f4dcb919244d26e4c3551769354e7f28fc508723f8a238c4711aa5371e47583a494170b8428a47bf8f7e282a6dfcf2321763f226dcc2750709369e2118fd89b3f3fd47e5842f1fc5366e5ce8679173d365e6cb8f4705ea3e926cbc7f105ea3e5c1f68f909b2b06046904d81949a2c941c48b729af7060485044c185d613041764d77a01640642118ffe9ae74eb475f8f2d06023e326b8ceb31cee4194218903a9ad71cac85c858492e725cc5894b799f7a2de26b2c9d528362c326afd0030a29357610389ee9a0b410c68290370b3d20d62d092931069355e0fd83d2906b20d42aa855714c91ce62ac855b14a51bf63ac86fd0959106639c91590831354e7f08fd31f923c8c1f6943a9a5b0fc47e04d2ba67e229a421c843021d33bea3e8b069993474c569495592aa0baa653c6650249320e381810e86e30dc4176409b81361042637c0b50176009260ccd2d1bf12d1e6958dc9049a36fa597c8e315f92bbe1b883208b0714942c14a7b9bd609647914a5785a61a5a514c7470e5128368088df307e2401a12dc3f11e69093e12d824f1b8d238e57794648e7340bc8ac8e608d27061c29a4553872228ba21ac1870e71106e21a841b085a396a2a5c1f9183114fe2618c17180e152c52f44c38aa6295a1abc2d30d250d4e471835706a627ea1abcb2906ae2752154c4c302850a8e29f8a7a852304d40fd84fe851740ac145829105463c1214ad4a31e8d0a4e14a82a9052638e214ace55052a3d9a209c4131c6d196e32d8f4c93d7187408749e79ca210ac846477b8bf237fa1c9c77b13d90e461c8839314a52506518855b1665209e0e28ca68f7f28344f5834913cd0f6e35c835c818703e4664408f811e030c4a0428798de209c1878ee281870a04061828704c61efc1ed42878f7e030c140828704c20f6a143c281011e1efc89f894904ce17e489f80c3011e0a041438b2f19dd1efe5a380c2853707d485982cc823705c471a40c38502030c0478f42818728a404780c30da20d64a869093011e046c14087bf0ea2354c14440c3a126023c6418281023628a404780c30bf622ac14d9365037e4f0498987411a8f19243fa4a29a1260a0408d808f266e4f049b28a291aae0984166925301be023c1409383129246946a34d57811e0a6c6414d5386da0bb42e5939a9453098c5144d2b84b2094c77d4cf5821a3336807835a97a708bc88a408f81ae023c596d49111320b324fecb2d13fa2f4a361c75b0d85332607981351ff532862ee85e129b63d5a644c70705e51ba61c286e919e931d61698694917744740d1489385a60b8427f47178eca) (ReplayFast.packedGroup 6 0x3841f2485f9cce0ba44c14727915618d43b1849d24a6193c070823b1cda40a45a28727108615c442f4d33a27e127217ec7651fe901966998065235e01943b182fd0c0252442f5913305fa43e27edc7630dc608ba17ec2611fb60abc9f682fca2670f148a94fdb80ca447c17ec26100ca0bf4390876324f216ba17ec2fd1d1b1b4489742fd80ca3f6c4d5813d1706007c9198e8d05fa2c627edc26124f13f660d98fda9a6743241af82611309317e69995230bf9308e611854f18bd0b461ea863680cb3f6403282d0a1931b4c7fac6cb1cfd261645589849fb322ac1308065130b245c31b46b389d219ca032c6b31fb2098435980e305023fd486482b109764cdc2fe80650bda55bc4c2512f8e061c3c1794fc3a93e140a4c2d251130912ee36886d30bf63f0a032c4990d6603d445580bd016e4cdc2fe85ed08d24c3403281430bd617b42e380f501fa02f405b8261255633a425d90a101aa0d72032c1ef03060192864c2610d66423677d81029feb098435987090e2a22c408182f30932193c0c949859ec63d1c70690c9205922c615793ec8d6722c490c86b291631acc87c826111624cdc4c282af059126164588261073e0acc8398984916325f4251839f0da21b4c1ac85fb1f86160458c912f116126162fe85eb0946261420c8b7e930b1c2438a83ac8d671acc37289850c0a52440c949858d660e6c130826f23f20b1a359d0f9115618d4251897d130a0d643598b19266e17f4385908d0b8e3fd24c2c97d094622ac31a91330562437458c82eb130a06dc381870f045e4302899c4a3275e25ba897d25d036d26161ae813d0da21eac58c42c5880a0b144aa44bd9cce12f44c1ce6f058d25f64be89850916121c4c1512da15e0aca262c4c5003d396e1488e5aa253133c09e9232a23f083c9fb511da27e46c488ac2cb093a07aca805111a4a6351424e50eba15e43aa87cca8b21f225ba882d13f26924212871c21d04760b045e54a8782722a1a0d5c1ab21c543fe06080249e2743cc6a9d4b102260454690453fa27e4fb424f44c389863c4c29f47398e72354a87dcb1f16de0e2452350f985ae2e2a87ad13f0bf2399ca8582c6a1e345848148672a1c3550c20c50d5a6aa3e9a865c581231143160f881c783d6071a84dc09726e52fc67e6813f201e045c1a04b79a9fe37fa4b9c97316f22fc24b9c97317e140d633884f88df31be43de501b9636290c1c48b6c97ab42ec816497d931a25f45ea4ff58f5637640db4f8b9072127247bc74111ed23ce39f88f297c74f2424e4631a31e18c2055d39d01550bfe5f18514836f0bfc7c541ab836e06ac0864fcd801a4bda340c5eb078908a62ef868104513f0e45590290e4d19be92e909b0cde4a327d3d00f0681151e3719376829b151c0a64ed18d9e4e0247ed513176d22464488f408d9f23f426e86ce91fb3b4481f453f898623f429f4f138a7e151c2b08a788a9329f42a48a789da704848a64ebb8e7a16ca746d4af2786439a168c2d10c6d391627f90fd0cb90bfe7698fa685f7391417d82ff1e250bee7d782fb1ea5391680d8f8d06063cb25f1c7450e96210a4bfc82505dd22c63d5865d21fa007c5f2897f09262f8a367c4d3206915562aa86ce8f5722c43d545558aaa4312458c8b11e9a0c5c74649218366248229dc6e70a7528b64a780a7145936de6f180e91c8936d600b92f28b3b40a439240dd800e043404080dd0049025604a859c84b736dc12d8db49b6f0fb41f98db69d5b045c1904c9387c60f942e2935896a74354725477d811e1df2510cdeb16a63f2249fcc93163102ae228810c814b02ac51080a5127d369630d910e99bf01b44e14cdb9b4a138c70b4b5387de3f4a4a9cb531631251666f8ead19b63aea48fc91f12a6253c059894493d727ac9cd46fd8ab21bf26d3cfcd1f8610e46d34fdb826e069c00380249f9b3f347fa84211fb52a7e7e28a9f1e41430634785d4a17f030405c8dca9f873f2c2138fc2a1730b8c0624de191ea0d12505cd330baa30045054dc385c213126d7cdc3061e0be46d74dc39bc20bd46e150b58dde1622543c137212d0d161a28a86a163419c738843f20c941067e4943b1e4527964f28f7c9fef41047fb4e498bda11a222ec21d08ba218a6deca7b1b7a097453d4d879b0e3922856c02b25d9246e11785d4849f093c48d49318d660cfa055c0ab015224c282dc42320b50ece2f783b28317003c3e24015802a005c0c58006a1531acc19d46898c3218740c743c3843a0f0a341c6890b7a1a0a038c04b00e1429e18a8fb6a13b0c1c75f4255811e0952822c2f5061e3eba4f2cfe706063c8212ac25514fd0d2e1b5819084ab023c12a4345868a27541a58b0c84ab279453d424f849e0952431c6cd0d8e064416986988bef013c863909f0a22144c2fb88629b7b095c6de425584aa36f2820d23f1e5a0c2c7a94ff79e463ee418a8ff29f27209417849e59556279453f4ab985de43f48914ab795722ada734c74b24e91556245848712c10a8e2b1855505453986a398b9e96a72e3c1ca8a4091630c54a5e47ab8f563caa452d0e70cb9106e45288b116a6410421b8e608833106420d8e691fed3ce64b8847f172139fe1ec86369c87501c79c4e33a08a0c0c7c94e299cfe390c71948fd91fa29aa32dc65b1e210a2e714828a936f04c409789b6a127424c58d5099840e)) (q (ReplayFast.packedGroup 6 0x3b6c34b4ee3a0323b8a7c4c7410e8e1c927c3c36d18453de63728f578ec61c9279dc6991deb1c140c74b2fa14a32e2471c8e3165d375e24a83e8872f0e5c58c4dafa7521a5a63cc6e518f134b67c38dd707de3e221f6c12d1dea0fb41878daf05ea0fcc7ca43ed9faa34b418183ed1ef13bd6a5489e48b9317243004e919d223ec47ab83011de908b61168f2a9943328479d4f418436018c0124eb79f96302475b4d01915640a47a0409981320ddc6808f929d173fd48824397a8c229021c8c391072d38469798dfe9b77023c5614ab7811e2ada696cd2d1bc935367088dbb0606376a3a1c4391a990e5e1cb8aaa8a571d0c745409b8a56026a7cfc9730a09279e03282b68a0b279c2824f31a026040a70dd2cb1e6137066ef8dc10606386a7a2d0611e8a0c0c7cf4f4f9f5641ec1818f4ea027460c07f482fa1424b722a0c5a1105e156c2a04ee1a14203fa4bacee1040a25d27b9c1bf29613b8667f89f685270a4c7b94e759cea3b840ca90129db310e42118ed89a17496c685501f8efa0d722a9c23724a50e5e1cb85529d3f0dac0874cff841233fa585ce9f1de5238e471855f161524860648041124116662cc85348d6f06a409d43ad8d6e0eb27e3c4d51f8d3efe31b9327097538c685a83a4985f39ec72083031c612efe2c885950b2e30ba483c907177d3d56368919a9e5f1c7425d4f25a35e04f2786d0d7227a0eb2779c041027d307e308818e94fb25cc80b4a79a14e2c92004cc1f0012297c53e854d14f1387e88b912c906b20d470f4ec397523efa743c6351795119e7928e8706160c1c7aa4097812e119a2a0ca4d0a82292a759c71b1535096e7f78e4b08763f220a1d313233e050c539425184a2495a03ec5c500f904b612d812c995f4a144d44c1f995e307a735c763237d38ae4558eb299f3008467c42a983060aa2655c4f52909245e4558916923b087c48e4c89843a32aa25ac1f509691ff633387fc9827086c60947f19e1a4bca2a4c71319110e060798380810f079c043407d843a01f2257c7f11e8d0a8e25782a30a912bd60318266956721cc341494f93524c1c5ee447d88fa38ac4a7847f15e902c601880b095634fec0fa928a946b04e409b8024906728d451b883313612abe1b58cb495530dac164448989123bca08fc2ef05da047c8b649518ec615c4735494b8f522a9a0a6c08f02991226554894b09122542554c94f09162c22553c08f155505365548ab1155a2abc559814d154d3a4e11b945295cb2b947f3477d846e1df2737ce6f214a0b2a120d27d04821d2c6e54e879e5e0c3c80f49a99c163b0c74989a91d0d3a4e18583091d25429e10489569f773eec9b5830b061e3caa838d077049d3eee9b590a71e413c967928fbaa013127c4ca82869d870c34183830f1d853ff619d83390e7e530a796c5c71cd9382e7f98fb9062e3ad219fc13d236d08fe11f833e9847209417547a98f521734a478e8e983f48b46114bc99b1a00fc7054bc19e722e6a4c6cc1f148522465e0898d14a51f0e1e690ca813f05ec04f43d7a51a0f5a3d4cebf0f523cb225dc7c3179212ec1568891227e468c88a489189760ab403283cb0f8634cc4d547c392fa128c03287c5001a12ec1568ffd050244fc9b987c28977019425d86370c2a468c8048ffd0566010c9e082cb0506031225dd009179223dc25d95631122444225dd0091ffa2f24251897d0f5612ec921500980ca402431b8615234a0aca804c065201215ec1e5500980ca46940328bc9115618d489e87090ec240247fe87c52a7e25f4159800f0f56490c117835904de0bac878500980ca469403283cb09460acc2bd92ce98bf24cc2ad8960933b2674a8a944a933b257423b89629323267423b899097930d7c0328ffd0f8a0f2c006800f0bfa17ac2f685c707aa18dc99b826111560f1427e8eb323ae0a6c0f8918b18be13325e0c54f0aca2f024c6c54d149525f64c6897c92f725ec5e444db9dd641ec26d907085d30ba41d24ffd879a01927dec239212d073609b81cc9f33419483484d320c501960328f9784ca3f8a1b7c36f074934be73382c703e234ba7c8d267036a06a40fc4f4d8e9a499a717c00f289938861388ffa8fbf029c3ef4bd580625142582d2531609061e0c3853a96f309c44c14b05a1d63812458ce211e8d1c9e5ea8f468aff3d3485d9032851f4c34159422d851e3ff2114c25f1fc50196116806505a222c4114806505a23ef40328635115617ec5e580d7285508a603282d1045114367c883ef1f2d0bf63b1915284534cdc6a241aba27e1262032c065045206ac15690f51bfd0b461308898845306ac1568d32835706ac86482fc835701941688b7904c222ac14086f10c6a06ac2bf8e2f0d761b441ac89d1283a26aca808dff0cae04f40f59363058e494c7fa930904de40242608d8b22521974114943f160a41a217ec06505a238ba0d5c26100ca263431a86f105a222ac140834324a60bf435d86d10d9617ec25d89d1283a37fc7cc86571fea43d49c19141287a29b428682af0356362c3d5822920d10bf6929898d0c6a188c2fe93370bd60b241e29547055e10645cd8b9d17321d7c39b92b512e10b46168889929224442168c4a30e4e0bf41685009883a4e0c53684c10e9a197458f42d18e4e0b42802c4f91f8613326fad00520120fbc6fa47278e4e128a7fad3a101be) (q (ReplayFast.packedGroup 6 0x275c59a8fe7153e3f140a384e309ba4262111c0f7164a1a4c07b847b1fc60144033826504c603cc03e93f5040e232c47a82231fce3f1458f84e309ba3592111cb5d0ebe232c1fb9523062501f67f1826504c603dc028869327ea03cc03e85fb04464fb464486a925924cc2111ce0724a20a84267824b1c6e41a44588f47061e11c203ec5fb1156118403e93ec81e722ac7f1826301ee01443e082230d8e1b3407c80f30d2617ec03980750afe218c174868b21ae446430d868907021c7c29c9251280a49b21c0c2b506d50ba63a380f31fc601cc03a869908ca19941b9802505d20e048f38e1f24a216349f7926c85d30ba41d3457f81e63f8c028826304461a3471542238f821a4c9fa8fe300a203dc131826504460dcc7f18075167e032a111c373115603e40798fe30d7601d41258ffb03f614649a89251050204d441282228a331ab428c4223803e3eec2bf82231e7e196c1898f368aff3eec82683130afd088e2ef82230f6a21cc34292e70cb23e8a3e0cfe304c603cc8b1905e8d273f8c131925284eb0adc7548275074901467f1826301ee3bec41a92e912720f5407b8fe304c6099412588cd0bfa4cdc31b85e30bd617b4ab7925100a20f142b686372ade49447f1807300ea1c2c70f841901e603e485081fb026a1a4c27d926c80a30a047ad8fc51e423f4402887c0919b20d414092e91fc6098c13288cd11f64fd423848fb81b242f2466cfe304c6494c41a92e912723f8c13182651fc601cc47d82b701e603e446682b691f723ec646856c91f73f8c03980f301f223368508d0516bd20d64c68fe284ef20d483f40f7919a3f8c13b93a901ee098c7154277919a4ba47f1826504c617ec47d8993043a09dc30a913d20924b1a13bc765092e2f8c07b80fb1c5a3f8c1078277215e08747108d05026a07ec1928b9313e6266213bc21d0eca4b143fa857b04ed264e47d88cd1fc603dc13189930b9638aa4c9c21d0bf6099489e92c706d6117247dc8fb1fc52636131905e92ab40c48128427205d23e621c88f8919b3f8c13192d31a89224e3a08a28906b20d4a3f903c91233e0c8929066906b10ec21c8e78906717b461c47ab83f630ca3cac56f096646342d9874528f518ce087832f0809121e018822489031754821939a87c3224c664410787562d5a080c8911319035606494750945026604c8107020203521bbcc2f1e9e10ec72141018d961b4c1e683d900ca18ea06ac09901aa040c9f4804104c24c4409e874d260e0dda06ac099020e1b4c36585fb04c20f8406a88ab079a010407a80fd1e2602fc05a81c1034e348409a90031de613e41b5810087c3041c04c83e10902082c0e192c31e6112060838481074e0e8437290128903041c04c874d027a4c441f086d30d9609846a2874729ee120488f95290aea3b8a240c09907c20adc1378dc687c306fc789437b83864b0a1bbc0d71a8a23347154207840e2c92196c14703fe1d6c3ca4107820e0984846911f020f0cb404c8377013202fc020930704c21d3409e8281065a273c12591a506ba133c1a08c570e7e1d2c8a8810686ef4fa4688432d9156026402080f501fa3c4c043810d016a2d82116c481090e2b52083d2f31c2255bc92887268133098404c86cb0da6041c1ec863b15d60cb477d410784c2417c6f888ab01321b4c2fd859d06b21aec13082bd017e0ad48d28ca1045a3bec1bb8dff020e07ac140925304de39b492889730cae1eac72a8aec86ef254c9198b191c8a264c78b422d8132469405f86d30d960d6435d8df104c2083ca1792e10b6603d46a2826f1cda08b43a389550ce600549c1422d8502092c6a2826f12e62554919865d163234b4a0a8df50c664b9a04cc26120be08b404c810308d64b746f88c9105660cb4032861507964cdc31b85fd0bd617b41e284fd0a2e1ea4252825110662ca2128c251254a39da128cebf1cae065c80b422d813237c413080d5857a417a04cd1a504c2092c06a8099045a408c4e7825124a649449c1808f1bfe2b7a116c0d51d3902661309253234a4ea41ea809901aa0ddc6f880650496494488b87ab04590dde05b8df1115602f41ae900f00ca0ad413080f501fa377c6908b3706f60ddc392873f21a908b653494a1116103568d2826120be083c9d48df11156098403282b506ba033405b80bd201e50bc10780f501a902666f883d5106a18ec39591a504c2092c04c9023179e0f841c8923324a6494488b87ab094e08b204cc0fd01ea20d46f8826106ba28e49f680991a8a1d1c5e69468947303d451c48359be24694032872b017e365489885030f5220d458c8af720c936561308efb01fa03d46f891a500ca0ad405e80b7275222ac130942f06ba403c06acd21166e36541bb90a118ae107406a4b379f262cdc6a2501386d6064a6f8cdf10206098488f8efa9e571d445534e9d84c23bea6f8cdf104c2417a6f8c261167f0aac9f64b09884e409a57bcb0909062bda584cb3d091a2cfa576cf2b202a42b46f84ae180863a7256fca690e4d121e570848715bd2bae334806489032bac240848316112bae575848d15d9081e10389d49f970cac4bf432d841e01948d293f681330cb404c810c9083342c42042e985560ba2353c7470d4e46c27d8ce8b0931396e28181af2006396a6efc0b7017e0d7480785271a4136166c2802f1bbd3eae9e189729f2b) (ReplayFast.packedGroup 6 0x4ba4365859d0bf63404270809909751386a41863c833306647608e2703363bc222fc45f22d108d602585e704a608d20ccc4e10332065473e44e19cb2065c80e44d589b6138426a907499af1fbc66b84df20f528e629194c71471244e01489129aa7175481483d90e5130c627283cf001a003c61845a78382354c2d340cb8122071415580ca91f3021c93346b1843a4292217c42f11f1174e2e986b08d7b1d8c35e4b378e962cda67fc3591fc506160c28db892eb33fc4ba4e459bbe4752413c2b1104d15461ca855097e301047ec402180422fc2298c1e70a612f5e1058bd687870ab41e14079843a01e23f8c0070fe138b64558e6e8d63171c3584e21843a3a8a5efce61163511ce245847317bd387e86b95289c0f342458c4a818d2254a249dc20f0ade5462432c2bd1bbe0aca1e2d1af07891af637194ac878b02fc1cf82bd078a0aca207c8650d7902960528a25150224ea04bc415012e103a6f8c1ff0402248a6efd37900a20f1410782af27ed301604c835a878b01441e286150c760abc08143c58c2a0f1431b4b459a820f2c03243c5a862014410e8615168a0f1404c8c0504cd372636a805101310f1630a821d1b921d845e5913d045e17b41e286e317c64d244634dc99fc637241af90709b930d7c9bc82ad168a3fdc5414a85950a2a725a2c0511b92185410e92cf0e061c3c9bc822f22c2435c76d8d491689372630a8e8d0c6d371e06b8e2a88eb517c23a45f581ae39b21f3c5150a2617d41f34a03a6222472500d1a500c9249650089250926280a6e2cb8909262e2a6cbcb9b0eae2e7a4fec4cf1e4d132e98185230b9630f426593bd03f5194e32989fc96bb4c6c8618b5c9b2b44344874d6584963f8a6aec44d265d1e9630985232796531c00e83d30e2a4bea340d3370bfa1a0499a4055a94a4c2c0298055035d1ac635887a4851f4d241474d2da66e39242fe4cef83821caa462c649118932466ff893e930341dc4c090a898731b441ae4c33a35e33ba606cb2b073e28ba5facfa7068202f496e4bcf86b2490a337c17d0cde0df235bcff5251101c685d8db11e3a01c47944115822a1ada5e6c09906bd2d8611b907696bb00c4146931c8b3f087c04e859e967f31ac4d448d5a302235259bc73f065e1e2259ac4b30ade4b2a587d22106fd2bb699b923c95d71d846b54adf9802144256ac36b1ce52ace867831115661fe22f8c4e30be107e604780ef03f12a7e1f98f8e83f30fc487b40878e9a014c0058087036607e2542ca1f072a2a0a260d0e72546130253cc05b2a750e3e36d838f221528e680c801d07a527f6077898e90e3021402688712409264e58992831645231637091dc9123416c83c47c393e2372458f45458a2a22ac8fd85448f2f11ac928956512f90c067578f7b06023c7a216c39f0f8610b4a8288910f2e23141cf87c3085a1cac44881c1017e54148d787a90aaa29a458f48c5873e1f0c216872b112202fc8b3459d91561d842fd859c91230e7c3e182bc8ffb2314a11442d8f861ff41cf88ab085a28a434482b4885b0e7c2168891132510b63e1839f057a10b4448c5811b5d10b68d7897d094646942fe87c30ffa092c140842d04ca17b46ff8890885b1f0c8d7897d094646942fe85ed0bde17ac85f842d0bfa17bc06093371c5e39ca216cdff16be10b44fe47c38ffa22ac31a87c30e1e1c0c1798a298d1627424c9c0bf00a2422c9f347c38f86263602888ea8f871f0c032898d01820e7c3fe899321163cb44f2cd010bf9264e3848715045e1c5431a88ab015a17f24c6d1af073e25f425187c500ca3eec4c6839f0ffa17ec68088ab0c6a44f48d783c50a7a188c3278a79163a2c9c1da8b24931b26343fe85fd266e4ea42f5839f1cda0f14845498d855e26342fe93370bde0b224c6c7c500ca18d448dc8ab1e691ff648d87fd055e524444c82c88ffb0e7c3e1891b017e263445591af0c0a1a2c85288ab09461b1c368818f03221b942f785ed12fa01ec3fe8dff1b8a421c542401b8e7e006a4c6c91b073e1cac0e09505017e1f0c8d784a312fa29a4482491b8c0a22ac9b68635227a1f0c03287610daa1d8445588fb8e0608bc82445c19fe63f247f485c11d692336388870505a6246a3e1c3cb234a1f0a3cbc0c1079d13163cb84c491971b94a2448b59d9e3b6476684271d8d22c62ca8593181900661ae801906bd220e39186e10dbe274241ad4ed079109f63a588f704fa224a403c5610ab62bf212fcfe304be417a3e0d3e30d0b44ac7f1465ba1ea342a2e0c0370bba220a1abc71b06ad15fe87e92cb24d10dd639583752a5114e645a8c5688f7086c0c844718a4a355a232c3fd17710e061ac83138d5e48f20b5c14902d50ba67f18102854307047894223a35e201a010c011004204fa07bc4e925dd01467f180750f8a0142079cd5d17310146349805101ee126203ec5df0bc23f3a028c0511fc6099413180f3119623d434993f50bf603dc03e88ab0446170443182e9127e0a8423d831320950ba67f1824b05d22fd47918e4b1f92023c218943a85d351e45fa42a1927e365c1b586670ffa446470042239fc6099413180f700a21a4c079807d119623d49fa807504460ba49288287054248ac6cb42e9927e4944150c28724562792111c07d00a23f8c132826301e6232c47a869301ee092c033847b044624fc5878b311666)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27bc3ba897102f604e452181290a320a7c2be90931dfa406a2bed2671d7d14663ba897102f603cc3a58519046e48ec19d93fb0c9a09bc0a7803d167d146632789ef0272290c094877512e205ec033820513e62e445ac859701a20eac0a3879902e205cc5b693c3172d04e628c8775085a25c40bd89ef01e6174c01e8653053e15f41bf8a870226045c09c837d1eee24545b682df16b1194e079874b0e8e53445b6864d16b24974305464d846e48ec1388dca8ba714643ba897102f627bc4558ebf025e2e4c2e987410c9a193c3248bc11a323edc2b6831108c240522e9c77511560a7c2958b99294e15f42518fb68afb03cc2b6831313e514663ba842d1b2e03cc4558bdf173609bc8f9837d04f2534489f923b0cde431487e87450dae1d1c5c889f316b2030416486451abe08ac39d8b9487db08dc133417b813e03cc0bd94b107da027c0bd94b10a320e1c4f78a43025203cc1378b6d04ce08dc4f98b5924ba051c16f8d0701cd146604f80f30a3209bc80d8db70ada27cc3578d492479146607983eda27e48ec4f9849d1b0d05ee4f7809f148604a4079826701e608dc4f98eb4813f03cc475842d173e027c0bd823704762c6c4f983ed0afa2e4c33f85188afb27bc09783ed172514664558d991dde2a6c34d8eb90ca63ac4a0f886287db23ac2be84a30afa10b41f688eb163603cc0bd82370a320e643df897113e6027c1068b7f093a01b489f80e11b323e1c6428db08afb03cc0bd823711d614644b8839913e62c6c04f8d870556068c89f928f132914661f688eb01e605ec11b89f3047208ac04f842d115614ac28c857d17be09bc5cd89ef173a2d645cc913f1e7221822becde31f6e03bc4b8452b841a15f48bd920f21fe073a28cc9f316361d9c24f9403227e09bc5ef84051d550fb6079817b1636027c96283ed258a08ec11b88eb115626a447f84610f2e128c0f882bf2406068a1f6c8eb01e605ec11b8b1b013e0e643cb84a3034505ee13380f2813f03cc04f8266827315b428c409f81e623ac04f8139047608dc11c842d16363f342958399038606fc0da925d0e2e0b2c64c903704e601141f6856d12e21a6c0bd43ed81e608e4455849b13a22dfc2e98c4307da42aca8c84a287db4e0c24e83ec8e2f038470c8b7f093a1dea295c52b057e19bc15a8a9b195d14ae16591cd195e117434d417b975237b209cc2c10c9210b447586371f523dcc15a409f81e608dc11c88ab22b62a1c51a8139039a47cc58d87470c9e0b040bd809f1dfe15dc29b93bf25e2326465745198d363b0a28bc01d16f111de6cd8b1a87d70e9431b82bc8723124423b898686ff3ef473941a3850e4be429540f381e61aec302416b811e29ec82040f39e1e014406b816b173a22ac3ba93e714862e7c07980a1017a02dc1f5853d06fe44c4107942f0eca2dfc54689ef172207fc037851717fe2db48e7839113de07fc0d181a11cee05cc49d8b968a2f11ac3cf879b101620f48a48b950d5a400c6af8517094a142c73743eb973a1c5c1bfc05101ae1dd49f38a4313de07fc5cd80f3014205ac5cf8d9717320da41f58b6d29660dfa1f5c9ef239e193c9288901163503ce0b58b9f00a2035c3ba93e71486365c615911f08d603cc5cc8369173627bc1bf91cf04de1d2c3a082c71cfe3ea21bfc4ad10ae21fc88d88550fca406c5b686db02e21e741c790e925822ffc86d915715f64f343e492e686d31ce45cc416b973a3c3c0288775085a2a345cd8a4313de07fc8058b1b02520dfc80d8b6d02d614f41b48c2b223e4b742358b990ebe2354477854117262e54356927a86d305c406b8761115602840ce879b0fca0da4165864d0a310da61348ddf055623641b4416b9e1e1dd42168a43173a014458d837f16da05c480d89ef17362a34455816b24e2446c42b83eb168e17bc28c91b10936377c155872a8a331d1c3248e1f21ae0ac447b437f9156473c137839b0dca193432492bf06fe09e486b93e317ca02f41ad894e82d72c6c78789ef0eea10b45218b9b20362db40b892710f3e1e6c88d87930fca20f442b8e79172e522c252816b07d70144615911f08d646d45cc416b9e1e2a343ba842d148627bc80581ff01ae2e7445580bd016e398c89f82c707d614645ca816b16fd39e65cd85710aea2e645c9875f11a9398e52189ef163604a413482ab238e3afc5cb8575027927160378d98917704a42ae8395138a398c07688ba940b0fec48849d9831a04f44db8ba9296d26de0c68e77140a26dc4ec4e77825204ac59c4e6fa99a2e5a6e4c7610d221ab46e442e5801e0b944644c93889a324a730cddf23ed18e636686c70bf60f6486b86388a7707c4228853a9cb31c6c6ee8e57a34618440c78ffe885f10bc82c842120d539568f787ae9c9313747774d7b87de5032615c05102050a66222829896bb531c22785710931111e2238b5c97cb035c13782c7214608dc05e8fe327c5269613782cb058e08e43a3889d1af60e0a42fc26f10bd11e623c89a5185511e623f847917c9389e1cd8f78961f2e4c5db862917650df6137837d03e22c3a1c8c7410e9639fc1c849838472260a1c8c973070e0e446f8c26f056936e6368933693d727ac16091e69a0337c4a5c89b28caf0e244b545e78cae1f1a0ccc199144913863b086cb0b3a17ec68085e700ca138231ec06509764ba404c45e78ec2) (ReplayFast.packedGroup 6 0x3b141fe8a47298a2eba23cc62528e111de0f685d5214a1882207c26704a9101e1b582ca82ef08ec0bb43eb851a21da1d5cd1b07561d2477743ab86063a6a1c8c47913210e1656889c7159e0d3c55d429f89aa136c77784d31dc901de14f807682bb05740af877686e700f486c4369a4f612cca77436786c2087434d86890d9a27446a482d286cb0a8c2c390172076384c82783ef12a50d8e160849a86c32eec30042a3854631242b18c470aba311219cc4df1c910aa600e92290d2e0aa420b431d861e3bba114cad915b64e8c56e4177aa7a38aa09cc2631bfd03ce85291b08187030c7f140df97a61c1c7aa409f811e2b1406f80f30272027c48b80df085a2e7c5ce817716b218dc18e417781be10b458d8d9b13de2e7c5ce8755068608a40fa809f24a62e442cb8917131a25c447888ed173618dc5e0864502ee2db41d486db00d2103c5ca869d20422f6a114c09f24a62e4406f898d12e210b45cf88f111da47cc5b683a9059a2f0409c8641068603cc5ce822916b227bc58d847700d21ff45ca8b9917b608349d48f9284532e741148b9e81e7037c09c8343013e494c4c68971085a2e7c19c8b5913de2dfc24e81471d4e469c5cc409f81be03cc1308263013d0c760bb8b6d04530d2458d419fa20a12620cec39f2a090606006851682ef0e646f8410187320df206fc101063a04045ac80df045205dc0c08d9701e6154c11b8d450c8206743f3819f17390c9e85b81a2833f0ea45cf8b91172a1b6c2cb86a310d1067606f80f3046e4fb413481810452290c8f6819c8303037c0798181046e4fb41378b6c830304045ac417793de040411480df01e605dc0c08b6d04de4fb411b8a3d16ce2c444ec86bf033e2d9459a8b628303060452142e784d20d920cec361168106064f7810116b2067458d410193de290c0ff8229028e0c7c17380df01e627cc58d812902024bf40c0410196362e7c5218b6d074a0c9c41d8363020224ec1b44363936e233a191c0511a910606455826f239e4fb43a3822b04720c8c16e8385101a060485093e285cf037c07983870586406a0bbc177148508a61148a4281bf290c06f82298de205de1148b1a81bf037c0798261122e0d8c58d817707d60e9486e837305d6474461c865c82ef290c13782c90e8e05dc17343639486037c0798359046e245c4f78b1b212604a41b1826f1f360b9a1b1c3eb074a43748798ebe86c308a4532417784520e5437880df13de0d84094836302ee0e9475f94b1057905de37880df06c20ce4137913f056e4c24a588eef0cfe2e4c5bf849d21ea52940bb90fd234a13fa1b1c6d101bd0b9e11486f106c6037c079836706ba09bc11b82e70d290d9e11486f104de037c1b08391058e036c1b391d1056d0e46079940101bd0d9e1b38eef025227ba1b3c6f11b350d8e06f836104de03cc8e682c903e2036c11b838521fa0adc8e890dd018a1e249ae944300860d741a187650dfe007c2d243619f7e12ec8d18cb884532e7c1b08229073609e444e80c501be010c03294ce845308a45b64361973e08a40798b6d06770e6c161431b8d1617d2114cb9f04520c6c18ec33916b10c6e4f78b59033b03cc11b812903fe15b412588ab011e2e741b0897105b24fb46a287cf04d209c43a587b106760e240b883630fd21fac3ec87a3063a0c6c0ce867b090d0d8607985531722165c11b812907120d84073814502922e5435c88bc86770b745fa80751f4d08a611489ef064f0b7c1c4817101e6092c0ff8129028e225419387dd06761f9c073873506cd0c9e9e28b9c84530b7c1c4817101e6092c11480df01c627bc0ff8129028e0d1c19d83270e660d9c8e587e886770b7c1c481710fc21f743d187d70fce0674836831b29ba0d8a114c9ef05be0c7c1c48361115604a40a3833b072208a4383868b165d08a60ff834302e20eac60280670452058c9f6878f04d248c21d5c36116fe25c403680e718c6327c71782ea872303cc09e925d0d2218f4079813d0d224c443b088ab1df2310c46285fb13a21b2c69d90290d650cee0798ebf027a1a44270433981e60d6411b90b70346037a161c0d7115626920d1c0d7115648ec11b8d0504e235147fd8d488273023c09c8ac482f701448984139931a037e06f8b1a81db529415940df93de1dd409c83390e8e193c16189f301be09bc1cc8d01148604a45cd897116b22e440bd83ab028e165c068806702c61e643c7816f02e6206c1c28b97177243f450240df81e603b413180de81db15f43ba40df81da0ce4161864f0e821d2c09c8775058e037c0f5849d294a499c15b81a31cfe518c4ca40ed86722c1432781390eea03cc15682ab04ce4fd416189f30672193c09c8b7f1c5e127417580ed06033e4451940ed83463304180839117fa263c0768e4685870ce43a0874b0eea03cc11b923b216e0cec9fd826f0586053c7c98c6b0daa4ea219cc77501e6101c11b923b248e0b3413781f504ce0ce47178320880f25c43ba85d3085a2e7c04f851913e604e41c389ef011e2e6c5ac8b6d05be0d245ce864d04560c8c3f087dd10421f9c1b2925f04d2101c89f8bb91721193614f80f324a60b245e085fb08ba127493382868ba714644f98139070e27bc52183a512e204a45ac8b6d028e0b7c4e580e7173a328c68387611d5914663ba826f059214642bec17b12e1146613180f28273)) (q (ReplayFast.packedGroup 6 0x46a465b41e38426078c94b873f0f29078e01f86bd054e12fc0508d7f0b2e16540f190af17ee30d431782b715e5078e2ca849703c618344c489a70c52268a306c5950c5a30546018c110dea15bc16b8d6d19ba183499e462d814e29dc3148a7483c715cc1068ebb277500c62cb85930b2a164401888b1189630b424b8c4d133e18b431480a71602313c2168a708063084c2cb859303c600c450785930426078c35a80a1092e1ce48d4851303de284c50389291c76029c4dd47398b2635b466e955d143624a441882d72ad11ad621f8a06806335a432c955d10621ee4289851103d21cfc35a85b323521c5c64b8ca9006220b499e85171946092c9728c9a8e2f557441887b901a633620b6c809100a1ee43b8884d2aba121c0b68d6d01a646a465941e3a546164c2c88bef16d2198c62e8a1903c6352c38b8809100a1ee43b8933d2aba335238bc7310a2e229a37bcc530c523142308cc0b096630521d8c3b1180d178e2cb8591177e12cc614451d897e10ac04f43b18b2616542c88c0f0966305a153cd7f099e0ec4153955f2af638646a142a7897e35fc28e82a70b77165c69f91a91862336465b8d551caa034a153c4cf09c632dc08c82a7087a00cc1de85d70b2e16ec2d585e3102a355429194c707a5178e26785970de21bdc33f8d310386162c66c957921ca39546aa45bb899e175c2cb85930b22305cabc8d5526be205c3c1881525fe1bc499542a7854e336228ec51d1a7e00cc6b4843d2aad147626783ca8a2f165c2ca9456876335fc26e84cf261e386469f4085810a165c2c9842910920ec225fc03f1af1121e21f955882db333c66e8c3119a9012e67b808b1a6d00fe01f8d3f02da012c6478425013d012e0258d548763164c2c884292aa100fe6bf816d007e012c1d881270b2a520c97484870c7618fc1ea861103261d8490f851d198a0c444ee44878632121c0478852890f1ed443983cb099e18ec31f86f10f5a1a0a1d8c3b1079a31ca1d8c5970b260f346568c970c763b2404285df26f2181c1258c9d07620a345ea88168097184c31d803f9afe05b425f8d63007e184c10987c5001a4dcc2278a7300220f2c02592e907be1c5c24392fb1b3e2542243c5950b2226840748c6c87bf377c8d8404b9ac60a0445592e918c2084c640804b0c26165c2ca87c5079a00346398c7726e6214c22787af0ffe0f7c2f18be70c6d00fe0b68c8f1aaa12fc6bf83cb0f8a027c9748429090e00fc63484e518e1121e04f8429079a0f2c26784871ad213946ba4487810a0a042cb85932aba20c4415878d0f72204404583b10b76145c64b8259090d145e140937f10a6331c1568cbe897f12fc39c809f0d02145c69f47398e72019448d86368e730a0430986150e7234dc67b808b102e1f3443b4739813e184c25f8735884a355238bcc01252d145e21d8d74897f05b464742b18f7221420b6c51705620a0438b816d097e46940328d3319f6334c69c8fbb1ba21ebc435808b0e72353a399c5fd0acf1d9490f44bf8e2e165c2c9913f17461c5c28b913f056212fc4a886251e95145e28b932f0e2e44fa28bc7350c7e469428b808f0e66159c9a9872f1949159e72f85930b2a1644581890b160d145e39a856701fa35fc38b863f0a2e228c0d5451781ea03f42cb873b0a2e125c0478af08a2f164428b473b8676138c65b4567a34a353c69c8d7f0ace137426b84e31ace3584a718cb08acf1c5c67d808b102621343b888170f7235fc31f86f12aba35842b38d67104e538c45c8cb1006e211466945678b26164421085668e6b1c5c31f87350e7344fc9974735811e0324399c5930b2230ca38bc08f055e164456682af28ea398236bcddf055e035235fc5970b2a012c1f783ae8803108c20046b3811e096411245b18b2e165412685b08d3b1d0c584903c8d0b224481d467b94720c9232bc345122a0d4a329d13f04e6304c92940df9eaa1c4c06f41f9809607e2326cde5287636c20cfc575033d190602893f68c7b505c79e462580a2469403282671bbe17bc2fe88ab2362183e6a0860f21ae468a22bc34d1b86115c24e45f3a63e0ada2e9c9350cae255a2d2c0731209163e03282bc8b0f001c9c1457d82a242822b1c53d05f9116e50a845b14d515765eb93d48a33097c04c4517811e2bf2270c05127d1135644f809e89a710f404f43dda1423fec88f43c58eae4aba19dd037007a010407f432d80a22f32039c8ab00e60f14523813d274a36bc1ee89f103fe023c5648bb3176a1d6c3e18b831c9a0cb45d68b5b17b60cec548835f1fc6271219dc0d70676154c74984c10b1e02621eecbb5163e1a6c5db86791ddd0f16047898d159101ce0398327811e2b22039c0d717662c7c4f884d317621d7c26a846b1706508442b887f064e291c05f93e7041647cc0338fe300e601d43428b6f078a40dc90b810d176e23f429e81450db647a48ab831107b90c9e4f88bb30ebe508442c879315822d6c1a88a91046e0d64193435180de0d4480044db871237ca26acbb301ae458c09e93a517622e0c2468edc89a7134c970401581ae17e487a8d4526c609bc00a943c89a71d9410785b3092e083c06b853d09aa134c54d8b451bbe0b2a26acba1172646bc2f9813d274a2ebc77f83fd1dad134e5c1876517662edc587875709a643d402883cb1b55134e5d08b9304d209bc8578b6f20ba) (ReplayFast.packedGroup 6 0x6e40d681fb23f6403c2a540018062358c0008d3f0bb205b42678003000a00b401a83b1078e1fcc3ff86bf18d2139c6384035805a13d42778d6c800300d463680030002176435f87ff0fe6221421c80051ad200e60038d750996355201ac0311a7d000e0188d3f07de31b2000c5970b2a17642118401000621ac1d787f3000100c60168005000e420c2758d68800b001c8d28d3f000e00b400284d909a2358c65b85a71ae9001600287f30ffe00c2002c5930b2a00d4aa78039095612a400285bd078e0fbc0038d63196e31b468b804121a2021c48e403590521db4018c6bf0a2e001c636805719e1001e0168c8f006a02bc0a180071a9600c465b84d92a9e20a43b8876d0ff2145c44b8cf1022235e2018c02d1ac6050c0ca80310b5a065c6b440079ac600c40a1844d000e06520cbc523187a1eaa0cac0af196e323c01a84d31af235d4018802d0286184c0ec914b032a00d464785930b2a10ec0cb8a5914ba020452d4195806a065426f8d74832b02bc65b4031806a164c2c8819517de0d5c2c98591032a31142c98591032a00d46478c17087600c40e8819a8063358c2c985910b2e065461b844d0b2a312c0168d7509ce198c018842883a306540e8802d0b26164460b8dad0515066e2148195813e358c24c8c8f006a10f40ca802d0576323c39a8034832b07440168591032a297c460828b06d20a9a0cac19b032a027c01a8c8f005a10ec14582a71a6a102c0ef419b83a202bc01a8c8f0b2e16445338bfb142210fc21d812b197506560578c8f032a066c65d443f815e00d41de85970b22178c27d8c2883a310fc0e88d63015e10fc01681cf0e3a173c25187c11a4d10fe016843f0e3600d464785930b22121c60b842525f63552243c02d087e15dc759443f815e16442148577087e301c5048cb7025e2cf221fc035087e323a214c035191e164c2c8843f182d0d5e1df8c16851700d4647842508763562057c0af028700d46478735013d02be057814303a30a9c04f40818f2a1cfc0404143828600b430981d90c6e401c38182f2828700b46b1861303b202bc0e88665099245dc296852f1156210c22791952906468c006842d02850746016861303a20766387863683a300d46b1802d015e076422781d10516184c97d87031156210a145c5950b2212c45f541d98c2618c431b41d18c2600b431b88ab0ec61c0c0e8810e815f358c01684f50516113c0ec802d1ac616ac16980ae83b30a2c0168035191e164c2ca859103b2303c625843d0577102c6ee8d7883b3358c145844d089e10a40168bed09ea049c01a8c8f0cea076439885911dce198c39f83571af210f45048b6514463082145c127005a13d45f684bf090e42bc21486750b2e07643988ee70cc619849968cab05160aec55e8af91446273225fc4bf005a00d464785970b222fec21e8e3d1af112fe6b18007813622cc2d685ab000e3342214c02d17da13d421490c7090f00d42cb8595184e2fdc1df8bd8885300b45f684f51ac600d42c98595089a4a8c21484b1090e22c41df8c3e896316542c88c0f077e3102243c529089e13d42d58571054a146a214c02d1ac613d4214443f887a35e2214c02d17da165c2ca8429218e2f62214c02d17da164c2ca8591089a4a8c5f48c3b17d50a9e01a8c8f087a10ec6c140af8d321a5c5ae8f3a806b00b469f8035010a0f2c3e292e9002202bc36886cd0d8e1a3430d85d513a217bc12a9073056d02be69f87c5001a00d42fe85ef23ad021630983cb25f6401c8974035805a34fc6478035010a02bc6ad871d1cae18da057c02d09ee32b40308d59032e023c21f92e918ce03a405787810f6e53f46674085805a13dc0428061054e32ea042c02d0b2e01841e584cf09d602146b6954f105620449af808b1b06374c6814035805a34fc27b8c8f00c20f2c33584cf08520a9c2c98cad1a52333c01a8d508853164c66e8cbb1a6a00d46b643698c2600c497d86cd11f50a9e214809e822317bc10d86010bfa184c514863681031cf41b4403f95be198c9a340398cbe044425840318c2644bc31b402d8062323c8d28d3f005a35fcaaf8039005a35d201cccd9007e35fc01c8d790bba0202109cd7502db10e404f4081887220d4aac402d805a34fa025c0930122012a016c16d1ac635fc1098c6d005a020465b82a7090e449c2f88d690fe6148c3ff91210d7e11346a5448787de0ac46a5408198da00b401f8d791ac635fc24383ef1a9617b4a718d6909ae078c6aa8c25089a03f404044879afe449ca718d68876300b401b8c628103026c04042b1889a20cc04d84990b5a001a109c16d0426358a153c03f1afe35e465b8d55006e138c0f1421381f601520f1c401101e51520b6cc8f0063358c25f84d30061034e2c9899b15d100c60188d3f054e12fc6bf85bb22ea034c64b8cbb0dea121c428884d109e1ee4437888117a222a43c58ebf193a180c64f40d39afe12fc153851d1a7e00c42dd917502da35d415384bf007e35fc2ca85910dea10fc2438851109a1ee443780d3115232fc9a486110d7a0ec20b6cccf1ab232b424382b101a500c669f851d054e12fc6bf80311aa25574418882b0f72212c2438d59235232b40698cce806334fc28e82a7097e35fc2ca8591042605b401883cb03c61444607843f1aea16542c885750ded14466b485130a221c5c0f787450a6e))) (q (q (ReplayFast.packedGroup 6 0x199c2404001800205720cbc001256d039e00080e6832b00043d3411f8002219a088c7130e0e043a044c079023e1a44216808f27f200644b48aa7022202248d789750cea2b344a38acf138e124c47392a115762b2c863877d046e315c8d9917702460b246e78282823f022403c8195023e1c4c52b411f885a065403c9229023e04440e78283080e4e6c93f9280832b0444044842d00f222ac3b0868b1196065437081772051065603c8089031d050e13b809e823f047c03c86d11b5d047e03c808900324c8c455926704ce17bc43185fc8223022403c87050e22160406ac18f14ad031e914910e812b2474464407980f20226216836a80f310b403c80950112044491e823722fe23cc1ce8cb480f310b400c91af018e0e7403c952f132a023c4a48385123d01e6063839d085a025408888ab0ec2101409b870b196a1ab40278f092a860e7465a8095003246bc03c82cb03e207ac08f80d50391047e8d78019094606fc1e6811e826f1d8444140c7885a0254395956113ca02560d580c7215610b404a8089003246bc4ca8fbb154d031e2bc8f49227e3bfa04ac019235e031ca018ce5037a1c3438c839f0af246bc24c913f24a64414745850f0129031e1ce839f249e00648d781c3073e02248048aa6811300648d78137032a0e7c1ce81cb249e022438c870d132a2a9c1b586331b5102260ca839f032e031c0a18137011204420e5c197032a0e7c0638143026e04440d58089a73202240f59401059902260e49401011106ae00c9166832f06541ce839f02860444a008aae818f04dc00c8195073e0e740e28197011a06ac87380c7053e2a8a063c0c70a0106ae0cb8195073e04dc00c91af011e2a9c070847d1da9065e0ca839f0286407c0884195826e10b44a5414da3fa0d7206ac0d512fa36a45534143822222ac21685fb0d960d2a09bc14d026e0e7c04382bc826f05340438111003246bc09b8f890286098404f82c924a6127c6464143829a04dc8d4872a826f053408881c3273209840a180451c3204dc7394143822209840a681c327320e740438143059105360a6842d26f2101a0a6c8ab029a456c70c414d829a038484d414da35e00644be84a303ea0194490811f03861c2438a8aa71d3e06dc08b8b36823f106404f4095873a025415f919116aa1c8a088c42d1e860066270811101ea02d407d80bf041605340ca8691023e069c09a88ab18de2fc402d8019081d047e0a681950d1e1a440cb811f09c2044407a80b50176082c9008f9303560d741af81cb021a41540bc88ab241a31bc11e8fa6839705340ca869103560d7408880b50176066a0d5c4e1022205340ca8691017e03ec12a80fb2a2106560cb811f09c2044407a80b501761cac82a819501f630140cdc8ab201d06560888197023e1cac1ce9399017e066c2e581948337044427080fb017e095408880b5032e02ec27080f50416021c0a680fb157e469472d419789c246bc6ef81aa829b044405f8b4f029906569cd91b0829b05342708111016a02ec07a811f0e56415405f820b067622ac807867718463caa0a6c8ab023e082c33b84e1022203d405a80bb01f602fc0a6900f021a41540bc914704fa48346358fa711923d04123847b0031053608880bb017e047c105867709c203d405a814d0ec21a2c0ca81ad228e48346a9872913d609120cac68b09c2044407a820b023e0cec8d781cb0e0e126441c818e829b02ec1e792290a860d745af809f1b4e443c88b908f121a243a08fc4e1022203d405a80bb01f602fc10591af031a07140e085790b0206bc4559003201e0d348d2811f032a40ac9408d73029906563788c0500362dec5af8e0b0b81047e6ef87090e360f5c142811f0cba05320b6c325013d050e8b484d48223082c8d780511e61034e16790031d1502be71b809e8117174404f4087837e33ba01cc7ef19ae0ce4775402d811e251c01c8aa7006e07fc047804b0aae168c01688590f260d44561404b811e2b3201cc037011e0d0c566808f1d2e051c55d4037811e271a016c36b011e238453f400787ce0f92001c69d0d09000600180871af2012c6ba8d63000200b45e38007099e13d42738cb7011600dc22681e31aa9001e0008bc70072001c045c0010bda1fdc20e40078072012c6ba802d0d9a022c0c787050d8e021c6bc8d63000e00042f68593089a355445584230dce22c460e858b01a607040e285448073012c6ba802d0d9a022c0c78705010e35e46b180010b2e164c2c180390a4a16b42118d5708aa2fe2045cd63009635d4000802d29ee114c02e8499083a50f42d6866509ce142ca024087809635d472c802c809700046b1809f000e108421c8d551aba35e2000c0011a95000e00391a51a7d000601680030cca000401ac8ab223200c42e285eb266a07646414031a23217f460f85d4800300046bc4005855e4de2001c001000a35bc00280311a7a000c63486bf1006204440487791ac2001c01686d719fa08d40458ced02223542001c0051ee233542d88cec800300146b48d630002014400380032616014401680351c5e4cea01ac05121a622ac003803b005a0f449ef92ab0c1210b4356934680070004003805700a200b42738213005a139c26788ab000e00ec01885930b22339c6a18517100a200c4268811009653049ef818d093a15a42b584270df634dc692845120aa) (ReplayFast.packedGroup 6 0x126406c93e707961f14008800b09ca21e401183e9118e45e430f86a90ce62f2c06e4199853a128c2fd849901b205dc1a882850f8a004400583cb25d20f348d2846b077a44fc9fb92dd27c64f5422e81fd033214f4272887907d23a2c463819f08160fec1d387f5011e26a43a98ab7155a110455a41998f8a004400683cb079a36541ba8009074e119c55b8198853b0a741a8c2e10bfa17a4a9b911085c30b840c9815505a249e2170c74705a2444214ed2e92a350a163e28011050a446417092cf05390b863e28011050a446417091610bde4442170c7c500220a1488c800b220e24dc9bc95610ec206440e780f3210a1272142c3cb05c21f1400885c70b964ea4354828526621b7c5e5815509464b1c7978e6a869b0d8c87a400788aa001a1a5c48308da2e9a19dcaef021d065659c8b4316a2257c5a58b171692276c450820502ea0ea40a48195108d0ce600c813c866b053c417432f811e1cba191c04f04cd073602081b3039a40da18ec9e10c52278a17fc37904fd0b8601a868f26610b3e21b809e851b107c22340eb8106178414680ea830306048eb42c1814e027a154cfe304aa3d0c168905e84f709ec1d042a79c2a3d1a151c413013d0936363861b14c507960f28d91049a364a0e5d1a51c0104c60e5813113690a7e646809e850711d484a41e3aa062d7a098c12b0262275a0e5c12b025e28c20bbc5e902ee17f20c3c2c1056d05de02881770bd2350404c860082ef00540bb8647093105de02887470e82072c99b89ad002a17a423090d70baa199406b818502ee0a2c9b44185827a082c19d41778bd201443a3874103964cdc4d68db902aa00540bb80f5030a4f9c1b541858bd201443a3874103964cdc4d685d50cca00540aa8db902ee4f6429990d708c20d9c1518185229e29f20c2d33700a21d1c3a081cb135a17a486b801502aa36e40bb93d9074e189411441778baa199433390d708c21d043a393e325ba349c29b82ff02ee0d941d383a5030a45541e181e282ab00540289337292205546dc89ad0932191c14f415580a2524499b87410e960aa200ac051041e0a0c1b5820f092e1d0415780bf02aa00542d9415586d60abc05b80bd01ea061c107874b00a205546a089390c0a4ea4955826704720aec09a82a682ab0dac15780f5017e061c107805101320cb42e481f302aa0aec09a90f28577083c15d80730522332215dc4cf19d2007a157c20f0c810aa604c86d4830f17a43a3874100a236e40e59337157e351c24b820f0e8216cc6dc874703960dac32080f5030e02f400b83231305061e6dc80510e8e1d040e58abf266e17a432080bf0e960a9c007801d1e1607ec0c3831b0b150a9e85093f682ab548c96e81550af90a0e99b949105061b4404c429f8bd21d0499b87f507950a2e2278498850754640308d4084fb13e4170900484ef129c04f42539f4e0d6a0e7c7450d5a375a029c05308d103761d28e01074d026e6498833089a002c00b81550932026c2d680dc8333023c15e81cf0331000e887800284a300640644247a15e0ad44bb42458182011a11ed34909a908d6186831c845f10bc4aa42298006027a0afc15f00da3f246bd8fd2843f37fc39341e584b2094c74040f9870e077c07c943f05ae174a0efcdf11e8507661378aa681f32a0c50f8389151101d633380750dca08d203ac667048a077c0ec81e702ba01d41178383056a079203ac21f03b2083c0ae80191fc601d407c9307011e2194512822d1dd1087e333823d0452091c10f8f6b1e1908be333821f0da22f4c34b822f06ba07248608619021d091e33382458ec208f67c28dc6846b4d846e3422983b2079c0f48d2103be057400c808f07060ae45128def03ca1c4412841e586d618ca0efc667043e377c07941d98cce371c06b8fca83a31d8ca5d41c9865e0cd4133415d8e0e1c74389871f0a922a040f282a5042607441448019027a454c07186f102ba0724512872f1dd63a3c7768e991c465204403920a83930574383871d0a921c4c0f282a504260ada0aec6670e0e1c74389871f0a922a040f282a503a2454c10f883921060dac1cd90e726f607245f1815c83a31524389870703ca0a940ef871d03b2074410f86670a921c4c38381e5054a20e438f8a8103921352109c6670d6107962a480190e3e1c1c38e8a810cce1c4c84893e125f20bbc87e857f10f20e6c1b6800f002e375c1e7821303a238bc0f28a250e5e289c114421385122894397822900a2289a0ffc18b05e1078e9e884d483931c7c389866705e24dec0e441d98cce076417681e302220cd43898707043e347c00c89170741078e333821f214907660c581d883bf0e6c1b541d98cce0bbc1b681d90cce399a0ecc39b066a0dac08841d1803207441cd80c883a3199c00c949a839708bc30041c9803a1dcc15441ab95962b34568894724362b3a0bbc45307c50576928926c811322ac8524019803210b40448f4280f302247f1842d04aa022403c870f085a0d6c1af895b0c750226044817702ba06aa044c17700f2022438e871b085a00640fa8921050505de03c80890e361c748458177035710b4203417780f2022438e871b039e1c0c38781770cce42441d68c8882ef022430a80790e061c3c21688ab250209fc0bb810f22123f320bbc6150e9619840bb8c8882bb01e4044870f085a22ac62d86152502)) (q (ReplayFast.packedGroup 6 0x17c7b2808300ce36f40478f23005217b42f78f6104d63d7202fc0672a3601f46ef8067016217ec02f90f8816301f410e860f0c2a08745e592ce80fb392c7f8807d1fe246147e48f230bb6023c725806704b203a4484816b0de635ec7eb805f1fc23f4c57a8832813717b47e48e4b04b6109404d8fd680fb01841678fe080bf37ac03e8fe107e2017a03ec0611bd63f241f7805fa9fe3f4a009c05f00fa004c00b953b049617bc6ea821b0bfa0d8c1a68a211b7e0a0431c828880bf017c03e80172a7617bc007821b0bfa0f3c36686c70d1a0d8c275846103fa0f6430d90a503e2188409286ed25f101f600787c51e46005c6ea953b0496004c04780b11d6a042403e80ef063204cc6df812302423f82091c15f1bd504862f7804f1f4201cc39984a281df3f3c7f3862b21763f5487a954d1fba10942118e4f0dae3fe2058c013002e54ec1258dd5001e1f140478eb5016203bc6d88de500fa075431587b309061f4424282da81df0fcc7e44071811e11ac944807108e603bc3264071811e01c46f28f1b1f8201f40fc411d811e37f2058c08f1b7d004e08e805f0162004c2678eb521063fb409181210756051408680e11632267424e8e50828b25142678eb503764ef409888ad137e12447284013828a17bc00b811d0162133ca9d8dd51d6a003c02f83cf1fda048c09083ab02a207ac0098e6d15fe2d4c4a141518496043407082bf22822c6444682211fa9051608e80b1099e3ad4007950f0d520f3c7f6812307564b1c25185551ca1047626780171d6a0074007805f043604740a281510b96329c0bc870104fe22343974151899e003c1e7821b214a0474267805f133217bc10d85fd069a00c4366824d031e548c33684d4828b133c2f7821b0bfa0f3c1b18999056e1994018411d899e17bc007805f0436047485283cf0bfa0d344cc86cd031e548c3738dc2823b02c402f800f194e079c0bc90b88163005ca9d801d001e017c06b80b1023a07bc0a281af21da02c40a881ef8bde375402f821b27c6329c07983630bf9054602f80172a7602c408e80d7099e3ad40a281af02a21994736872e82a304744cc41459d6a051475b8c091f8d051606b81fb0cca082c7369350823b133c98c40b1823a0514058820b26a105166ea811d01ae133c75a93d5065d04764c684cf236d02c606b81fb234a2eaa02fd50f049e051458f814502a242cc03f8eb500be02c42b381ef02b2003c08e83cf1fd907be859815101620cdc96340b18162053e11b889881630544859807f1d6a093c0fa81e91baa02c47f6887b0aaa128c57240b18162017c6ea814502a242cc03f8eb5023a350484b93a5079609120a2c5ef00be051412480b1029e086c0f481f51ee23b841279242828b0514115824f03de08dc5948b0d0d4a0ca43ed88870d862c9a0f7c25502a202c403f805f216607d40f482371cda1aa437f81ee84ab02c40f48f7102a242cc0fa887b1cda1aa4963806112fa3f820f7c023096905462f7860102a202c42f785fd06ae00fa0a8c0b100be07bc0ab8151007e54ea0f7c05f03de54ec05881f51cda17bc12a868d0bf90956859805f03de056408e807f049e266458f41ef83de17bc10d814f04aa0aec859807f13320ccc11b85a486672d843a090b30bde086c6a342bb8cca4cec27384cd0baa185c3b5425584aa08dc366907684ab0cdc08785ef0436298c30e81f50595044e96386ad0d520aea058c24f154d01fe03f8373049e07d40f480b1008203fc92140b18226017c859807f0bde092419981f503d20dcc12a90970c921d0410d85ef049226043fa903680ff044c85981f50bde01fc7f985fd007e0d4203fc3cd011e098c125811300be086c03f8025008219d485985ef1bd63c8c7e4822101625494a96862a850b350416542219bd63c8c7e48b531fa6177c6bd407f8cea017c0fa81e900fe085485981f50bde0b2c6a085fc80ff0f34131824b049e42cc0fa81e901fe01fc72582211bca10942188de71bd202746994221a166093c1258263079a01fc0478fc9016342cc72585ef043610ec212843101620fbc7f08fef1fae026c7e940b1a166392c218843d084a10ec33a8fe11fe236fc7f78fd7099e1e94a96407f9c9601fc0478f231b16177c0588221031a1edc98987810ff6133c48983c91bc9093e12790b303d20ccc02f81f5104a2104175902b21ea0db47fb424f849e0a121abc1f5001e23fc1e7435186d6126c2034285a166549a127c24f2166044ca65424f83ea17bc10d85fd049e0dac0fe8862849f226401fc5ef0bfa017c0fa821b046e39b40fe8159069a1a2c332803e83fb0d8c34681a381120b2a0ccc1a9036a0432040c56f0101055645b81a280c30d4497481551132093c03041558332469415787c500220d4414e81990eca0f2c2fd87f50b96002c24e81550daa34cc0e791792109055624e87c500220d4414e81990eca0f2c2fd87f50b96055422e913e82ab1f1400881551f1501861a883cb053a06643b292c50f8a0044006949129fe3c1444c913d258e4b24030866b2a322f8c54281e703d207ac4988469068a105470d8fb88333128c24c80d903322cb20cfc7611df10666251849901b205dc14e8351050a0f2c3e2801100164ba48d285fb03324f9c96e93e3056e11740cf8d95026e4d2446e92f3139231f42ea419f89460adc43292e925ba) (q (ReplayFast.packedGroup 6 0x92c066808f008a01040bc82b7227e43d40d484a11e023db471c8dcd1ede17840748d7a8353040c0c2c17707bd05e6066816b007a099c091804125a2044e01e80cd04ce048c1d2803f819a00f408988eb007d044e0c28179002200340058a35019a0114020800f0356163c4f3806528220e640d481b509aa044c11b855304e6105c250926b219a0d04a1a829a835700f41f64185819a00f44754179819a00f44758011001a002c51a85a500320334022804121f225ec921867f02f2163c4f38065282213540899305007a011406f905282f30044006800b146a169400c897b248619fc87c80cd02f20d8401e80451faa18f40f98307208a504c6fa4179819a43d47fa826f2a0500fe01f816b86b605661a28004807f0044006800b146a0114020803f02b2070c03f811282b30064066804102b100fe00c80cd008200fc0accecb057900fe008800d001628d40228041038601fc26a91d700160104008800d146a01fc06682b7036a06a401f407f819a00f40228065055a05aca8d403f857e043413080cd001e002c0ac807f007e2d7c2b384a282d703fc0b591a30eca033402082b3007a099c2f780ff0022003c165878903e21ba41bd83a482d744fc0668041056603fc02284a123465044870809e81ff006407f813c824709cc87140ff807a099c2f780ff0bf9047624e829e81ff133c005803d0496033402286910ec2194c9c1921f093a3844038c93f00e20472066c03d008a004400582a906d6032c01b8aa7019a17ec4a4802d021203fc8148761032204c40c981cf068e2882066c2a9019a032c5538037007a048c11b877d04ce07ac06d8949005a228c0844123811e0aa40658969024600dc01e835d1a5604c207fc6af032101d613080990da217f41ae919900ea4af2066c33901962a8c07f8969154e0114020869b021218fc01b867d0552092c01680cc81ff04f400c80cb006e2a9c08480ff1291057e1a6856682b71d1468e8ead067905465918b2b299a28ba0a2c5fb10c504ce3688604824b3e248e741138836027a016c0ff0de20164016867901fe023c9fc80051f2e0cb4a228e16805b03fc378802d12d103fe092811301fe4b140998135811e2b3a099c09f11560dac3788629154618fc33f907d1776218a07fc6f1009604cc01680fe82671d64154836b011e50cc1c08aba8227023c5128113026622ec566413381fe0496378802c8227023c5128129072a1bc43b283a71d7e4c4409e8113128e454449d915328ce18fc1508411013e13cc2824113a6221d3437883a7011e2894071806d2482499c1608d8881b7044c06582a901b625a401b83590262051c0258343011e2b3c3af91eb1291044e06580ff811e251a06dcaa701b603fc08440db8d761bc43b380cb0686044c154836b06ba1df411b8bdb0d72036c164810f0c3a0bfa089c6bb0096023c33c8947041206aa07fc36b024a0b2492980cb26f2094424f836b0592027c839898a819b3d4c83e8e7b167640fa065c2a906d63514130802d00320aa41b58d4523620f7c065849b0b3a09ec60940cb85520dac47080ca805b00b4154836b11c20d741b582a911c200b4065c08f006e2344002402d806e0aa41b58d45047646c4455802d01964b140668051041e351411d82392362035c9fb821515c2117408940cd84be0332065c02d05520dac6a2823b236222ac02880cb019b338c04c40cb80a200b4154836b1a8a08e48d880d71156032c06693f7042a126c8d282910a0613fc6378f750a4e1fc446e40cb819603f40168051041607a4154813306d6351411d91b107be01841b5849b099e1aec04780ff009e4c14356934509a903fe46e8ac3000a414c8bc8297282a0d1c2f340cb80a2082c06581031a224fc2065c08f045900b606b8185005902ee09a82151ff603fa016cdbb00a201cc04f83bf028a023c471813305520dac6a282392362035c455802d04161574a1693d51fea231c84180bb2076167c065845e805b023c11680e3144a04ac016808f29323ad20a2c20f028a48bc84193f6828b0aa41b58d4504c20aa41b58d45047646c422e80730eca083c1b580d70ace33ac00f413386d60aa44708131811e2aea092c2610551048e3ad8ace82432d7c0024109811e2b4a077c6790d8103ae23591c9050501669d4869480a7016402940a9814e02a451240b1826227fa04dc72f135d02161aa80048107076c0ad939480fb338404f405f979a001201ac30b06123bba002c0051bd600d49748fc8806b00146f58f711eba3f8c1258f230f0e1ebc3dd8f5d000a37ac929826d27ea3f4a002c09f00ce01f4002951b1e463f247f886f31fc2108c7eb80351fa617b4aa682670c0100d6791807d1f9200147f886f31fc217840338dbd011e0fbc6bd80e300bd00160028029806a4ea43459330800b00a4002807d1f92020c1f790f51fa5020e7f9802900fa3f240478f2300ce36f40e987b70ff642ec2f884dd2a5a3ad4a718fee80fb4694014405f8052108c21c8fd71fde024c9ec8c2518aa3ad40c7859b1fe500a60478f231c96019c5a98dbd00be3d940148601157e01f47f080611f9217846bd943901363f4a03ec06700fa00a43008267157e017c7b28dbd1e46392c0758fc901063f4c22c85f905323f5a041c05f1eca3c8c72580eb1f9201f40338dbd16a607e414685df1fae02147f940299c96) (ReplayFast.packedGroup 6 0x14445580530c6a1d8c5f380ad1fb617ac340870b0b6616bc14781eb1a5a1272029c20b034e00a410c826500fe4ba40288637266a4bec1ea92c72602014c0f58469093a022a029d2c72602159c3b295192a0212740298469115638bc93383e10b1628ac29d420b834e086413191af130901fe03f81a700a246bc106863700aa54641ea407f80763914028807e834f0144112803b034e3914105807fa61201fc064420b8416098c0d380190c6e245c31f420b8432069e7b88051044a00ec105821f0ede4ba41158181034d08ae0288054844b027c105822b044908f615b8aa8845722ac7f18265045600a411e820b013e4ba42e8423d8c263cd497d422b8416027c974822b0d0235c2115c20b04550866974821900ca3b22115c09f044b4ba44cb421f80a225f210cc6051e0a18dc30080290ec21aac36a41c18d5219ca0dbc6450ebe498a0d9cc8d056d00c601882a2835f003c91541ab891625e20d3c22f013d06560ca848f092228720cac92d091a24aa0b5ce2f06010296052809e80ef351403b40fb858e39a416440eb98fe3ee2067c9f9149e04a459340cd875606ac18781ae8187080405380cc814b029400c80b5816a030c2af897a818716940618559152e029407592c5019d03ae962835281872a9405ac0a502d60aa2052c0a50aca287a052ca9d00f7030c54b8563143e158454889c3143e14f42a78a9500f61b8c455893d151601b4302819f0812086405a874b0d56363c74380a4819f0d7c00240c38ab6287a05ad4910e15024601f8a78810f44fc5d2405b9bc20d4a020c6d100b100860618021046e070402092c306b9010601081b3034e016c05a8087115601040488a35192a40da048c0b5010e02446324021804202d468a808681732dd4593402183824b0c043829d24a607040678065036616cc39e80b5037e01041238fb5038206cc2d9873f235e4b0c06780b9115601041ae80211f4e2fc46858769076e13e2067c041016a25dc0e080190c7e469411440b58186021c45581a7008202d469080fb0132403c61c40c3810e22ac0d38041032a030c6668d2081870d7c04381b3034e0704961849f032a22ac02080e119e9021e8ec81b31f2e030c04380bf019d021e7cb80c3010e476445580eb17e24a244ca40eb803202e40488d230911033e04780ea818706fc067835f06b61b4415480bf01862f3a0cac0b90551033e04388ab032a2fc406780b906d50656047801904c2092c04381bf038206dc36884cf032906de2678059032b0654276821e832b030c11240cf9156069c0d98bf12aa6161a061d0691e8e0c54808408783660104061822b008206cc04388ab05c61804365922b0bde094a061c1f5206d021e11586d11f9a22ac04380c30131021e02081bf2456476404380cf05f62d32067c04125de070470c8ed0810f06cc020903701c206fc1158041245606dc0208fcd03664bbc09f9123037e40dc067922b0382069c58585990976465c043819507963b42115c04125de010491591d9037e07041af822b00321a6c17d8b1f0aaa3e62115cfcd1156030c04c80190d35089677b8f472022383483290691f32418c01586f884430ad40df82b68437009411c8e72842b41141dc40318c2a00c2105c0510945002e005824081e722ac07941cf8e7a073a104c1f10a61067e348819e83fb00ac35941f982ba4dba00ec01d05c907ce26784c483df06342a841db89c62aca0eac42310e1073e3a38470835f0be41888e8283573bbc7d782f7075506a62ad809e82f3156478a416b9fc623aa096c74d001e280a090c2571b65047638e914482270e8c00c83a081db177c2ed906e819b18a41e2407f843203b2038c30d213900fe19882bf021900f60fa8d0e804f0b34198810c801f01c401380cd007a011402080650b1e279c01f903900fe494c00783590a92026408e400f80fe494c02080cd008a01c403289e7004e00f4008800f001a18140f986af1efe2fd408e407f8082033401f804500e2019481c89e7004e00447d48243046e09cc5e5835e80e301c403f80ff86a6001203fc071004e226447a81f50f9501c60d580268063187c0574027807a05ac013951106ba009e018802702d6033402280110da217ec3658065007e04f4038810b032101c609e8031019a0114020816b13ce163c03286cb0da200441d280dd18fa1bb44e8867309d212e411e4031804e1d940b5824b019a00f402280410022003c006800b04ce17bc01f83dd027a03fc26790390fea172c139803121ea34cc6ff8070804f009c03f816b019a0114020800d04c2019448b925309420a8a03fc16b007a30e404c4027824205ac01e82670496033404780450082009c91c826f0bf2227415b81a900fe12844ca84cf192251046fe4027807a05ac1338041004e11ac08189950aaa44fc1b18113195d009e00782eb02d600f401f824b019a023c0228041004e00340bc826905660adc89f90f5070e06a4250812d1b0e50940d780e91c7e397473282f507de383c5188b15166625048f241af9b1a37dc0e987af10020fac9b98e02825b1284311812d035e376c6c68de905ea1f544b089631266257462f88c2835f06bc72e8e65037717846bd41af835e177c2f08029206506be11281af0f5e4dcc40083eb204904b60968f1112da259c16f8958835f50e46bd842526e6411a0bcc03d02d6))))) (q (q (q (ReplayFast.packedGroup 6 0x4f41a180cb00c201441a987c3010e0cf400f801d21cd0136022804d01962d7c1a1815506a50136026870d008a032c0bb8d1319ca0d1435485f4809b1d840228343030a0192022c18500c200540288141008a006409e804d067e30145e686af0ec2017ca9486e30986027c9d28ef11d9a22d421e821e80bf193c672404d803201140c2801500a235ac3b0805e808b032c0c2819d01960614028804500ea017a022c07308d601140268a4116fe2dac5c583971a12156c08d404d813e0114039818500de0364026811f20f901be02886bb00bd01360228015254e0504039818508d60364092806f0b4604a442c8855101620f40268098824b0054953818508d627ec4fc89b313d2067c3af85bf071205c44fa88570dba446c290842b2725047e00a92a7030a11ac08f89fb13f226cc4f4819f0ebe16fc1c4817113ea215471a86dd2355047e00a92a7030a11ac2d188550fca01bc18b8129060a294451f9103033e292a037c46b002a4a9c2d18857223621643c9918702d20524037811f09b629445248dc9143d047e5bb8b711b922a2206cc5410ab6067c528409994a228fc0cf92831495013606c846b07f6108c1fa81772421011600a92a7099e01cc37880cb05020614030846b16322c6c4ea88db11ae28bc5898b270ab60ea43af85bf10b2215442e880b107a0114594819f1646264ca4586dd07fe054c04c868302da21f4321886d023e4acc02685e507e902660398b1b145e156c00a92a7164e16fc42a883d030a11ac37884cf1632275446d88d7008a2ca40cf899307f60184028812502ce02642118a8300de37ea0b6c6830cb2170a0b3c18520f9054e1e086272079011642c88890d82054c3f6401da762007402241538e6e1a7c35085d708f1046e3af811a8283005424c41259ff23f3c2118fdc80e701cc04f408782a60cd2039c073000901d61cd8c7880e706140398051179a067c00c80cb00ea0e6c0924075802a360459289f716e629345de81710a9e49c43cd87e5107a471c8ef8269010d01ce00c818500c2005409e8073197a2c9400a8019019606140288141179a1d846b5809900ea0aac0c040758032005403a8051028206145e687611ad6032c1cd8073027a3bbc52692a716e6207c3cd881b0f3e1e4c5e1865113ee3014030846b27da44fc1958ba502ce108c7444167889207840b34141827a3ad403ac07508b504660c2806102d9005600a82ae804b38846a24015804a005444c9110804b032c0288025008e0262012c1190c4a005402891a5157e03d41078141056a45ac2f780bd016e01541bf8239052200920a0c2ab2361046600a8d4481db1f0c00240a582320502022c8ab21422192015d02d005613dc1688e19099e13b402291a520d2418c32c80051ce2023c7a3830f0f8d011635d950e805740b412081f700560294832402b80564ba4133402ba2ea01141a18011008e4ba4121808f246a3d1c834906720c603b401581f71f32419437a87bd0fa64c1c877818d21624ebca1b8e7084874ba4023801129fe023c7a38f63209638340768049071909066b282a6845f003c48e4161927a337c545400182c2000210ecbb924c244ea0d5c1ab1ca507ee0d38004817729340948b24804b01cc10e8025017607ec00f422b82aa2d7a112d2531915087e6d28e24843309bc377420b963e3d9c5484191a4ee17bc7d4819083030aa493b86cb056e09c40c0809f04160184192420b85520adc93b86cb04e206044c5809e8303060470285ef032107e601090f283670c7404f41a7945e26cc1a38a3a82af114ca1e411d808e0472099c2f51d4904ae023800481bf17ec3668047043a1a243fa4075937a04ac0978a36808f1b44a9b92530da20f5402388ab0bfa17a48cc88cd0022037c0ab807501b6027c15e91a500fd01d67cb8133139e01d20abc49901bf1b441ea88ab0bfa17a48cc88cd0ec60bf424e85ae808f011c36881570e261c7c0d385b306ba037c0f5877c834f011c06d4157808e055c1d340fb801e052a023c6d106ba07e41af8261008e0aac07d404780221b440ab835d1f2e0d7c1308047056e027c839889f053a262a023d27703f22fcc38f8cab008e1a5413a86611f4d055e36885fd0032466209ccb8b08fe25ba08ec0312a35022e00c858480ff265488b822e80ef0a941d94065a2fe1b5202bc5ef00ae22642fe91a502460ada02bc05721ea09cc6094057827200c43028761085a37fc027909f0dd6018c55091db0d5a055c68686e500ae3394ab1806502ae1814108810d1da621e2032c6a70205015e78286050e56015c43c93030b1d015e3028761243d01061cd92088023010400880570976036a02bc05700a200a404c4011802218fc3b1806528ee0044032851900ad019600893791a6600449bc8407002218fc3b19222802300445008865005212ea008c07700ca1f14008806100ca0f2c33484bb1e5e047499a86c880ef18fc3b187210b5e18fc39082fd26f234ca02bc0571d7a04cc25d405785520194500806105d1015653186cd0bf9014e231832280831b448978040806300c40298057007601da029c031034e01443a0805522964c2a018c03100a601449748f7124a612740d9809e80630dac02992e900a23dc486993dd0d26127401882c880a70864455826500fe014c1318c7a80ff17a4307933680a7069c014821904ca) (ReplayFast.packedGroup 6 0x544b540b1802a2532056c01512c902ae00a849c8147005424f40999bfe00d204ac75f06860b5c50f8491011e02545288f1901461cdc42c86a51016222451d80ef0aa626cc522806d288e06dc0ea83f8812b0d6451d943313650146028930a810f04f40588ebe8007000c251407593e22d6c1a38b1e80e71394841406f832a2492034c017096e0fa2031c2ef157236d202fc4ad10ae446c42c879300da020c02f816501ca065a00ac0cb002a000c03180d7020a534a031c0cb002a000c45580b7017a01a4929913f21564a2435b806304e6400c21a900d2262534a034c0cb013e0054026c34b006b00d4065801529a600d4001817a806b01d45ab8035171a1a945c5875b020e25bc4a489ed040a051c0268b1911a62e0c0378b8f00d20d2423f8b6b24722e02037c075006a2c641c9806e80d31d6c47488e512de2e3c50b834916d609bc91c90f5170219140348b85166a2e1c68581ef02022902026cb891b8a02ca01ad0f9006a09840398b6b00ea2d5c4b789ed028e021c5208b19127e0132043c019171e021c5c492c5170601d401a807316d6027c2af820d0eca27b45ab8b19295624fc16282df025e182c7c081c31d69021e0398b6b00322e3c36d896f13da08145c58493013e4b8c0bc4073a1f200d411d8075129222ac13782610dda534449f8e071d6a003c09d811719f10196137839902fa47cc33781c6806b252448b88ab21f22744929807516ae2c6401a800f10be2dac92e82df00ca24fc5c08139093a3df2032c07516ae0b7c5c58b810c8a0d0c02380651f5e2e3c33f87570db62e0c92c8a6d170900d658c8949122e22ac87c89d11716494c5c0864500ea2d5c0438343008e01944f68b8f0eae00d4684812f00e62e0c5b58a6d0db649645c2403597162e3c3ab8b1924a62e0409c89491dde19fc5c18a6d170a23bc5c492c5257600d40f5826f058d021e03a8087127e381c75a40879292245c45590f913a2494c5c5801900e62e3c5b587570db62c645c58b810c8a01d45ab89ed127e3ad492c812f170a29b45c14075929243e44558237122e01d41ac8823248e274433380ac80eb252487c823700ea01cc5b583a913da00645c78b8d1716154c5c08645027223a4472896f163201a429c8b8480eb4ea4520807521f208dc4f6804516d643e42a9823712de0d0c58c804d02922e1462b84c105e2005c9c14075929243e411b826f266e0b22039c26f1f365342037c00500cb00640088949299e0d0c52089ed12de2dac026814716ad017e70481dd27250136094838901cd01160188266803b336c6fc401580060054033810300063d1c00a8259234a0a04001902d03a61ecc3e880e305b10056028801480370044a8d401580063832004c10d03320dbc1a040038006002436580050006002435786a9019617d41a2400980a2000c3a5801b0e7e31d45e680050196000c39f80510e96006c63a8bcd04560144001874b00361cfc63a8bcd01fd000e065805111d6002400d8061002a0074001858d05161624294810f0ece063c7ac4035874a25cc75f40038006046200ec0090196003c07b812d027a13d4988801d18aa19cc00a801b0b121d340c2800324ee014496e8499006a102c022834313a2195a022c005001e4c443a6813d001213d401a801d002a0a2c62a8192803b002400780f7002a0614001801b00c2007201ac051179a001404a8b5e803b1624237809f12223e7a004c003030a01840a14003819603d400182ab0012172c0d140098196000c155801b017e0e9407a80fd01f6018400a8051001216242c68e310312246469080870dfe25fa004c0cb00060aac00d80bf074a007400440258a0600e42d2401d819601440c489190dde3484043857e8013443c0c280610451000e06580bf003606140308015003a002484980350b12000a004c09f0012011c06580f5017e03f407d8ebf001200740c2806100a23ee401284a7222e11343438927183623fc0584025803a3ee403081851aee22ac06580fd00c2014488b844d01561a1c043893e8013007406580f5017e03f407d80b7030a018401280091d7e027c02293a517c23eca022c051009a03ac022404d84ba0482022c9a9019602fc00d801508d627044ef89e3036626c41c782c313a5002601280cb01ea02fc07e80fb00360614030801508d62f1484994fb006a16248878009116900d606580bf00363eaa004d093178a4a9c2c48009221e12b46d38855006a20f49d2948702a1009645580cb017e02dc05e801b00a230148078d21004a25cc5f2837c804b032c05e88ab016e0144602900f1a4203d405f80fd01f6006c0c28061002a3afc9d280250a7a002428081891da609da012c0cb01ea02fc07e80fb1d7e02f445580b700a230148078d2102de005495380a100360614030846b019e0094a7d84ad10ae446c9c9809f14a618a4293901c804b02ec4fb401d819606148b5401b80360074345804501960c6c0798089004a0d6a022c04d008a03fa026c01b0d160224022804d0d5e0562026c0cb0036061408882b509363512022c01b00a22afc00e869102ee051200ec11d0037032c022801b06a60d0c0aa801c803701141a1801d246e006a00ec0450686006c5af8761243e06140cf80151f61006e0228185009a006c5af859d0689006e0c2804d003200545758185009a006c45580450032)) (q (ReplayFast.packedGroup 6 0x1af46068a3f149602a451d81a7012a484a054c00901121d843578ae6812b1e4492f40838032293202fc01901ce02243b0805f145e293c3af809528661b543578a3a80bf00242d0805b091e01b400c80e701320e1c04486bb0de202a40568083026e14f42d1885910160fe4643848f00da241c02f81db1af902b60028359164e517458640a98012123c036801901ce04a404190010f2621640d485a28107168402d8099070e022409b853d0b46216442b87932236020c0b240998012022401f859c81131a4404c80290112224c0a2800881131a2c36380890221026634580891de901be09e806e80bb1cf402e400783ea001a03cc079222502460088f7e810f427c882405d8e8e056a003c05d000d01fe366817c809b01340a9403f80b600fc0088029258e1aac3548c891a82447203dc88f046a3a3a02dc05b0c7e016c49b8761004a006402d80110c46059c2fd94d30006520c88380c9013e023c5678e71243e289408c80a92a12080c2ad83b5016101ce007813e80b7000c01f8011001200c4133803f001217ec00880291a82048497d90ab007e00242fd80110052350409092fb013e534c01885f9013246943e283cb1ce23d442728bc901d20014008805b0c0a1dfc57680e280b7016c05d818f068e02b202dc011001200a46a08312807f00c400d403d9d5208ba005c9a9195e003c005891c804b009400480fe804b0d7c004c2a900b60044039803d020a02dc13880190d9600940078021057a0d6c03d8115036a066c07a803f001100960398105004a016c008803d016e02cc00c8151010e01fc0de81b10122016c01e801100e6041400c81510166021c03f86cb00620aa400880b704e209141ad807b1ed2050a05bc2a9044217cc01240b3807a016c00882a9073205e2043c0fd01720e2c54482d7016500f602d804700b60aa40438011056e00f405b8fe5055100f602d86cb016e01cc01e8025010e00441548ce50c9e0adc00882a901fa0e6c012829f032e15ec05140b7810e01cc02d858f0551021e02d801101f2016c023803d00e6016c008802700ff48cc2d284ff01fa05e4452403d80fe016c00882a90d9600f4929913f04e2040c043403d80b61b2c0238fe3001e01cc01e81e9017e145409d813d0e9a3f0c1f2811a807b016c365803c810f064481c403d801e0044154835b260e052c01e808680ff003c7ef407b86b6040407e801902a2004415485a519e6003c0d78021044204fc01e8217057901ce02d82a9016e0044039807b0b4a01fc17089aa80f702dc03d805b017a03f40808cff0d5e004415484cf025e04f40f2804719e6420c0c88150816f01cc3b280b700b501ee039805b00f61d9405bc2e1238101ee03d805b00220aa403fd1a5207101ee54c805b01fa04040088343003203e450f809f00f602dc24581610f4101ce08280c529fe01fc54c805b017a2a5c3af813901fa040400883430552496c54988ef1d42049c09488550ea21ea450f87e505ba0cac1c383990032494c544815105ce01ca082c04700b50316a7f805b05c24a249288240817b0d6c02d407f88d62a3a02dc05b1132350416482cd03e207ac0fa8f0702b1016e44c87cb03ea016c095407385520adc00c81b90be601cc03f40778046350403b82c8816b18a432a408d822e07e2043c2b7004e0ad2028c047004e46bc2bd80d7019215c43b18e271f123d5c1e983210dc2443c01380512106035c840801f013e021c32e89db017a01b40eb4087810e2954598838916f901be9d290fb1d7d009e0218019038a00840dc802705520aac89f80fd00de01cc023807e80e744fc0c0807280ff054404f8cc324a23b7c2ac80b5020a2f0a037c35f004f01fc021806f0e821cfc0d681b9011a0d740138237022607d4a138aa8811b0aac0a6407f8da601ba039d14b014501be021806f01820aac04f81c5004206e4008804704c201cc2da913f122e01fc84184bd09f901ce130806f055614fca5f804280df010c0e2914b01b5010e04680ef00a200d489f90f5015637fa01dc0730076023407780e5008600d40378e108087010c0778261074a196c697407380e6031208dc5ad013102360c68073811a010c0778261058d010e07780d701ca046c0238195031a01cc0468043058d065607781951fc601bc04c41978b4a007c8738750832b03bc87a4043808608c49e08e2d0e8e070483b411ba34a011c08d802480df44fc0554015802a01ba0c9c0150355058600a8160831f0054491418d802a16e20c4c0151e990156455805480ff005403f416b802a05aa0c2c8ab04350516455814483030054799417d915609320bdc01511f103e600a80f882f300540ef4177915611da0b7c01508ad05b600a8390826f22ac09b4169915614aa0b3c8ab0c7105564558d52812f22ac04b4153802a2f020a8c01512f5050e4558fa6828322ac44d4139802a25d2092c0151ee504864558e86823f0054717411b802a52c208cc0151459043e4558a0a820f22ac8604105802a3c0a081c01523a1040600a890281fb005492140fb9156274207bc8ab0c9503d6455915a81e722ac8a340ef802a5512075c01512d1039e00a94b881cb005498440e3802a24ba06cc01527fd035e00a90dc819f005495d40cb915640a2062c0150189032600a80c8817f005410840bd802a257a05dc01512ad02de00a893c8167) (ReplayFast.packedGroup 6 0x2d7c1a9805b02ba08dc7fe405b8072022402b835316be0d0c45181e9007e15ec0e8920d047e032a02bc12b007300fc2bd87630e461b849cc8ef9006616cc0f480392a1e01569298051815600ca01dc7230a8e10ca019c03313560f2a019c7630b6e07ac8d7803f0066027c4cb803b0132009c0778284807746bc01f89ab080600cc04f8997027a01440768a6903260012019c403007e00cc05784030e0a1c7c04489ab0ec646bc018803f019203540238f951a920ad2019c0330aea02242a187110e3e01e402b80550e0a1c6c02380d50bfe00ec702840d013a494414982b92476536404d403b81263812019d3490e3e1c6c15a808900b648a42c084f109ea133c303805700aa1c7c38d86f10192023c512822d1ce240b473a8033087a00ea02dc05700aa1c14388808b0d1e041c24a809680af15c42bd8089018e15c402a87110e3e1c6c9a485b703d60ae49a4840680ab015477d871b0e3e15c49a4805680ab1c4438281ed16ba0b4c38f871b00aa15d48bc8057987a0ad420340558e222d740448a56808709e40c24041805a00d201dc5d921be222a016c109006e00b4553401d8bda0f5402a400b80162f7200acacf15c62b5a000c01d145e00ec58f8001164a155c59380150c8a02ec23f8201043a111458d80a3014e39c484181a5084640b2000c03b163e00fc593805700022cac34d93d718b241f2000c03b163e02ec00e8a2f002a111401f8b2708fe034458d8067014e158416a857111be2aac0208387162627549d2813d0fbe0ea40b88e250002010c19f4057802a111401f80571656022435e806680af00ec00e803f164e4e9409e8c591dd900ee01d853d017600745178201002a1114593864508fe2c6c033856f0aea2c94595875f095a216c43a80b4807702ec00e8a2f002a111401f8b2708fe2c6c03380a700ae016c59582d50aca18a40618aab20d639f458980fd01ca035c9e1821923724b2c13780f7007643f40e493d91561007600a8445007e02ec593847f003a2c7c00c8b2b00ee01ac9628b251636028c314855920d501ae00a84451652019c03b806b003a2c7c4ea8015164e02ec880873d1f6a4eec1fd806d26662ee203bc01d163e0054222857700cd01ae05d8b27002a11fc4ea8b252846216441b81b707f6007458f844500ce05fc0368534803b007402bc9d51632015c00a401d802a11140338573258615cc8d78b2b27ae133c34d907b0abe2c6a00acb1d00ee2c640478aab003a03843278765017600545958b27163601ac8e68b13018653145174077963a2c9c5948b19017627541a78b0d0aa603f2036c4a509664ac45904057817601b402b406b96462c6c595854d164e18a43ab8067154e44fc91c8269162601ac1c38cca80d72c6c5938b2b01762a9c03380fd24722c4c0618a2f227e0384929823904e200fc591806b00ee030441e80f310aa4e5c592820d01a6043203bcb230db22a9c03380fd24722c4c0ba8b1b0a9a147c2528b270176030c51780e124a608e403581cd234a02040b4820700ed020659186d9154e019c91c8b1302ea2c6c2a6851f094a2c9c31488af163d01de5938b1b0c5202ec2458169164a1f8c37e406b857a2a9a033cb1b01762c9c591803f163a119440e883f10fe019c0358b2b011e22847428aab16260e1c0ec82b880d702ec5918b2716362c74232881b10aa4e5c592881d107e446c1fe803f235e28bc10080a70a9e05cc0d0899300d62a9a033c0bb16462c9c58d8b1d08ca206c42a9397164a207441f881922360ff401f848b0142019c59591af145e0324100854f02e606844c9806b870e37c2033c6290a9a110a02dc0bb00b62ca400a8b1880b700fc05d808116422754593806b15061b8c0e8805b163a2c641a785531619016e2ba89d501022c843518149235e02ec068847f0c8a228c0f3918b1c360fec2528506803b02ec00e806d13a90076592801d15ee081c02b8b1d00064a241e883f680af2c9400e8af7040e16a442d878510b2202c02d80bb088a034407880a1164e028c0db83fb015e0ef41fc401d81761d743ac8b291656005602b809f01320054013801d0022017e001899680af017c04c8015004e006404f848500c239c405389b2803b0054008805f01121d8435e801d1356228c085857b03d21c8c37080398106018413e401d8796006409e80990112007404f8027090a39c453480a71371007600c813d0022022435e876113e200e400f80510b5a05bc04f86ad0cf5005602f8019013202243b0803f00461b5439186af003a019c04a857b002a000c0fd809f014e39c406c80ef00ae099c03b409581121d8436a86a9007e008c3918d41243e006409e805f013e0f2c24289f101121d8400f89fd14d24ca46e1818328de000a00ec08900be006404a813d00620f2c00e89f0812b02243b0803f00461c8c2bd8015000600c470640838ec2043a02fc083011e01b402f8aab00120dac1c08131028e04d4047801901ce02643b08129068e044c0b186e50f1e3a7c3ed86ad1b422b2c0708509158d017e04c839b0106017c0368019011202b404a8b2524a2028c09480a9016204b40c48d4c8163368c08f8fea812b00fc04a40ad8012494c091913e812b022435e80950011020e01f8082812b17ec0a0857b0156027c1e580311dfe3062041c019011e289402f808301320e6c1c380890de2))) (q (q (ReplayFast.packedGroup 5 0x15a024c05b0001007e0248057002200941258261011e08f4301801f044a18aa024c05700223284000804d03fa1ebc3dd8259004a09840278049004a098401a8011047a180c27f801f24a605b402e902d27521264028800d01b9017611e836d05da0c7c119404f9ebe0c6474a404d8062367418c8dfa8073001418382f51f1900be3d48000805b00bc04f402b808e0bea011c0270f5100560118035002a003401640158046036c00a92e9081e008e00a92e90046011c026951a80470ef402e806100460004a69802a8047013c02e8d4100460f3401c87650f8a0a94530405d8002013c36586d3002200d41e691a500ce0d643a88e0100b9019e0308001079a4ba4a7f8751052a1734506949103160cea02ec18b05d5013e974804f2a35016e03d8004809f4ea41e6804f000207fc3a8404f80220f3400081cb0ea101361338008802b0054027950f05a20f3402680390066016c43c90c703d207d47c390f480b701341e682d100720054a878671029e018a02bc005046a0002026c015069a543a00ac061009a00541b58029234a061a00ac04d0052543c2f7845d00fe421400a91a5056d00561e682d125d2023c00a93f1006d013602b92890099015e16883bd0056000202ac0111bb20234700402b9f7600ac1434051841a033a01dc49921120a1a01cc0cd000100ce4d48000801b00cc00685ad044600343b1803901121c14179403980aa016c0288eb5007600340198061007e00e43b1801f0daa28e402b8ce10ad9015e006803f0ae200e48d780c901ae389c0f184c680ab00ec02d800d0066018401f85710b5a00e43b191af0e8a1d2c06a801f1aae0f4c61e80d700f9014601d8033001a01842b880390ec6011c00f80510e961b2c1ed8dc280a300342b880390066018401d8047003e016c01f85ad0ec60154028809e80ab01843928f890dbe073c10481f308aa161a01dc033007e016c04f803b00c2015401386c480ab00ec01f8039008e46bc7bc806e80a3009c6728b5d19c100ee02d80391d6a1f0c03a8089117d003601f800d013200e43b1872b0e5248342a186df02a9003601f8025001a098402a400d8066018402b800500721d8c00680890ace04dc01d820a801b015c00280390ec60144006803b0f850036002800d28a62d7a028c005001a05747fe8b5e801b014400681372a1d003602b800d1d6a016e01c91af27490036006808916bd014602880890a91014635e800d010e0142006c7632986016c19e815d0ec61c8c02e80390d7a52bc019823700ce02ac1e7800d203217dc8424067867a0574219820b0009016e357823701fd015e79280398af600e404480570686) (ReplayFast.packedGroup 4 0x57c029400f8006003a013c225013d003e00784ae803f003ca0e4013a82a003e0128001001e00bc00f824b0002003c0188267004e00a40928015002600c400282f5005600b46c2809e805b005404781d30f6e1fec2f080131c823eb44848b3b153e3e74286954d1f4900ae00983ba803f003c00f8000804f00040098214801f0004009802b004e004400a8047011e00041258013006200b47148dc101d200cc0dd800f013e10947a2899705624142007c00100220054023802d002600c46e08377001d00ce0098e32805b000400a80470026027c016843d185d00b60098e42801f00b4125800100220054023800f1942023c0099407185e3d3c31580e90d9e133c0529436805b009c00080110026011c3a78e911dde0c0c0168e1c805f004c01c401f80261cb40998004802700540098047004a004c00f8261005e045c019800f15a900ce08b81f90b1d004e012801f007e00040188267047208dc0199091288601c40094033806632bc08b803d001e0dac021401f803e013c92e90fd212201340df81c300ca13e47688326809f009400f803f0062013400c81bf038608dc133804f14de08f2027c047022e015481a8072809b04b400fc01f008e009400f866702ba00fc01882670d2a1a6407d86c70d9a037c30d923b06e205da00fc01f004e)) (q (ReplayFast.packedGroup 3 0x124003801504ca007c01a4007800a0474003804900460002003c0050062001c023951a800f0014018801b056e0af49d480150002002413080350ea2004c0488603002e001c9b14009aa2200160048035000a009c00a826104ca17ec009800b004207e4034813c80170054008800a804f00140008359002a09943698047003e004c3a8806321fa055c113400b804e279a002c0050052000401f82b504e603ec1388df1057a002c1b1866704ce05ec82b4029800200b401780451ee200a4015402f807e00540228f71005643d4155805f13e500b611b923b0aa6112c1c086af104605ac10992c7007500ae00a80128053) (q (ReplayFast.packedGroup 2 0x8b4512875f010a2b0407583810261000e00180050c09000e01a8003000a4cdc00e8007002a00340074003806a0054003800d00123e5c001801e801300047fb80052a1e0022003c00b000e00149d4800100b23fdc02a82fa8017002c0038015006a05ac009400b800a2f1a004c00702d6099a003c005023a) (ReplayFast.packedGroup 1 0x4a000c00080db001a0102000c003026a0dac01b808f0002010400680190096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29622 : (runProg 6 (evenMask 217) (s29622,get4 s29622 0) p29622).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h44 h76 h82 h87 h88 h90 h96 h100 h102 h108 h114 h116 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s29622 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,Z7693,(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R (R Z5017 u76 76) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1892,(R Z5795 u102 102),Z1892,Z1892⟩,⟨(R (R u116 (R (R Z2696 u100 100) u114 114) 116) u120 120),Z6854,(R (R u116 (R (R Z2696 u100 100) u114 114) 116) u120 120),(R (R u116 (R (R Z2696 u100 100) u114 114) 116) u120 120)⟩⟩,⟨⟨(R u1 Z195 1),Z3848,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1076,(R Z5199 u102 102),Z1076,Z1076⟩,⟨Z2041,Z6067,Z2041,Z2041⟩,⟨Z2987,(R Z7037 u82 82),Z2987,Z2987⟩⟩,⟨⟨Z401,(R (R (R Z4542 u32 32) u96 96) u120 120),Z401,Z401⟩,⟨Z1296,Z5403,Z1296,Z1296⟩,⟨Z2187,(R (R Z6332 u44 44) u108 108),Z2187,Z2187⟩,⟨Z3201,(R Z7195 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z656 79),(R Z4863 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1496 u95 95),(R (R (R Z5709 u32 32) u96 96) u100 100),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2393,(R (R Z6688 u44 44) u108 108),Z2393,Z2393⟩,⟨Z3378,Z7574,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,Z7732,(R u65 Z31 65)⟩,⟨Z885,(R Z5064 u102 102),Z885,Z885⟩,⟨Z1929,(R Z5812 u102 102),Z1929,Z1929⟩,⟨Z2750,Z6893,Z2750,Z2750⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R u24 Z1092 24),(R Z5289 u120 120),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6120,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u63 Z3023 63),Z7098,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4737 u76 76) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1355,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1355,Z1355⟩,⟨Z2319,Z6472,Z2319,Z2319⟩,⟨Z3223,(R Z7231 u82 82),Z3223,Z3223⟩⟩,⟨⟨Z695,Z4890,Z695,Z695⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5725 u32 32) u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2454,Z6740,Z2454,Z2454⟩,⟨Z3455,Z7611,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,Z7764,(R u65 Z66 65)⟩,⟨(R u87 Z960 87),(R (R (R Z5138 u32 32) u96 96) u100 100),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z1945,Z5839,Z1945,Z1945⟩,⟨Z2806,(R (R Z6966 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z290,Z4174,Z290,Z290⟩,⟨(R u87 Z1168 87),(R (R Z5352 u32 32) u96 96),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2125,(R Z6176 u82 82),Z2125,Z2125⟩,⟨(R (R Z3095 u44 44) u52 52),Z7126,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4781 u120 120),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1393 u95 95),(R (R Z5558 u90 90) u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2350,(R (R Z6552 u44 44) u108 108),Z2350,Z2350⟩,⟨(R u127 Z3250 127),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z715,(R (R Z4923 u76 76) u90 90),Z715,Z715⟩,⟨Z1724,(R (R Z5746 u32 32) u96 96),Z1724,Z1724⟩,⟨(R u49 Z2515 49),(R Z6762 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3506,Z7643,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,Z7817,(R u65 Z129 65)⟩,⟨(R u116 Z1005 116),(R (R Z5162 u102 102) u120 120),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2024,Z5955,Z2024,Z2024⟩,⟨(R u113 Z2940 113),Z6997,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R (R Z4428 u32 32) u96 96),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1259,(R (R Z5379 u100 100) u120 120),Z1259,Z1259⟩,⟨Z2155,(R Z6232 u82 82),Z2155,Z2155⟩,⟨(R u127 Z3152 127),Z7156,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z582,(R Z4822 u90 90),Z582,Z582⟩,⟨Z1447,(R (R Z5608 u100 100) u102 102),Z1447,Z1447⟩,⟨Z2366,Z6631,Z2366,Z2366⟩,⟨(R u127 Z3291 127),(R (R Z7365 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1808,(R Z5768 u100 100),Z1808,Z1808⟩,⟨(R u49 Z2551 49),Z6817,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3578,(R (R Z7668 u44 44) u108 108),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,Z7704,(R u1 Z18 1)⟩,⟨(R u15 Z767 15),(R (R Z5025 u76 76) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1897,(R Z5800 u102 102),Z1897,Z1897⟩,⟨(R u49 Z2706 49),Z6861,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3860,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u24 Z1080 24),(R (R Z5247 u32 32) u96 96),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2045,Z6072,Z2045,Z2045⟩,⟨Z2991,(R Z7043 u82 82),Z2991,Z2991⟩⟩,⟨⟨Z406,(R (R Z4554 u100 100) u102 102),Z406,Z406⟩,⟨Z1300,(R Z5412 u120 120),Z1300,Z1300⟩,⟨(R Z2214 u44 44),Z6404,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3211,(R Z7216 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z660 79),(R Z4870 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1506,(R (R (R Z5713 u32 32) u96 96) u100 100),Z1506,Z1506⟩,⟨(R Z2398 u102 102),Z6720,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3417,Z7579,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3699,Z7744,(R u1 Z36 1)⟩,⟨Z889,(R Z5079 u102 102),Z889,Z889⟩,⟨Z1933,Z5819,Z1933,Z1933⟩,⟨Z2767,(R Z6902 u82 82),Z2767,Z2767⟩⟩,⟨⟨Z263,Z3886,Z263,Z263⟩,⟨Z1096,(R Z5328 u90 90),Z1096,Z1096⟩,⟨Z2104,Z6135,Z2104,Z2104⟩,⟨(R u127 Z3045 127),Z7106,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z471,(R Z4746 u76 76),Z471,Z471⟩,⟨Z1366,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1366,Z1366⟩,⟨Z2329,Z6503,Z2329,Z2329⟩,⟨Z3227,(R Z7237 u82 82),Z3227,Z3227⟩⟩,⟨⟨Z703,Z4894,Z703,Z703⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5730 u32 32) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2479 u44 44),Z6747,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3463,(R (R Z7618 u44 44) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3742,Z7772,(R u1 Z91 1)⟩,⟨Z967,(R (R Z5142 u32 32) u96 96),Z967,Z967⟩,⟨Z2001,Z5849,Z2001,Z2001⟩,⟨(R u127 (R u87 Z2847 87) 127),Z6975,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4280 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R Z5366 u32 32) u96 96),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2133,(R Z6192 u82 82),Z2133,Z2133⟩,⟨Z3101,Z7131,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z519 15),(R Z4789 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1398,(R Z5566 u90 90),Z1398,Z1398⟩,⟨Z2354,Z6580,Z2354,Z2354⟩,⟨(R u127 Z3255 127),(R Z7274 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z719,(R (R Z4942 u76 76) u100 100),Z719,Z719⟩,⟨Z1737,(R (R (R Z5751 u32 32) u96 96) u120 120),Z1737,Z1737⟩,⟨(R u113 Z2533 113),Z6775,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3522,(R (R Z7647 u44 44) u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z146,Z3774,(R (R Z7826 u44 44) u108 108),Z146⟩,⟨Z1023,Z5173,Z1023,Z1023⟩,⟨Z2029,Z6007,Z2029,Z2029⟩,⟨(R u113 Z2952 113),Z7009,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u24 Z365 24),(R (R (R Z4515 u32 32) u96 96) u100 100),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1280,(R Z5385 u102 102),Z1280,Z1280⟩,⟨Z2169,Z6260,Z2169,Z2169⟩,⟨(R u127 Z3163 127),Z7162,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4836,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1471,Z5643,Z1471,Z1471⟩,⟨Z2370,(R (R Z6655 u44 44) u108 108),Z2370,Z2370⟩,⟨Z3317,(R (R Z7439 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1815 u100 100),(R Z5774 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6822,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3593,(R (R Z7673 u44 44) u108 108),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R (R Z7713 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z5032 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1919 u102 102),(R (R Z5804 u102 102) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2731 113),Z6868,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1084,(R (R Z5261 u32 32) u96 96),Z1084,Z1084⟩,⟨Z2049,(R (R Z6084 u44 44) u108 108),Z2049,Z2049⟩,⟨Z3003,(R Z7051 u82 82),Z3003,Z3003⟩⟩,⟨⟨(R u1 Z426 1),(R Z4606 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1304,(R (R Z5512 u90 90) u102 102),Z1304,Z1304⟩,⟨(R Z2236 u108 108),Z6420,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3215,(R Z7220 u82 82),Z3215,Z3215⟩⟩,⟨⟨Z682,Z4876,Z682,Z682⟩,⟨Z1517,(R (R (R Z5717 u32 32) u96 96) u102 102),Z1517,Z1517⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6731 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3433,(R (R Z7592 u44 44) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3706,Z7752,(R u1 Z41 1)⟩,⟨Z927,(R (R Z5105 u90 90) u100 100),Z927,Z927⟩,⟨Z1937,(R Z5825 u120 120),Z1937,Z1937⟩,⟨Z2776,(R (R (R Z6912 u44 44) u82 82) u108 108),Z2776,Z2776⟩⟩,⟨⟨Z272,Z4024,Z272,Z272⟩,⟨Z1122,(R Z5334 u90 90),Z1122,Z1122⟩,⟨Z2109,Z6143,Z2109,Z2109⟩,⟨(R u127 Z3056 127),Z7111,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z478,Z4751,Z478,Z478⟩,⟨Z1375,(R (R Z5544 u90 90) u100 100),Z1375,Z1375⟩,⟨Z2340,(R (R Z6515 u44 44) u108 108),Z2340,Z2340⟩,⟨(R u63 Z3235 63),(R Z7246 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z707,(R (R Z4907 u76 76) u90 90),Z707,Z707⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5734 u32 32) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2502 u108 108),(R Z6752 u82 82),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3489,Z7632,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3749,(R (R Z7789 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z973,(R (R Z5146 u32 32) u96 96),Z973,Z973⟩,⟨Z2007,(R Z5857 u120 120),Z2007,Z2007⟩,⟨(R u24 Z2863 24),Z6982,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u15 Z309 15),Z4288,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1194 24),(R (R Z5371 u32 32) u96 96),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2141,(R Z6204 u82 82),Z2141,Z2141⟩,⟨(R u116 Z3112 116),Z7136,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4796 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1408,(R Z5571 u90 90),Z1408,Z1408⟩,⟨Z2358,Z6607,Z2358,Z2358⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z723,(R Z4951 u76 76),Z723,Z723⟩,⟨Z1765,(R (R Z5756 u100 100) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2537 113),Z6789,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3547,Z7653,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z164,Z3817,(R (R Z7833 u44 44) u108 108),Z164⟩,⟨(R u87 Z1052 87),Z5178,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2033,Z6015,Z2033,Z2033⟩,⟨(R u113 Z2958 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z375,(R (R (R Z4519 u32 32) u96 96) u102 102),Z375,Z375⟩,⟨(R Z1286 u90 90),Z5390,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2179,(R (R Z6275 u44 44) u108 108),Z2179,Z2179⟩,⟨Z3177,Z7168,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4850 u32 32) u96 96) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1480,(R (R Z5657 u32 32) u96 96),Z1480,Z1480⟩,⟨Z2377,Z6668,Z2377,Z2377⟩,⟨Z3324,(R (R Z7469 u44 44) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1825,(R (R Z5780 u100 100) u120 120),Z1825,Z1825⟩,⟨(R u113 Z2632 113),Z6832,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3620,(R (R Z7680 u44 44) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,(R (R Z7725 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5047 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1925,(R (R Z5808 u102 102) u120 120),Z1925,Z1925⟩,⟨(R u113 Z2739 113),Z6879,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3876,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1088 24),(R (R (R Z5265 u32 32) u96 96) u120 120),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z6104 u82 82),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R (R Z3016 u90 90) u114 114),(R (R Z7077 u44 44) u108 108),(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z441 65),Z4696,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1308,(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),Z1308,Z1308⟩,⟨Z2241,(R (R Z6432 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3219,(R Z7227 u82 82),Z3219,Z3219⟩⟩,⟨⟨Z690,Z4882,Z690,Z690⟩,⟨Z1534,(R (R (R Z5721 u32 32) u96 96) u102 102),Z1534,Z1534⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6736,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3445,Z7601,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3721,Z7758,(R u1 Z45 1)⟩,⟨(R u87 Z949 87),(R (R Z5112 u90 90) u120 120),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z1941,(R Z5829 u120 120),Z1941,Z1941⟩,⟨(R (R Z2801 u114 114) u120 120),Z6939,(R (R Z2801 u114 114) u120 120),(R (R Z2801 u114 114) u120 120)⟩⟩,⟨⟨Z281,(R (R (R Z4078 u32 32) u76 76) u96 96),Z281,Z281⟩,⟨(R Z1126 u88 88),(R Z5339 u90 90),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2115,(R (R Z6152 u44 44) u108 108),Z2115,Z2115⟩,⟨(R u127 Z3063 127),Z7116,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z503,Z4762,Z503,Z503⟩,⟨(R Z1388 u95 95),(R (R Z5552 u90 90) u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2345,Z6543,Z2345,Z2345⟩,⟨(R u63 Z3242 63),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z711,(R Z4914 u76 76),Z711,Z711⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5738 u32 32) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2509 49),(R Z6756 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3496,(R (R Z7638 u44 44) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,Z7801,(R u65 Z118 65)⟩,⟨(R u24 Z982 24),(R Z5158 u102 102),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2015,Z5862,Z2015,Z2015⟩,⟨(R u49 Z2920 49),Z6990,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4378 u32 32) u90 90) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R u24 (R Z1203 u23 23) 24) u32 32),(R Z5375 u100 100),(R (R u24 (R Z1203 u23 23) 24) u32 32),(R (R u24 (R Z1203 u23 23) 24) u32 32)⟩,⟨Z2145,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2145,Z2145⟩,⟨(R u63 Z3127 63),Z7148,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4816 u90 90) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1429,(R (R (R Z5599 u32 32) u96 96) u102 102),Z1429,Z1429⟩,⟨Z2362,Z6615,Z2362,Z2362⟩,⟨(R u63 Z3267 63),(R (R Z7327 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1787,(R Z5762 u100 100),Z1787,Z1787⟩,⟨(R u49 Z2547 49),Z6810,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3566,Z7663,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3831,(R (R Z7844 u44 44) u108 108),(R (R Z191 u76 76) u100 100)⟩,⟨(R u87 Z1063 87),Z5183,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2037,(R Z6036 u82 82),Z2037,Z2037⟩,⟨Z2978,(R (R Z7029 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨Z390,(R (R Z4532 u32 32) u96 96),Z390,Z390⟩,⟨Z1292,Z5395,Z1292,Z1292⟩,⟨(R Z2183 u108 108),Z6320,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3196,(R (R (R Z7183 u44 44) u82 82) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4857 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1491,(R (R Z5662 u32 32) u96 96),Z1491,Z1491⟩,⟨Z2384,(R (R Z6683 u44 44) u108 108),Z2384,Z2384⟩,⟨Z3328,Z7569,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R (R Z5009 u32 32) u76 76) u96 96) u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5791 u102 102),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u113 Z2636 113),(R (R Z6843 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3637,Z7687,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,Z7695,(R u1 Z4 1)⟩,⟨(R u15 Z762 15),(R (R (R Z5018 u76 76) u100 100) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1893,(R Z5796 u102 102),Z1893,Z1893⟩,⟨(R u116 (R (R Z2697 u100 100) u114 114) 116),Z6856,(R u116 (R (R Z2697 u100 100) u114 114) 116),(R u116 (R (R Z2697 u100 100) u114 114) 116)⟩⟩,⟨⟨(R u1 Z200 1),Z3849,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1077 24),(R (R (R Z5224 u32 32) u90 90) u96 96),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2042,Z6068,Z2042,Z2042⟩,⟨Z2988,(R Z7040 u82 82),Z2988,Z2988⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4544 u32 32) u96 96) u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1297,Z5404,Z1297,Z1297⟩,⟨(R Z2188 u108 108),Z6335,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3208,(R (R (R Z7197 u44 44) u82 82) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z657 79),(R Z4864 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1497 u95 95),(R (R (R Z5710 u32 32) u96 96) u100 100),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2395 u102 102),Z6695,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3380,Z7576,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,(R (R Z7736 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z886,(R Z5074 u90 90),Z886,Z886⟩,⟨Z1930,(R Z5813 u102 102),Z1930,Z1930⟩,⟨Z2753,(R (R Z6896 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z256,Z3882,Z256,Z256⟩,⟨Z1093,(R Z5307 u120 120),Z1093,Z1093⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z6123,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u63 Z3024 63),Z7100,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1362,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1362,Z1362⟩,⟨Z2326,(R (R Z6476 u44 44) u108 108),Z2326,Z2326⟩,⟨Z3224,(R (R (R Z7233 u44 44) u82 82) u108 108),Z3224,Z3224⟩⟩,⟨⟨Z696,(R Z4891 u120 120),Z696,Z696⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5727 u32 32) u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R Z2476 u44 44),Z6741,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3456,Z7612,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,Z7765,(R u65 Z68 65)⟩,⟨(R u87 Z961 87),(R (R (R Z5139 u32 32) u96 96) u102 102),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1948,(R Z5840 u120 120),Z1948,Z1948⟩,⟨(R u63 Z2811 63),Z6969,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z294,(R (R Z4212 u32 32) u96 96),Z294,Z294⟩,⟨(R u87 Z1171 87),(R (R (R Z5363 u32 32) u96 96) u100 100),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2128,(R Z6184 u82 82),Z2128,Z2128⟩,⟨(R (R Z3096 u44 44) u52 52),Z7127,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4785 u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1394,(R Z5559 u90 90),Z1394,Z1394⟩,⟨Z2351,Z6555,Z2351,Z2351⟩,⟨(R u127 Z3251 127),(R Z7264 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z716,(R (R (R Z4926 u32 32) u76 76) u96 96),Z716,Z716⟩,⟨Z1734,(R (R (R Z5747 u32 32) u96 96) u120 120),Z1734,Z1734⟩,⟨(R u49 Z2524 49),(R Z6763 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3517,Z7644,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R (R Z7818 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R u116 Z1006 116),(R Z5163 u102 102),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2025,Z5959,Z2025,Z2025⟩,⟨(R u113 Z2943 113),Z6999,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z353,(R (R Z4472 u32 32) u96 96),Z353,Z353⟩,⟨Z1260,(R Z5382 u102 102),Z1260,Z1260⟩,⟨Z2156,Z6236,Z2156,Z2156⟩,⟨(R u127 Z3153 127),Z7157,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z586,(R (R Z4823 u90 90) u120 120),Z586,Z586⟩,⟨Z1468,(R Z5620 u102 102),Z1468,Z1468⟩,⟨Z2367,(R (R Z6635 u44 44) u108 108),Z2367,Z2367⟩,⟨(R u127 Z3293 127),(R (R Z7378 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4978 u76 76) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1812 u100 100),(R Z5770 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2594,Z6818,Z2594,Z2594⟩,⟨Z3579,Z7669,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R (R Z7707 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),(R (R Z5027 u76 76) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1911,(R Z5801 u102 102),Z1911,Z1911⟩,⟨(R u49 Z2707 49),Z6863,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3861,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1081,(R (R (R Z5258 u32 32) u96 96) u100 100),Z1081,Z1081⟩,⟨Z2046,Z6076,Z2046,Z2046⟩,⟨Z2992,(R Z7044 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z411 1),(R Z4574 u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1301,Z5414,Z1301,Z1301⟩,⟨Z2229,Z6408,Z2229,Z2229⟩,⟨Z3212,(R Z7217 u82 82),Z3212,Z3212⟩⟩,⟨⟨Z669,(R Z4871 u102 102),Z669,Z669⟩,⟨Z1507,(R (R (R (R Z5714 u32 32) u96 96) u100 100) u120 120),Z1507,Z1507⟩,⟨(R Z2399 u102 102),Z6721,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3418,Z7581,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3701,Z7746,(R u1 Z38 1)⟩,⟨Z917,Z5081,Z917,Z917⟩,⟨Z1934,(R Z5820 u120 120),Z1934,Z1934⟩,⟨Z2768,(R Z6905 u82 82),Z2768,Z2768⟩⟩,⟨⟨Z267,(R (R Z4006 u32 32) u96 96),Z267,Z267⟩,⟨Z1110,(R (R (R Z5329 u32 32) u90 90) u96 96),Z1110,Z1110⟩,⟨Z2105,Z6136,Z2105,Z2105⟩,⟨(R u127 Z3049 127),Z7107,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z472,(R Z4747 u76 76),Z472,Z472⟩,⟨Z1369,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1369,Z1369⟩,⟨Z2330,Z6504,Z2330,Z2330⟩,⟨Z3228,(R Z7241 u82 82),Z3228,Z3228⟩⟩,⟨⟨Z704,(R Z4895 u120 120),Z704,Z704⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5731 u32 32) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2494,(R Z6748 u82 82),Z2494,Z2494⟩,⟨Z3465,(R (R Z7623 u44 44) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3745,(R (R Z7777 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z970,(R (R Z5143 u32 32) u96 96),Z970,Z970⟩,⟨Z2002,Z5853,Z2002,Z2002⟩,⟨(R u127 Z2849 127),(R (R Z6977 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z298 u102 102),Z4282,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R Z5367 u32 32) u96 96),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2134,(R Z6196 u82 82),Z2134,Z2134⟩,⟨(R u116 Z3106 116),(R (R Z7132 u44 44) u108 108),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4790 u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1402,(R Z5567 u90 90),Z1402,Z1402⟩,⟨Z2355,(R (R Z6583 u44 44) u108 108),Z2355,Z2355⟩,⟨(R u127 Z3257 127),(R Z7276 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z720,(R (R Z4943 u76 76) u102 102),Z720,Z720⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R Z5753 u100 100) u102 102),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u113 Z2534 113),Z6785,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3524,Z7648,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z158,Z3810,Z7828,Z158⟩,⟨(R Z1046 u23 23),Z5174,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2030,(R (R Z6009 u44 44) u108 108),Z2030,Z2030⟩,⟨(R u113 Z2953 113),(R (R Z7011 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z366,(R (R (R Z4516 u32 32) u96 96) u100 100),Z366,Z366⟩,⟨(R Z1282 u90 90),(R Z5386 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2170,Z6264,Z2170,Z2170⟩,⟨(R u127 Z3164 127),(R (R Z7163 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4838 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1473,(R (R (R Z5653 u32 32) u96 96) u100 100),Z1473,Z1473⟩,⟨Z2371,(R (R Z6656 u44 44) u108 108),Z2371,Z2371⟩,⟨Z3318,Z7442,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4993 u76 76) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,(R Z5775 u100 100),Z1817,Z1817⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z6824 u44 44) u108 108),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3595,Z7674,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,Z7716,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5037 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1920 u102 102),(R Z5805 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2732 113),(R (R Z6874 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1085,(R (R Z5262 u32 32) u96 96),Z1085,Z1085⟩,⟨Z2050,Z6096,Z2050,Z2050⟩,⟨(R Z3012 u114 114),(R Z7052 u82 82),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4610 u102 102) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1305,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1305,Z1305⟩,⟨(R Z2237 u108 108),Z6424,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3216,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3216,Z3216⟩⟩,⟨⟨Z684,Z4877,Z684,Z684⟩,⟨Z1518,(R (R (R Z5718 u32 32) u96 96) u102 102),Z1518,Z1518⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6732,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3434,Z7595,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,Z7753,(R u1 Z42 1)⟩,⟨(R Z938 u23 23),(R (R Z5106 u90 90) u102 102),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1938,Z5826,Z1938,Z1938⟩,⟨Z2778,(R Z6915 u82 82),Z2778,Z2778⟩⟩,⟨⟨Z273,Z4034,Z273,Z273⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5335 u90 90),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2110,Z6147,Z2110,Z2110⟩,⟨(R u127 Z3057 127),Z7112,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z483,(R Z4754 u90 90),Z483,Z483⟩,⟨Z1381,(R (R Z5547 u90 90) u100 100),Z1381,Z1381⟩,⟨Z2342,(R (R Z6516 u44 44) u108 108),Z2342,Z2342⟩,⟨(R u63 Z3237 63),(R Z7247 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z708,(R (R (R Z4910 u32 32) u76 76) u96 96),Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5735 u32 32) u96 96) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2503 u108 108),(R Z6753 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3491,Z7633,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R (R Z7790 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R u24 Z976 24),(R (R Z5147 u32 32) u96 96),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2009,Z5859,Z2009,Z2009⟩,⟨(R u24 Z2875 24),Z6984,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u15 Z318 15),Z4292,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1195 24),(R (R Z5372 u32 32) u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2142,(R Z6207 u82 82),Z2142,Z2142⟩,⟨(R u116 Z3115 116),(R (R Z7140 u44 44) u108 108),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u79 Z555 79),Z4797,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1409,(R Z5573 u90 90),Z1409,Z1409⟩,⟨Z2359,Z6608,Z2359,Z2359⟩,⟨Z3264,(R (R (R Z7286 u44 44) u82 82) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4967 u76 76) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1770,(R (R Z5757 u100 100) u102 102),Z1770,Z1770⟩,⟨(R u113 Z2538 113),Z6791,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3553,(R (R Z7655 u44 44) u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z173,Z3823,(R (R Z7835 u44 44) u108 108),Z173⟩,⟨(R u87 Z1053 87),Z5179,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2034,Z6031,Z2034,Z2034⟩,⟨Z2961,Z7018,Z2961,Z2961⟩⟩,⟨⟨Z380,(R (R (R Z4520 u32 32) u96 96) u102 102),Z380,Z380⟩,⟨Z1289,Z5391,Z1289,Z1289⟩,⟨Z2180,(R (R Z6276 u44 44) u108 108),Z2180,Z2180⟩,⟨Z3188,Z7169,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4852 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1481,(R (R Z5659 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2378,Z6672,Z2378,Z2378⟩,⟨Z3325,Z7472,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1831,(R (R Z5783 u100 100) u120 120),Z1831,Z1831⟩,⟨(R u113 Z2633 113),(R (R Z6834 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3632,(R (R Z7681 u44 44) u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R (R Z7726 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5048 u76 76) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1926,(R Z5809 u102 102),Z1926,Z1926⟩,⟨(R u113 Z2743 113),Z6883,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3878,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1089 24),(R (R Z5266 u32 32) u96 96),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6107,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R Z3017 u90 90) u114 114),Z7095,(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4710 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1309,(R (R (R (R Z5533 u32 32) u90 90) u96 96) u102 102),Z1309,Z1309⟩,⟨Z2295,Z6444,Z2295,Z2295⟩,⟨Z3220,(R Z7228 u82 82),Z3220,Z3220⟩⟩,⟨⟨Z691,Z4883,Z691,Z691⟩,⟨Z1535,(R (R (R (R Z5722 u32 32) u96 96) u102 102) u120 120),Z1535,Z1535⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6737,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3451,Z7604,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3724,(R (R Z7759 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u87 Z950 87),(R (R Z5116 u32 32) u96 96),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1942,(R Z5835 u120 120),Z1942,Z1942⟩,⟨(R (R (R Z2802 u102 102) u114 114) u120 120),(R (R Z6941 u44 44) u108 108),(R (R (R Z2802 u102 102) u114 114) u120 120),(R (R (R Z2802 u102 102) u114 114) u120 120)⟩⟩,⟨⟨Z284,(R (R (R Z4080 u32 32) u76 76) u96 96),Z284,Z284⟩,⟨(R Z1127 u82 82),(R (R Z5341 u32 32) u96 96),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2116,Z6155,Z2116,Z2116⟩,⟨Z3071,Z7117,Z3071,Z3071⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4768,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1389 u95 95),(R (R Z5554 u90 90) u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2347,Z6544,Z2347,Z2347⟩,⟨(R u63 Z3247 63),(R Z7255 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z712,(R Z4916 u76 76),Z712,Z712⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5739 u32 32) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2510 49),(R Z6757 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3498,Z7639,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R (R Z7808 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z984,(R Z5159 u102 102),Z984,Z984⟩,⟨Z2016,(R Z5863 u120 120),Z2016,Z2016⟩,⟨(R u49 Z2921 49),Z6993,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R (R (R Z4379 u32 32) u90 90) u96 96),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u24 (R Z1205 u23 23) 24),(R Z5376 u100 100),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨Z2146,(R (R (R Z6216 u44 44) u82 82) u108 108),Z2146,Z2146⟩,⟨(R u63 Z3128 63),Z7150,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z568,(R (R Z4817 u90 90) u102 102),Z568,Z568⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5601 u32 32) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2363,Z6623,Z2363,Z2363⟩,⟨(R u63 Z3269 63),Z7336,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4972 u76 76) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1788,(R Z5763 u100 100),Z1788,Z1788⟩,⟨(R u49 Z2548 49),Z6811,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3572,Z7665,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3842,(R (R Z7845 u44 44) u108 108),(R (R Z192 u76 76) u100 100)⟩,⟨(R u87 Z1064 87),Z5186,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2038,Z6044,Z2038,Z2038⟩,⟨Z2980,(R (R Z7030 u44 44) u108 108),Z2980,Z2980⟩⟩,⟨⟨Z392,(R (R Z4536 u32 32) u96 96),Z392,Z392⟩,⟨Z1293,Z5397,Z1293,Z1293⟩,⟨(R Z2184 u108 108),Z6323,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3197,(R Z7184 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4858 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1493,(R (R Z5663 u100 100) u102 102),Z1493,Z1493⟩,⟨Z2386,(R (R Z6684 u44 44) u108 108),Z2386,Z2386⟩,⟨Z3352,Z7570,Z3352,Z3352⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R (R Z5010 u32 32) u76 76) u96 96),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1871,(R Z5792 u102 102),Z1871,Z1871⟩,⟨(R u116 Z2682 116),Z6847,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3639,Z7689,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,Z7696,(R u1 Z5 1)⟩,⟨(R u15 Z763 15),(R (R Z5022 u76 76) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1894,(R Z5797 u102 102),Z1894,Z1894⟩,⟨(R (R u116 (R (R Z2699 u100 100) u114 114) 116) u120 120),(R (R Z6858 u44 44) u108 108),(R (R u116 (R (R Z2699 u100 100) u114 114) 116) u120 120),(R (R u116 (R (R Z2699 u100 100) u114 114) 116) u120 120)⟩⟩,⟨⟨(R u1 Z201 1),Z3854,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1078 24),(R (R Z5225 u90 90) u100 100),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2043,Z6069,Z2043,Z2043⟩,⟨Z2989,(R Z7041 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4548 u32 32) u96 96),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1298,Z5407,Z1298,Z1298⟩,⟨Z2189,Z6344,Z2189,Z2189⟩,⟨Z3209,(R Z7200 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4865 u100 100) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1499 u95 95),(R (R (R Z5711 u32 32) u96 96) u100 100),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2396 u102 102),Z6718,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3395,Z7577,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,Z7741,(R u65 Z34 65)⟩,⟨Z887,(R (R Z5077 u32 32) u96 96),Z887,Z887⟩,⟨Z1931,(R Z5816 u102 102),Z1931,Z1931⟩,⟨Z2756,Z6897,Z2756,Z2756⟩⟩,⟨⟨Z261,Z3883,Z261,Z261⟩,⟨Z1094,(R Z5311 u120 120),Z1094,Z1094⟩,⟨Z2083,Z6131,Z2083,Z2083⟩,⟨(R u63 Z3025 63),(R (R Z7102 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z455,(R (R Z4741 u76 76) u100 100),Z455,Z455⟩,⟨Z1363,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1363,Z1363⟩,⟨Z2327,Z6495,Z2327,Z2327⟩,⟨Z3225,(R Z7234 u82 82),Z3225,Z3225⟩⟩,⟨⟨Z697,Z4892,Z697,Z697⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5728 u32 32) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2477 u44 44),(R (R Z6743 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3458,(R (R Z7613 u44 44) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,Z7768,(R u65 Z70 65)⟩,⟨(R u87 Z962 87),(R (R Z5140 u32 32) u96 96),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨Z1977,Z5843,Z1977,Z1977⟩,⟨(R u63 Z2814 63),Z6971,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4270 u32 32) u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u87 Z1174 87),(R (R (R Z5364 u32 32) u96 96) u102 102),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2130,(R Z6187 u82 82),Z2130,Z2130⟩,⟨(R (R Z3097 u44 44) u52 52),Z7128,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z512,Z4786,Z512,Z512⟩,⟨Z1396,(R Z5562 u90 90),Z1396,Z1396⟩,⟨Z2352,Z6563,Z2352,Z2352⟩,⟨(R u127 Z3253 127),(R Z7270 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z717,(R (R Z4938 u76 76) u90 90),Z717,Z717⟩,⟨Z1735,(R (R Z5749 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u113 Z2530 113),Z6772,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3519,Z7645,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z139,Z3769,(R (R Z7823 u44 44) u108 108),Z139⟩,⟨(R u116 Z1016 116),(R Z5164 u102 102),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2027,Z5960,Z2027,Z2027⟩,⟨(R u113 Z2946 113),Z7002,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u24 Z356 24),(R (R (R Z4513 u32 32) u96 96) u100 100),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1273,(R Z5383 u102 102),Z1273,Z1273⟩,⟨Z2167,Z6244,Z2167,Z2167⟩,⟨(R u127 Z3154 127),(R (R Z7158 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4827 u32 32) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1469,(R Z5621 u102 102),Z1469,Z1469⟩,⟨Z2368,(R (R Z6636 u44 44) u108 108),Z2368,Z2368⟩,⟨(R u127 Z3296 127),(R (R Z7429 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1813 u100 100),(R (R Z5771 u100 100) u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2608 49),Z6819,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3589,Z7671,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,Z7708,(R u65 Z20 65)⟩,⟨(R u79 Z788 79),(R (R Z5028 u76 76) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1912,(R Z5802 u102 102),Z1912,Z1912⟩,⟨(R u49 Z2719 49),(R (R Z6864 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3863,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1082,(R (R (R Z5259 u32 32) u96 96) u102 102),Z1082,Z1082⟩,⟨Z2047,Z6080,Z2047,Z2047⟩,⟨Z2994,(R Z7046 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u1 Z414 1),(R Z4594 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1302,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1302,Z1302⟩,⟨Z2230,Z6412,Z2230,Z2230⟩,⟨Z3213,(R Z7218 u82 82),Z3213,Z3213⟩⟩,⟨⟨Z671,(R Z4872 u102 102),Z671,Z671⟩,⟨Z1509,(R (R (R Z5715 u32 32) u96 96) u100 100),Z1509,Z1509⟩,⟨(R Z2400 u102 102),Z6724,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3420,(R (R Z7583 u44 44) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3703,(R (R Z7749 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z925,Z5084,Z925,Z925⟩,⟨Z1935,Z5823,Z1935,Z1935⟩,⟨Z2769,(R Z6906 u82 82),Z2769,Z2769⟩⟩,⟨⟨Z270,(R (R Z4008 u32 32) u96 96),Z270,Z270⟩,⟨Z1111,(R (R Z5331 u90 90) u102 102),Z1111,Z1111⟩,⟨Z2107,Z6139,Z2107,Z2107⟩,⟨(R u127 Z3050 127),Z7108,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z473,(R (R Z4748 u76 76) u120 120),Z473,Z473⟩,⟨Z1370,(R (R (R Z5542 u90 90) u100 100) u102 102),Z1370,Z1370⟩,⟨Z2338,Z6507,Z2338,Z2338⟩,⟨Z3229,(R (R (R Z7243 u44 44) u82 82) u108 108),Z3229,Z3229⟩⟩,⟨⟨Z705,(R Z4898 u120 120),Z705,Z705⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5732 u32 32) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2495,(R Z6749 u82 82),Z2495,Z2495⟩,⟨Z3467,(R (R Z7625 u44 44) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3746,Z7781,(R u1 Z100 1)⟩,⟨(R u24 Z971 24),(R (R Z5144 u32 32) u96 96),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2004,(R Z5854 u120 120),Z2004,Z2004⟩,⟨(R u127 (R u87 Z2850 87) 127),Z6980,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨(R Z299 u102 102),Z4284,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R Z5369 u32 32) u96 96),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2135,(R Z6200 u82 82),Z2135,Z2135⟩,⟨(R u116 Z3108 116),Z7133,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u15 Z531 15),Z4791,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1403,(R Z5568 u90 90),Z1403,Z1403⟩,⟨Z2356,(R (R Z6584 u44 44) u108 108),Z2356,Z2356⟩,⟨(R u127 Z3258 127),(R Z7277 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z721,(R Z4944 u76 76),Z721,Z721⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R Z5754 u100 100) u102 102),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u113 Z2535 113),Z6786,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3525,Z7650,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z159,Z3813,Z7829,Z159⟩,⟨Z1048,(R Z5175 u120 120),Z1048,Z1048⟩,⟨Z2031,(R (R Z6011 u44 44) u108 108),Z2031,Z2031⟩,⟨(R u113 Z2955 113),Z7012,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u24 Z369 24),(R (R (R Z4517 u32 32) u96 96) u102 102),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1283 u90 90),(R (R Z5387 u102 102) u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2171,Z6271,Z2171,Z2171⟩,⟨(R u127 Z3165 127),(R (R Z7165 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4839 u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1478,(R (R (R Z5654 u32 32) u96 96) u102 102),Z1478,Z1478⟩,⟨Z2373,Z6659,Z2373,Z2373⟩,⟨Z3320,Z7446,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1819,(R (R Z5776 u100 100) u120 120),Z1819,Z1819⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6828,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3596,Z7677,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,Z7717,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5038 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1922 u102 102),(R Z5806 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2733 113),(R (R Z6876 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1086,(R (R Z5263 u32 32) u96 96),Z1086,Z1086⟩,⟨Z2053,Z6100,Z2053,Z2053⟩,⟨(R (R Z3013 u90 90) u114 114),Z7058,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z437 65),Z4658,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1306,(R (R Z5522 u90 90) u100 100),Z1306,Z1306⟩,⟨(R Z2238 u108 108),Z6428,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3217,(R Z7225 u82 82),Z3217,Z3217⟩⟩,⟨⟨Z688,Z4879,Z688,Z688⟩,⟨Z1519,(R (R (R Z5719 u32 32) u96 96) u102 102),Z1519,Z1519⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6733,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3437,Z7596,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,(R (R Z7754 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R Z940 u23 23),(R Z5109 u90 90),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1939,Z5827,Z1939,Z1939⟩,⟨Z2788,Z6934,Z2788,Z2788⟩⟩,⟨⟨Z275,(R Z4058 u76 76),Z275,Z275⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5336 u90 90),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2112,Z6148,Z2112,Z2112⟩,⟨(R u127 Z3061 127),(R (R Z7113 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z484,(R (R Z4757 u32 32) u96 96),Z484,Z484⟩,⟨Z1382,(R (R (R Z5548 u90 90) u100 100) u120 120),Z1382,Z1382⟩,⟨Z2343,Z6519,Z2343,Z2343⟩,⟨(R u63 Z3239 63),(R Z7248 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z709,(R (R Z4911 u76 76) u100 100),Z709,Z709⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5736 u32 32) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2504,(R Z6754 u82 82),Z2504,Z2504⟩,⟨Z3493,Z7635,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R (R Z7798 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z978,(R Z5150 u100 100),Z978,Z978⟩,⟨Z2010,(R Z5860 u120 120),Z2010,Z2010⟩,⟨(R Z2880 u52 52),Z6985,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u79 Z331 79),Z4312,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1198 24),(R (R Z5373 u100 100) u102 102),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2143,(R Z6211 u82 82),Z2143,Z2143⟩,⟨(R Z3120 u108 108),Z7144,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4813 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1410,(R (R Z5581 u90 90) u120 120),Z1410,Z1410⟩,⟨Z2360,(R (R Z6611 u44 44) u108 108),Z2360,Z2360⟩,⟨(R u63 Z3265 63),(R Z7289 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1773,(R (R (R Z5758 u100 100) u102 102) u120 120),Z1773,Z1773⟩,⟨(R (R u113 Z2540 113) u114 114),Z6806,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3560,Z7659,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z179,Z3829,(R (R Z7836 u44 44) u108 108),Z179⟩,⟨Z1057,(R Z5180 u120 120),Z1057,Z1057⟩,⟨Z2035,Z6032,Z2035,Z2035⟩,⟨Z2965,Z7020,Z2965,Z2965⟩⟩,⟨⟨Z383,(R (R Z4524 u32 32) u96 96),Z383,Z383⟩,⟨Z1290,Z5393,Z1290,Z1290⟩,⟨Z2181,Z6300,Z2181,Z2181⟩,⟨Z3194,Z7172,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4855 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1482,(R (R (R Z5660 u32 32) u96 96) u120 120),Z1482,Z1482⟩,⟨Z2380,(R (R Z6675 u44 44) u108 108),Z2380,Z2380⟩,⟨Z3326,(R (R Z7481 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5789 u102 102),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u113 Z2634 113),Z6838,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3633,Z7683,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,Z7728,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5051 u76 76) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1927,(R Z5810 u102 102),Z1927,Z1927⟩,⟨(R u113 Z2744 113),Z6888,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1090 24),(R (R Z5267 u32 32) u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6111,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨Z3018,Z7096,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),(R Z4733 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1311,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1311,Z1311⟩,⟨Z2300,Z6448,Z2300,Z2300⟩,⟨Z3221,(R Z7229 u82 82),Z3221,Z3221⟩⟩,⟨⟨Z692,(R Z4886 u120 120),Z692,Z692⟩,⟨Z1536,(R (R (R Z5723 u32 32) u96 96) u102 102),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6738,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3452,(R (R Z7607 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R (R Z7761 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z951,(R Z5118 u102 102),Z951,Z951⟩,⟨Z1943,(R Z5836 u120 120),Z1943,Z1943⟩,⟨(R (R Z2804 u102 102) u114 114),Z6944,(R (R Z2804 u102 102) u114 114),(R (R Z2804 u102 102) u114 114)⟩⟩,⟨⟨Z285,Z4128,Z285,Z285⟩,⟨(R (R Z1128 u82 82) u88 88),Z5344,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2119,Z6168,Z2119,Z2119⟩,⟨(R Z3093 u52 52),Z7121,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4773 u32 32) u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1390 u95 95),(R (R Z5555 u90 90) u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2348,Z6547,Z2348,Z2348⟩,⟨(R u127 Z3248 127),(R Z7256 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z713,(R Z4917 u76 76),Z713,Z713⟩,⟨Z1712,(R (R Z5743 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u49 Z2511 49),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3500,Z7641,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R (R Z7810 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u24 Z987 24),(R Z5160 u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2019,Z5864,Z2019,Z2019⟩,⟨(R u49 Z2930 49),Z6994,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4380 u32 32) u90 90) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1235,(R Z5377 u100 100),Z1235,Z1235⟩,⟨Z2153,(R Z6219 u82 82),Z2153,Z2153⟩,⟨(R u63 Z3140 63),(R (R Z7153 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z573,(R Z4818 u90 90),Z573,Z573⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z5605 u32 32) u96 96) u120 120),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2364,Z6624,Z2364,Z2364⟩,⟨(R u63 Z3270 63),(R (R Z7338 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4973 u76 76) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1789,(R Z5764 u100 100),Z1789,Z1789⟩,⟨(R u49 Z2549 49),(R (R Z6813 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3574,Z7666,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3845,(R (R Z7848 u44 44) u108 108),(R (R Z193 u76 76) u100 100)⟩,⟨(R u87 Z1065 87),Z5189,(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2039,Z6052,Z2039,Z2039⟩,⟨Z2981,Z7032,Z2981,Z2981⟩⟩,⟨⟨Z394,(R (R Z4538 u32 32) u96 96),Z394,Z394⟩,⟨Z1294,Z5399,Z1294,Z1294⟩,⟨(R Z2185 u108 108),Z6327,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3198,(R Z7190 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4859 u100 100) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1494 u95 95),(R Z5665 u100 100),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2387,(R (R Z6685 u44 44) u108 108),Z2387,Z2387⟩,⟨Z3372,Z7571,Z3372,Z3372⟩⟩,⟨⟨Z758,(R (R (R Z5012 u76 76) u100 100) u102 102),Z758,Z758⟩,⟨Z1873,(R (R Z5793 u102 102) u120 120),Z1873,Z1873⟩,⟨(R (R u116 (R (R Z2694 u100 100) u114 114) 116) u120 120),Z6848,(R (R u116 (R (R Z2694 u100 100) u114 114) 116) u120 120),(R (R u116 (R (R Z2694 u100 100) u114 114) 116) u120 120)⟩,⟨Z3641,Z7690,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R (R Z7700 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R u15 Z765 15),(R (R Z5024 u76 76) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1896,(R Z5798 u102 102),Z1896,Z1896⟩,⟨Z2700,Z6859,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z206 1),Z3858,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1079 24),(R (R Z5236 u32 32) u96 96),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2044,Z6071,Z2044,Z2044⟩,⟨Z2990,(R Z7042 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4552 u32 32) u96 96),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1299,Z5408,Z1299,Z1299⟩,⟨(R Z2212 u44 44),Z6403,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3210,(R Z7215 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z659 79),(R Z4868 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1500,(R (R (R Z5712 u32 32) u96 96) u100 100),Z1500,Z1500⟩,⟨Z2397,Z6719,Z2397,Z2397⟩,⟨Z3412,Z7578,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3697,(R (R Z7743 u44 44) u108 108),Z35⟩,⟨Z888,(R Z5078 u100 100),Z888,Z888⟩,⟨Z1932,Z5817,Z1932,Z1932⟩,⟨Z2765,Z6899,Z2765,Z2765⟩⟩,⟨⟨Z262,Z3885,Z262,Z262⟩,⟨Z1095,(R Z5327 u90 90),Z1095,Z1095⟩,⟨Z2084,Z6132,Z2084,Z2084⟩,⟨(R u63 Z3037 63),Z7105,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,(R Z4744 u76 76),Z459,Z459⟩,⟨Z1364,(R (R (R (R Z5539 u32 32) u90 90) u96 96) u120 120),Z1364,Z1364⟩,⟨Z2328,Z6500,Z2328,Z2328⟩,⟨Z3226,(R Z7236 u82 82),Z3226,Z3226⟩⟩,⟨⟨Z702,Z4893,Z702,Z702⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R (R Z5729 u32 32) u96 96) u120 120),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2478,Z6746,Z2478,Z2478⟩,⟨Z3460,Z7617,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3741,Z7769,(R Z87 u82 82)⟩,⟨Z963,(R (R Z5141 u32 32) u96 96),Z963,Z963⟩,⟨Z1978,Z5846,Z1978,Z1978⟩,⟨(R u127 Z2846 127),Z6973,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4272 u32 32) u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R Z5365 u32 32) u96 96),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2131,(R Z6191 u82 82),Z2131,Z2131⟩,⟨(R u116 Z3099 116),Z7129,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4788 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1397,(R (R Z5563 u90 90) u120 120),Z1397,Z1397⟩,⟨Z2353,Z6568,Z2353,Z2353⟩,⟨(R u127 Z3254 127),(R (R (R Z7273 u44 44) u82 82) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z718,(R (R (R Z4941 u32 32) u76 76) u96 96),Z718,Z718⟩,⟨Z1736,(R (R (R Z5750 u32 32) u96 96) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2531 113),(R (R Z6774 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3521,Z7646,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3771,(R (R Z7825 u44 44) u108 108),Z141⟩,⟨(R (R Z1017 u82 82) u88 88),Z5168,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2028,Z5999,Z2028,Z2028⟩,⟨(R u113 Z2947 113),(R (R Z7004 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u24 Z359 24),(R (R (R Z4514 u32 32) u96 96) u100 100),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1274,(R Z5384 u102 102),Z1274,Z1274⟩,⟨Z2168,Z6255,Z2168,Z2168⟩,⟨(R u127 Z3162 127),Z7159,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4828 u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1470,(R Z5623 u102 102),Z1470,Z1470⟩,⟨Z2369,Z6639,Z2369,Z2369⟩,⟨(R (R Z3316 u96 96) u120 120),Z7437,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4982 u76 76) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1814 u100 100),(R Z5773 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2610 49),Z6821,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3591,Z7672,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,Z7710,(R u65 Z21 65)⟩,⟨(R u79 Z793 79),(R Z5031 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1918 u102 102),(R Z5803 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2727 113),Z6867,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3866,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1083,(R (R Z5260 u32 32) u96 96),Z1083,Z1083⟩,⟨Z2048,(R (R Z6083 u44 44) u108 108),Z2048,Z2048⟩,⟨Z2997,(R (R (R Z7048 u44 44) u82 82) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z415 1),(R Z4596 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1303,(R (R Z5511 u90 90) u100 100),Z1303,Z1303⟩,⟨Z2235,Z6416,Z2235,Z2235⟩,⟨Z3214,(R Z7219 u82 82),Z3214,Z3214⟩⟩,⟨⟨Z676,(R (R Z4873 u102 102) u120 120),Z676,Z676⟩,⟨Z1510,(R (R (R Z5716 u32 32) u96 96) u100 100),Z1510,Z1510⟩,⟨Z2401,(R (R Z6726 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3432,Z7587,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3704,Z7750,(R u1 Z40 1)⟩,⟨Z926,(R (R (R Z5104 u32 32) u90 90) u96 96),Z926,Z926⟩,⟨Z1936,Z5824,Z1936,Z1936⟩,⟨Z2773,(R Z6910 u82 82),Z2773,Z2773⟩⟩,⟨⟨Z271,Z4022,Z271,Z271⟩,⟨Z1112,(R Z5333 u90 90),Z1112,Z1112⟩,⟨Z2108,Z6140,Z2108,Z2108⟩,⟨(R u127 Z3051 127),Z7110,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z475,(R Z4749 u76 76),Z475,Z475⟩,⟨Z1371,(R (R Z5543 u90 90) u100 100),Z1371,Z1371⟩,⟨Z2339,Z6512,Z2339,Z2339⟩,⟨(R u63 Z3233 63),(R Z7244 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z706,(R Z4905 u76 76),Z706,Z706⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5733 u32 32) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2501 u108 108),(R Z6751 u82 82),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3488,(R (R Z7626 u44 44) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3747,(R (R Z7787 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z972,(R (R (R Z5145 u32 32) u96 96) u120 120),Z972,Z972⟩,⟨Z2006,Z5856,Z2006,Z2006⟩,⟨(R u127 (R u87 Z2852 87) 127),Z6981,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨Z300,Z4286,Z300,Z300⟩,⟨(R (R u87 Z1181 87) u95 95),(R (R (R Z5370 u32 32) u96 96) u120 120),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2136,(R Z6203 u82 82),Z2136,Z2136⟩,⟨Z3110,Z7135,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z550 79),Z4795,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1404,(R (R Z5569 u90 90) u120 120),Z1404,Z1404⟩,⟨Z2357,Z6603,Z2357,Z2357⟩,⟨(R u127 Z3260 127),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z722,(R Z4945 u76 76),Z722,Z722⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5755 u100 100) u102 102),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u113 Z2536 113),(R (R Z6788 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3546,Z7651,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z161,Z3814,Z7832,Z161⟩,⟨(R u87 Z1051 87),Z5177,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2032,(R (R Z6012 u44 44) u108 108),Z2032,Z2032⟩,⟨(R u113 Z2956 113),Z7014,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u24 Z372 24),(R (R (R Z4518 u32 32) u96 96) u102 102),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1285 u90 90),(R Z5389 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2172,Z6272,Z2172,Z2172⟩,⟨(R u127 Z3166 127),(R (R Z7166 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,(R (R (R Z4849 u32 32) u96 96) u100 100),Z618,Z618⟩,⟨Z1479,(R (R Z5656 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2375,Z6667,Z2375,Z2375⟩,⟨Z3321,Z7454,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z5003 u32 32) u76 76) u96 96) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1822,(R Z5779 u100 100),Z1822,Z1822⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6831,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3613,(R (R Z7678 u44 44) u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R (R Z7723 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5039 u76 76) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1923,(R Z5807 u102 102),Z1923,Z1923⟩,⟨(R u113 Z2738 113),(R (R Z6877 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1087 24),(R (R Z5264 u32 32) u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2065,(R Z6103 u82 82),Z2065,Z2065⟩,⟨(R (R Z3015 u90 90) u114 114),(R (R Z7063 u44 44) u108 108),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z440 65),Z4694,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1307,(R Z5525 u90 90),Z1307,Z1307⟩,⟨(R Z2240 u108 108),(R (R Z6431 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3218,(R Z7226 u82 82),Z3218,Z3218⟩⟩,⟨⟨Z689,Z4881,Z689,Z689⟩,⟨Z1520,(R (R (R Z5720 u32 32) u96 96) u102 102),Z1520,Z1520⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6735,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3439,(R (R Z7600 u44 44) u108 108),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,Z7755,(R u1 Z44 1)⟩,⟨(R u87 Z948 87),(R Z5111 u90 90),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1940,Z5828,Z1940,Z1940⟩,⟨(R (R (R Z2800 u102 102) u114 114) u120 120),Z6935,(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R (R Z2800 u102 102) u114 114) u120 120)⟩⟩,⟨⟨Z276,(R Z4060 u76 76),Z276,Z276⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5337 u90 90) u120 120),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2113,(R (R Z6151 u44 44) u108 108),Z2113,Z2113⟩,⟨(R u127 Z3062 127),Z7114,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z492,Z4761,Z492,Z492⟩,⟨Z1387,(R (R Z5551 u90 90) u102 102),Z1387,Z1387⟩,⟨Z2344,Z6539,Z2344,Z2344⟩,⟨(R u63 Z3241 63),(R Z7250 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z710,(R (R Z4912 u76 76) u102 102),Z710,Z710⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5737 u32 32) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2505 u108 108),(R Z6755 u82 82),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3495,Z7636,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,Z7799,(R u65 Z117 65)⟩,⟨(R u24 Z981 24),(R Z5157 u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2013,(R Z5861 u120 120),Z2013,Z2013⟩,⟨Z2912,(R (R Z6987 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R (R (R Z4377 u32 32) u90 90) u96 96),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨(R u24 Z1201 24),(R Z5374 u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2144,(R Z6212 u82 82),Z2144,Z2144⟩,⟨Z3124,(R (R Z7147 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4815 u32 32) u90 90) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1414,(R (R (R Z5598 u32 32) u96 96) u100 100),Z1414,Z1414⟩,⟨Z2361,(R (R Z6612 u44 44) u108 108),Z2361,Z2361⟩,⟨(R u63 Z3266 63),(R Z7292 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1785,(R (R Z5759 u100 100) u102 102),Z1785,Z1785⟩,⟨(R u49 Z2546 49),Z6807,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3564,(R (R Z7662 u44 44) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3830,Z7839,(R (R Z189 u76 76) u100 100)⟩,⟨Z1058,Z5182,Z1058,Z1058⟩,⟨Z2036,(R Z6035 u82 82),Z2036,Z2036⟩,⟨Z2977,(R (R Z7027 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨Z386,(R (R Z4528 u32 32) u96 96),Z386,Z386⟩,⟨Z1291,(R Z5394 u120 120),Z1291,Z1291⟩,⟨Z2182,Z6311,Z2182,Z2182⟩,⟨Z3195,(R Z7181 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z643,(R (R (R Z4856 u32 32) u96 96) u120 120),Z643,Z643⟩,⟨Z1490,(R (R Z5661 u32 32) u96 96),Z1490,Z1490⟩,⟨Z2381,(R (R Z6676 u44 44) u108 108),Z2381,Z2381⟩,⟨Z3327,Z7567,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5790 u102 102),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u113 Z2635 113),Z6841,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3635,Z7684,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3684,Z7729,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5062 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1928,(R (R Z5811 u102 102) u120 120),Z1928,Z1928⟩,⟨(R u113 Z2745 113),Z6891,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z244,Z3880,Z244,Z244⟩,⟨(R u24 Z1091 24),(R (R Z5282 u102 102) u120 120),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R (R Z2080 u102 102) u120 120),Z6119,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u63 Z3019 63),Z7097,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4735 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1341,Z1341⟩,⟨Z2318,Z6452,Z2318,Z2318⟩,⟨Z3222,(R Z7230 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z694,Z4889,Z694,Z694⟩,⟨Z1546,(R (R (R Z5724 u32 32) u96 96) u102 102),Z1546,Z1546⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6739,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3454,Z7610,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R (R Z7762 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z952,(R (R Z5127 u32 32) u96 96),Z952,Z952⟩,⟨Z1944,Z5838,Z1944,Z1944⟩,⟨(R (R (R Z2805 u102 102) u114 114) u120 120),Z6964,(R (R (R Z2805 u102 102) u114 114) u120 120),(R (R (R Z2805 u102 102) u114 114) u120 120)⟩⟩,⟨⟨Z287,(R (R Z4148 u32 32) u96 96),Z287,Z287⟩,⟨(R u87 Z1167 87),Z5346,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2121,(R Z6175 u82 82),Z2121,Z2121⟩,⟨(R Z3094 u44 44),(R (R Z7123 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4775 u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1392 u95 95),(R (R (R Z5556 u90 90) u102 102) u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2349,(R (R Z6551 u44 44) u108 108),Z2349,Z2349⟩,⟨(R u127 Z3249 127),(R Z7258 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z714,(R (R Z4918 u76 76) u120 120),Z714,Z714⟩,⟨Z1723,(R (R Z5745 u32 32) u96 96),Z1723,Z1723⟩,⟨(R u49 Z2514 49),(R Z6760 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3505,Z7642,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,Z7813,(R u65 Z128 65)⟩,⟨Z1004,(R Z5161 u102 102),Z1004,Z1004⟩,⟨Z2022,Z5865,Z2022,Z2022⟩,⟨(R u49 Z2932 49),(R (R Z6996 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R (R Z4426 u32 32) u96 96),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1236,(R Z5378 u100 100),Z1236,Z1236⟩,⟨Z2154,(R Z6228 u82 82),Z2154,Z2154⟩,⟨(R u127 Z3151 127),Z7154,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z579,(R Z4819 u90 90),Z579,Z579⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5606 u32 32) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2365,Z6628,Z2365,Z2365⟩,⟨(R u63 Z3272 63),Z7361,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4975 u76 76) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1791,(R (R Z5765 u100 100) u120 120),Z1791,Z1791⟩,⟨(R u49 Z2550 49),Z6816,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3575,Z7667,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z194,Z3847,Z194,Z194⟩,⟨Z1074,(R (R Z5197 u32 32) u96 96),Z1074,Z1074⟩,⟨Z2040,Z6060,Z2040,Z2040⟩,⟨Z2984,Z7036,Z2984,Z2984⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4540 u32 32) u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1295,Z5402,Z1295,Z1295⟩,⟨(R Z2186 u108 108),Z6328,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3200,(R Z7191 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z648 79),(R Z4861 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1495 u95 95),(R (R (R (R Z5708 u32 32) u96 96) u100 100) u102 102),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2390,(R (R Z6687 u44 44) u108 108),Z2390,Z2390⟩,⟨Z3375,(R (R Z7573 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5014 u76 76) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1879,(R Z5794 u102 102),Z1879,Z1879⟩,⟨(R (R u116 (R Z2695 u114 114) 116) u120 120),(R (R Z6851 u44 44) u108 108),(R (R u116 (R Z2695 u114 114) 116) u120 120),(R (R u116 (R Z2695 u114 114) 116) u120 120)⟩,⟨Z3642,(R (R Z7692 u44 44) u108 108),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29622 ok29622)
