import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s32060 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162451) (lf 828743699860488212) (lf 57349)) (node (lf 1035927981531652258) (lf 1080943082922639376) (lf 1098989367538286666) (lf 1035927981531652258)) (node (lf 50033081294923) (lf 112163608428584) (lf 50033081294923) (lf 50033081294923)) (node (lf 7718199347) (lf 909832138022010900) (lf 7718199347) (lf 7718199347))) (node (node (lf 79174032212100) (lf 3539327) (lf 828752495416639524) (lf 79174032212100)) (node (lf 63225878454323) (lf 113254932512792) (lf 63225878454323) (lf 63225878454323)) (node (lf 7852466197) (lf 138551887888428) (lf 7852466197) (lf 7852466197)) (node (lf 141303956283577) (lf 972882534818578482) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10403094675) (lf 119859854393384) (lf 972868785957175334) (lf 10403094675)) (node (lf 101717107859607) (lf 95660598951964) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892581) (lf 9298023804341949300790) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 1098993765584724050) (lf 8658067569) (lf 8658067569))) (node (node (lf 778273) (lf 981891934036115520) (lf 1062950674377506872) (lf 778273)) (node (lf 68723570860061) (lf 1080976068271767580) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906726091) (lf 1117012567778066522) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 909801896486076424) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335431) (lf 3514795) (lf 891794094777991188) (lf 1335431)) (node (lf 32438747504683) (lf 8043591143241168617488) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478159274122) (lf 1135020364117164072) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121131061) (lf 105014366863396) (lf 8121131061) (lf 8121131061))) (node (node (lf 1663115) (lf 13086457880) (lf 945846087204765732) (lf 1663115)) (node (lf 8929043885775664726162) (lf 1116991671687872536) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108004270019068102) (lf 1117012562409111596) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16980599019) (lf 108864469516348) (lf 16980599019) (lf 16980599019))) (node (node (lf 12080816274) (lf 136350381572140) (lf 1062942977796046890) (lf 12080816274)) (node (lf 66524816023607) (lf 102258474057756) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876069) (lf 9298023806540972556346) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 6789068426640514777096) (lf 3187075) (lf 3187075))) (node (node (lf 1564827) (lf 136352865214584) (lf 1098979471933636664) (lf 1564827)) (node (lf 516155) (lf 98959536521256) (lf 516155) (lf 516155)) (node (lf 110016824881924623630630956) (lf 9298276019115222040654) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3440943) (lf 8707773004689676255240) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10000343173) (lf 3309933) (lf 945837292588253204) (lf 10000343173)) (node (lf 59926403964965) (lf 9298275985030361579536) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532684431) (lf 837768490630152236) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023543) (lf 860285396503117862) (lf 2023543) (lf 2023543))) (node (node (lf 5301739535) (lf 10939072540) (lf 9003074047650059616292) (lf 5301739535)) (node (lf 64325524332597) (lf 981890277923356696) (lf 64325524332597) (lf 64325524332597)) (node (lf 50033349713947) (lf 900825490670485556) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020088513050675347516) (lf 12818645060) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 31337759285257) (lf 837768497676632116) (lf 1098971775352242218) (lf 31337759285257)) (node (lf 136902151184567) (lf 963869282075574300) (lf 136902151184567) (lf 136902151184567)) (node (lf 7449944167) (lf 7600977398250670227520) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 738665112659066888) (lf 3375377) (lf 3375377))) (node (node (lf 319523) (lf 1135024764781297750) (lf 1062964968028782652) (lf 319523)) (node (lf 565315) (lf 1080959575597105192) (lf 565315) (lf 565315)) (node (lf 1957999) (lf 134153237332063) (lf 1957999) (lf 1957999)) (node (lf 3473723) (lf 738671707312914452) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 7969741127546529169444) (lf 13355835527)) (node (lf 96218744414351) (lf 100059182333976) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107619411) (lf 981886979388424236) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 93464864260138) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 113262784528412) (lf 891803990382575654) (lf 1187857)) (node (lf 134702591025301) (lf 1135019264605519896) (lf 134702591025301) (lf 134702591025301)) (node (lf 2072781) (lf 9298086853637220974644) (lf 2072781) (lf 2072781)) (node (lf 974959) (lf 945866978798223434) (lf 974959) (lf 974959))) (node (node (lf 12550627475) (lf 864793393975787578) (lf 9002902918560800620594) (lf 12550627475)) (node (lf 138001260109979) (lf 927847081589604380) (lf 138001260109979) (lf 138001260109979)) (node (lf 13282196226605860044900) (lf 927853686846767180) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391773) (lf 765686710423339016) (lf 3391773) (lf 3391773))) (node (node (lf 98967120789636) (lf 963849490866044944) (lf 972892974139195460) (lf 98967120789636)) (node (lf 127008023060679) (lf 1116992771199516712) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974385) (lf 74773770788872) (lf 1974385) (lf 1974385)) (node (lf 3293509) (lf 765693304540315668) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548869) (lf 3391829) (lf 7969822183543728963604) (lf 548869)) (node (lf 31338833174565) (lf 109960826814480) (lf 1098993765584797778) (lf 31338833174565)) (node (lf 99739700883462732043010058) (lf 136352864600104) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16443662515) (lf 972858889748545556) (lf 16443662515) (lf 16443662515))) (node (node (lf 109960827576454) (lf 107212047712272) (lf 7969822192339821985828) (lf 109960827576454)) (node (lf 63225878437907) (lf 136347495268376) (lf 63225878437907) (lf 63225878437907)) (node (lf 47834326425623) (lf 1117004865827602476) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315284664) (lf 1098983324385181746) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161207443) (lf 98966985670700) (lf 9003074048749571244070) (lf 14161207443)) (node (lf 135801968418967) (lf 105557411561500) (lf 135801968418967) (lf 135801968418967)) (node (lf 1876131) (lf 1080973873946427446) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 1098997064119550015) (lf 8657969217) (lf 8657969217))) (node (node (lf 778267) (lf 1135012670153392192) (lf 8707755016679445807160) (lf 778267)) (node (lf 35738221912093) (lf 981897974504865820) (lf 35738221912093) (lf 35738221912093)) (node (lf 16846250187) (lf 1135043458961997944) (lf 16846250187) (lf 16846250187)) (node (lf 3326247) (lf 1062924286098374664) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3309923) (lf 81370840334356) (lf 1597579)) (node (lf 58827831861259) (lf 900822189719633936) (lf 58827831861259) (lf 58827831861259)) (node (lf 59928551710789) (lf 1135024762163740712) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905641320629) (lf 909832139095752740) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13624369291) (lf 107214866432024) (lf 1098968476817063972) (lf 13624369291)) (node (lf 33538930286643) (lf 109963377033240) (lf 33538930286643) (lf 33538930286643)) (node (lf 1108003719927611542) (lf 1135043453861691436) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16846315707) (lf 129755190755388) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237015) (lf 138546787147820) (lf 93465468239914) (lf 1237015)) (node (lf 35737953542185) (lf 113254932512796) (lf 35737953542185) (lf 35737953542185)) (node (lf 7047258149) (lf 1135017069743407162) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 7748299118475156291592) (lf 3318163) (lf 3318163))) (node (node (lf 855771900466610318) (lf 963882483530252364) (lf 118753161936956) (lf 855771900466610318)) (node (lf 1564859) (lf 13422133288) (lf 1564859) (lf 1564859)) (node (lf 110016824881924623227781164) (lf 9150666042126304673878) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3195187) (lf 8707809033486695284744) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11074183301) (lf 3441009) (lf 8707836061681529323540) (lf 11074183301)) (node (lf 1351139265865949220) (lf 100059182235672) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 130855776862350) (lf 1080962874132037676) (lf 130855776862350) (lf 130855776862350)) (node (lf 7986798647) (lf 91265841004582) (lf 7986798647) (lf 7986798647))) (node (node (lf 5301985295) (lf 107214061027356) (lf 765703203097755686) (lf 5301985295)) (node (lf 33538661720085) (lf 112163608428568) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825607806998102042) (lf 9298023803242437673012) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599021) (lf 134153237332036) (lf 16980599021) (lf 16980599021))) (node (node (lf 84628054144109948558278664) (lf 1135006073083625524) (lf 9002839868166017318962) (lf 84628054144109948558278664)) (node (lf 1116998273120780468) (lf 1135006070465789980) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7986798631) (lf 7896134310629814681664) (lf 7986798631) (lf 7986798631)) (node (lf 3490065) (lf 6789149491433807593480) (lf 3490065) (lf 3490065))) (node (node (lf 1368227) (lf 1135026963804553306) (lf 129749620686908) (lf 1368227)) (node (lf 1630403) (lf 864790088797028392) (lf 1630403) (lf 1630403)) (node (lf 7449960527) (lf 860285394489851912) (lf 7449960527) (lf 7449960527)) (node (lf 3309885) (lf 8707601874500905631764) (lf 3309885) (lf 3309885)))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 765702100633337892) (lf 7305658333200028598407)) (node (lf 16174817455) (lf 112155286634520) (lf 16174817455) (lf 16174817455)) (node (lf 981902380672499858) (lf 927847081589604396) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306077753) (lf 972882534281707562) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1187983) (lf 119859854393372) (lf 1098969576328626214) (lf 1187983)) (node (lf 1098979476296319124) (lf 1135020364117164056) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 778319) (lf 9150566944242804670516) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 111057654505546) (lf 2105595) (lf 2105595))) (node (node (lf 14698373275) (lf 963877535123947578) (lf 101159633649720) (lf 14698373275)) (node (lf 1126004372998078618) (lf 1116998268757737500) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13282196226605860044840) (lf 1117004871196672076) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3359007) (lf 801715505026449416) (lf 3359007) (lf 3359007))) (node (node (lf 1368103) (lf 79167521783824) (lf 118754235842628) (lf 1368103)) (node (lf 8486466157489772093634) (lf 918836583665713192) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584194665) (lf 860277698713649172) (lf 7584194665) (lf 7584194665)) (node (lf 3227975) (lf 8707628896098669903892) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 81368424349716) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 1080943082922672144) (lf 1099008059235991656) (lf 57728185999399)) (node (lf 120410416455883) (lf 981896874993221672) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846315699) (lf 1062930883168428052) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033287691) (lf 109962102702096) (lf 90164517371940) (lf 5033287691)) (node (lf 92487031319405306755432466) (lf 819754091852234776) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 119311441748167) (lf 1080977167783411756) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410180837560) (lf 909832140437930040) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1220629) (lf 105564055535660) (lf 828755794488393770) (lf 1220629)) (node (lf 9076653869361651826838) (lf 117653515862044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892515) (lf 9298122883533751631926) (lf 1892515) (lf 1892515)) (node (lf 17249050817) (lf 134153237332072) (lf 17249050817) (lf 17249050817))) (node (node (lf 778255) (lf 113263120769102) (lf 7969939296925250109496) (lf 778255)) (node (lf 68723570810925) (lf 981902372551442460) (lf 68723570810925) (lf 68723570810925)) (node (lf 1941613) (lf 8043744298613848326220) (lf 1941613) (lf 1941613)) (node (lf 3162411) (lf 945830694041976840) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3228009) (lf 891794097059708948) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 1080973871396290576) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1679563) (lf 1117024657037197352) (lf 1679563) (lf 1679563)) (node (lf 136905641205941) (lf 972882533879054372) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9664807044) (lf 112163272884248) (lf 9002920925262728740900) (lf 9664807044)) (node (lf 33538661834789) (lf 1116992771199516696) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526426882073) (lf 9150395804158429397038) (lf 66526426882073) (lf 66526426882073)) (node (lf 9298289549712696230074) (lf 108864469516356) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159251) (lf 864786796906020910) (lf 8707755008982864412714) (lf 12282159251)) (node (lf 66524279119913) (lf 136347495268380) (lf 66524279119913) (lf 66524279119913)) (node (lf 7852564549) (lf 9298276008120105762874) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 6125057697579801018376) (lf 3211529) (lf 3211529))) (node (node (lf 2214797329) (lf 963883583041880142) (lf 909835981346619452) (lf 2214797329)) (node (lf 11806208975238779568160) (lf 119852807585832) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 132507057823949) (lf 105015306608690) (lf 132507057823949) (lf 132507057823949)) (node (lf 3326259) (lf 1062924286098735112) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2617319431) (lf 3178869) (lf 9003074038853966594068) (lf 2617319431)) (node (lf 11142328850567594852390) (lf 113254932381720) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7583948817) (lf 864791188308672556) (lf 7583948817) (lf 7583948817)) (node (lf 16712130775) (lf 105014501376038) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745239183) (lf 102265520603164) (lf 801731997700866086) (lf 11745239183)) (node (lf 101716973740197) (lf 131954818023448) (lf 101716973740197) (lf 101716973740197)) (node (lf 16846119115) (lf 981894682009878580) (lf 16846119115) (lf 16846119115)) (node (lf 16980549869) (lf 945864786217418822) (lf 16980549869) (lf 16980549869))) (node (node (lf 84628054252200188107194376) (lf 109964250497078) (lf 1098976173398392882) (lf 84628054252200188107194376)) (node (lf 1531963) (lf 109963645501468) (lf 1531963) (lf 1531963)) (node (lf 16577781959) (lf 8043744292016778559552) (lf 16577781959) (lf 16577781959)) (node (lf 3293461) (lf 7969741112153366380552) (lf 3293461) (lf 3293461))) (node (node (lf 29140078370853) (lf 1135039060579942512) (lf 108858631045188) (lf 29140078370853)) (node (lf 1630279) (lf 981883680853491752) (lf 1630279) (lf 1630279)) (node (lf 16175194319) (lf 74773166587912) (lf 16175194319) (lf 16175194319)) (node (lf 3440961) (lf 747678906030800916) (lf 3440961) (lf 3440961)))) (node (node (node (lf 22541666164743) (lf 3441021) (lf 7969759141945038684196) (lf 22541666164743)) (node (lf 16107700398) (lf 131948911853592) (lf 16107700398) (lf 16107700398)) (node (lf 5973368901) (lf 1116998268757737516) (lf 5973368901) (lf 5973368901)) (node (lf 113643749955258445950812216) (lf 1098971775352168490) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10805715081) (lf 138551552344092) (lf 1062940778772856870) (lf 10805715081)) (node (lf 31339772796967) (lf 1135024762163740696) (lf 31339772796967) (lf 31339772796967)) (node (lf 843877) (lf 9298276004821570879540) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 1098989367538212938) (lf 2056439) (lf 2056439))) (node (node (lf 1279039888305635348) (lf 1135014320964337722) (lf 101162049568824) (lf 1279039888305635348)) (node (lf 35738222026797) (lf 117661166649372) (lf 35738222026797) (lf 35738222026797)) (node (lf 8255283307) (lf 1080977173689270350) (lf 8255283307) (lf 8255283307)) (node (lf 3490079) (lf 7305739390291907379208) (lf 3490079) (lf 3490079))) (node (node (lf 30239724199943) (lf 918813493921284112) (lf 134148204068932) (lf 30239724199943)) (node (lf 8486466157489704943750) (lf 1116994970222805032) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194349) (lf 765693306889125908) (lf 16175194349) (lf 16175194349)) (node (lf 3195211) (lf 801722102096216084) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 972858889278554132) (lf 1335429)) (node (lf 57727112224777) (lf 900818891184701456) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634058124478226456770) (lf 963883575726948392) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8121131123) (lf 860280998322323492) (lf 8121131123) (lf 8121131123))) (node (node (lf 9814001136677396004875) (lf 1116999919636250640) (lf 90166933291044) (lf 9814001136677396004875)) (node (lf 133603213615283) (lf 927840484519739416) (lf 133603213615283) (lf 133603213615283)) (node (lf 119311441649815) (lf 1080981565829988396) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615675) (lf 1062954527768805432) (lf 8389615675) (lf 8389615675))) (node (node (lf 3557007381) (lf 112163272884268) (lf 93463052255274) (lf 3557007381)) (node (lf 31339772813337) (lf 138546786926620) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990851) (lf 7600923351756606799930) (lf 1990851) (lf 1990851)) (node (lf 2105585) (lf 6051198663690790535176) (lf 2105585) (lf 2105585))) (node (node (lf 1319055) (lf 119860190797914) (lf 972878681561825336) (lf 1319055)) (node (lf 95509714830349899919687724) (lf 1117012562409111580) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 68727060930605) (lf 8043744299713359953998) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391789) (lf 1098953083654275080) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483200005) (lf 3178861) (lf 909808495569223700) (lf 2483200005)) (node (lf 1053937981793255562) (lf 9150548910053085855760) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5302214727) (lf 109962840096812) (lf 5302214727) (lf 5302214727)) (node (lf 1135043461982863540) (lf 1062954526426628132) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 13691338884) (lf 117660831105048) (lf 972867686445547556) (lf 13691338884)) (node (lf 64324987412517) (lf 109964048203800) (lf 64324987412517) (lf 64324987412517)) (node (lf 136903762043081) (lf 6863008549512073887796) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727329366077) (lf 115461539381316) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429905047) (lf 1080959579020197934) (lf 9002956957358282653738) (lf 14429905047)) (node (lf 66524816023577) (lf 864790088797028380) (lf 66524816023577) (lf 66524816023577)) (node (lf 15906676901) (lf 981894682815184960) (lf 15906676901) (lf 15906676901)) (node (lf 3391755) (lf 738665110243147784) (lf 3391755) (lf 3391755))) (node (node (lf 1319057) (lf 1135020368882270286) (lf 111057654333500) (lf 1319057)) (node (lf 11806492703664705568800) (lf 810743593928343592) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1080994218402152652) (lf 108864469721158) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3506487) (lf 6272631656766815633428) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 747687702660694052) (lf 10134560903)) (node (lf 11745452175) (lf 138546786828312) (lf 11745452175) (lf 11745452175)) (node (lf 1513271052682756112) (lf 864793387331960876) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 16577781975) (lf 860285396771553322) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222791) (lf 13423370268) (lf 7969822193439333613606) (lf 11745222791)) (node (lf 134702322573477) (lf 963882476215304216) (lf 134702322573477) (lf 134702322573477)) (node (lf 138003407855771) (lf 7896125296833490157620) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056863) (lf 1062958376529264710) (lf 1056863) (lf 1056863))) (node (node (lf 6107144219) (lf 981891933365026870) (lf 972875381953036338) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 1116994970222805020) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528037642343) (lf 9298140903429819285568) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473689) (lf 6789167505832317108232) (lf 3473689) (lf 3473689))) (node (node (lf 88255274378863047984037892) (lf 810727101253746704) (lf 972888576092618820) (lf 88255274378863047984037892)) (node (lf 12027736550504384708614) (lf 864791188308672552) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911055) (lf 945830694914506760) (lf 16040911055) (lf 16040911055)) (node (lf 3178821) (lf 8707610881700160389140) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740061023700435124228) (lf 3383707) (lf 801730897652367396) (lf 9740061023700435124228)) (node (lf 16107700368) (lf 100059182366744) (lf 16107700368) (lf 16107700368)) (node (lf 5570600981) (lf 117661166649388) (lf 5570600981) (lf 5570600981)) (node (lf 136905775554777) (lf 97862910771250) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3422740499) (lf 102265520603176) (lf 8707773021182350671910) (lf 3422740499)) (node (lf 93696104730989123407757334) (lf 1117024657037197336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843843) (lf 9297996782744185028662) (lf 843843) (lf 843843)) (node (lf 2023615) (lf 1062964973599031378) (lf 2023615) (lf 2023615))) (node (node (lf 1279055281669775380) (lf 927847087293972544) (lf 909828284765208632) (lf 1279055281669775380)) (node (lf 33539064504349) (lf 138551887888412) (lf 33539064504349) (lf 33539064504349)) (node (lf 7181262891) (lf 1080981571735781462) (lf 7181262891) (lf 7181262891)) (node (lf 3227941) (lf 8707691939896383438856) (lf 3227941) (lf 3227941))) (node (node (lf 88859811120682653817520134) (lf 1116971880478375952) (lf 9003074066341757288518) (lf 88859811120682653817520134)) (node (lf 13490503816) (lf 927847081589604392) (lf 13490503816) (lf 13490503816)) (node (lf 7852679251) (lf 105013293121556) (lf 7852679251) (lf 7852679251)) (node (lf 3211601) (lf 801722104512135188) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 90117) (lf 3195219) (lf 7305739396888977145876) (lf 90117)) (node (lf 1035923583015338118) (lf 1116971880478474256) (lf 9003074068540780544074) (lf 1035923583015338118)) (node (lf 58829174317131) (lf 113263120072744) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577896691) (lf 909808494965243924) (lf 16577896691) (lf 16577896691))) (node (node (lf 900799099506311300) (lf 95668450910254) (lf 828752495953510436) (lf 900799099506311300)) (node (lf 32439284424723) (lf 117653515894808) (lf 32439284424723) (lf 32439284424723)) (node (lf 7852302357) (lf 927853678659469356) (lf 7852302357) (lf 7852302357)) (node (lf 136905641107641) (lf 105015306682418) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013707411) (lf 131952334995496) (lf 9002983976757023670310) (lf 12013707411)) (node (lf 135802102669479) (lf 98959536488476) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925349) (lf 918844287360794678) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 118754235899992) (lf 8658067521) (lf 8658067521))) (node (node (lf 221207) (lf 1080969474624847936) (lf 1098979471933341752) (lf 221207)) (node (lf 35738221977645) (lf 1117004865827602460) (lf 35738221977645) (lf 35738221977645)) (node (lf 15906726059) (lf 1135026966287581274) (lf 15906726059) (lf 15906726059)) (node (lf 3211559) (lf 945830694041911304) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597575) (lf 3162467) (lf 909808493555908628) (lf 1597575)) (node (lf 58827026571307) (lf 8855247882485865283600) (lf 58827026571307) (lf 58827026571307)) (node (lf 1679437) (lf 981902372551442472) (lf 1679437) (lf 1679437)) (node (lf 8389566517) (lf 90166329376804) (lf 8389566517) (lf 8389566517))) (node (node (lf 11476787339) (lf 10939105304) (lf 972867685371641892) (lf 11476787339)) (node (lf 8929061900174174208146) (lf 1135006070465789976) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 972895731106496662) (lf 1135026961187029036) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16980599003) (lf 115461539381308) (lf 16980599003) (lf 16980599003))) (node (node (lf 98966046916740) (lf 136352529055788) (lf 909820588183814186) (lf 98966046916740)) (node (lf 31339772715033) (lf 105557411594268) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315726437) (lf 918844287629230138) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 666607515668217864) (lf 3219847) (lf 3219847))) (node (node (lf 1237135) (lf 138551888207996) (lf 108856349327420) (lf 1237135)) (node (lf 516151) (lf 100059182366760) (lf 516151) (lf 516151)) (node (lf 110016382146554406048989228) (lf 8855419057754612645974) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3457327) (lf 9002920909869565952008) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 8707809040083765051412) (lf 11074084997)) (node (lf 59927477723179) (lf 2684583960) (lf 59927477723179) (lf 59927477723179)) (node (lf 130855776895174) (lf 864790088797028396) (lf 130855776895174) (lf 130855776895174)) (node (lf 8121147495) (lf 860288695038050342) (lf 8121147495) (lf 8121147495))) (node (node (lf 3154239499) (lf 13086556188) (lf 6789167522324991524902) (lf 3154239499)) (node (lf 31339638464533) (lf 1080969471201902616) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696389844703002698) (lf 7527136372163099492404) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14020102025498824900668) (lf 6980100164) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 48929945329673) (lf 109963242922036) (lf 9003074050948594499626) (lf 48929945329673)) (node (lf 136902151184565) (lf 981883680853491740) (lf 136902151184565) (lf 136902151184565)) (node (lf 7986815079) (lf 7896125303430559924288) (lf 7986815079) (lf 7986815079)) (node (lf 3408145) (lf 8707601867903835865096) (lf 3408145) (lf 3408145))) (node (node (lf 352291) (lf 1135024766928781398) (lf 1098993765584617532) (lf 352291)) (node (lf 581699) (lf 1116988373152940072) (lf 581699) (lf 581699)) (node (lf 7584211051) (lf 860268901815189512) (lf 7584211051) (lf 7584211051)) (node (lf 3506491) (lf 7453223277486374420500) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208417415) (lf 3506553) (lf 747687705076613156) (lf 11208417415)) (node (lf 131403384971407) (lf 102258474024984) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020456222074355730) (lf 1135009369000722476) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528440393833) (lf 891817740988891178) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1140973577) (lf 117658683621404) (lf 909818389160493094) (lf 1140973577)) (node (lf 134702322458773) (lf 963883575726948376) (lf 134702322458773) (lf 134702322458773)) (node (lf 16913219788) (lf 8043744285419708792884) (lf 16913219788) (lf 16913219788)) (node (lf 974943) (lf 972888583004946506) (lf 974943) (lf 974943))) (node (node (lf 14698111123) (lf 878307492936286266) (lf 9002920932959310135346) (lf 14698111123)) (node (lf 138001260044443) (lf 963875879145439260) (lf 138001260044443) (lf 138001260044443)) (node (lf 108807751488355205487820840) (lf 963882483865796684) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440925) (lf 8707628889501600137224) (lf 3440925) (lf 3440925))) (node (node (lf 125355399856260) (lf 981863889643962384) (lf 115455700910148) (lf 125355399856260)) (node (lf 118210990497927) (lf 1135007169977434152) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129856946281) (lf 1062954524547579912) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342661) (lf 765693305077186580) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 90119) (lf 3424597) (lf 828743702276407316) (lf 90119)) (node (lf 22542605918217) (lf 918813493921415184) (lf 9003074072938827055186) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 138551887888424) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577880275) (lf 105013293416468) (lf 16577880275) (lf 16577880275))) (node (node (lf 109960827576452) (lf 783715955024183312) (lf 828752498369429540) (lf 109960827576452)) (node (lf 92484965266054652776169490) (lf 138546786959384) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 103366625961301253300994070) (lf 1135019264605519916) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9445854497302812229816) (lf 105015708975160) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12013756563) (lf 100066497314860) (lf 801734196724121642) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 13422100508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925351) (lf 1117002670965456950) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 1098997064119607384) (lf 17249050873) (lf 17249050873))) (node (node (lf 188431) (lf 1135014321366990912) (lf 7969903268128231079992) (lf 188431)) (node (lf 68723839311917) (lf 1080977167783411740) (lf 68723839311917) (lf 68723839311917)) (node (lf 16846250155) (lf 8043708269816829296716) (lf 16846250155) (lf 16846250155)) (node (lf 3375401) (lf 1098953083654209544) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1335443) (lf 3342691) (lf 1062930883168206868) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 918844284810657808) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7315497029) (lf 1080983764853276712) (lf 7315497029) (lf 7315497029)) (node (lf 139104664576181) (lf 909817291058266148) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13624500363) (lf 107215269134360) (lf 8707755005684329529380) (lf 13624500363)) (node (lf 31339638579237) (lf 918834384642424856) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777753) (lf 6715425586424339398702) (lf 1777753) (lf 1777753)) (node (lf 16846250203) (lf 129749620613180) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691192343) (lf 810743601377476654) (lf 1062942977796112426) (lf 3691192343)) (node (lf 35737953542169) (lf 117653515894812) (lf 35737953542169) (lf 35737953542169)) (node (lf 7852630117) (lf 9298086856935755857978) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 666607518621007880) (lf 3326211) (lf 3326211))) (node (node (lf 2214830105) (lf 981896882039767116) (lf 6979878972) (lf 2214830105)) (node (lf 1564855) (lf 112155286667304) (lf 1564855) (lf 1564855)) (node (lf 139104396091627) (lf 9298239994716249522262) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227955) (lf 9002956938666584981512) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1105927) (lf 3482023) (lf 9002983966861419020308) (lf 1105927)) (node (lf 1433647) (lf 105557411463192) (lf 1433647) (lf 1433647)) (node (lf 1071970524325265550) (lf 1116991671687872556) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7986667575) (lf 909832139229970470) (lf 7986667575) (lf 7986667575))) (node (node (lf 81605370723237347941498886) (lf 107214463729692) (lf 8707628905994274553894) (lf 81605370723237347941498886)) (node (lf 64325524299813) (lf 113263120072728) (lf 64325524299813) (lf 64325524299813)) (node (lf 14698569931) (lf 918844287226576948) (lf 14698569931) (lf 14698569931)) (node (lf 141304224719085) (lf 134148203995204) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84628054252200188107210772) (lf 837769597188259894) (lf 97861098766386) (lf 84628054252200188107210772)) (node (lf 136351858475188) (lf 963870381587218460) (lf 136351858475188) (lf 136351858475188)) (node (lf 6912794663) (lf 8043708263219759530048) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 747672308961034248) (lf 3178773) (lf 3178773))) (node (node (lf 1400995) (lf 1135026965952036954) (lf 134148204068924) (lf 1400995)) (node (lf 1663171) (lf 109963242799144) (lf 1663171) (lf 1663171)) (node (lf 7449731119) (lf 860288693024784392) (lf 7449731119) (lf 7449731119)) (node (lf 3350935) (lf 9002749779680795328532) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3375485) (lf 765702101170208804) (lf 1122313)) (node (lf 16174669969) (lf 113254932480024) (lf 16174669969) (lf 16174669969)) (node (lf 1089988771729391762) (lf 963875879145439276) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66527500640313) (lf 105014769811498) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805715081) (lf 131952334995484) (lf 909818389160558630) (lf 10805715081)) (node (lf 1098977826827436180) (lf 981902372551442456) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2105561) (lf 9298140896832749518900) (lf 2105561) (lf 2105561)) (node (lf 2105591) (lf 1062960575552520266) (lf 2105591) (lf 2105591))) (node (node (lf 981886983751221386) (lf 981886984287633466) (lf 891813885987225656) (lf 981886983751221386)) (node (lf 1126004372998013082) (lf 1135012667535654940) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 13282196226605860028456) (lf 1135019269706186828) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3408159) (lf 9002812823478508863496) (lf 3408159) (lf 3408159))) (node (node (lf 30239724216359) (lf 79167790219280) (lf 1062968266563715140) (lf 30239724216359)) (node (lf 7896134315035445444742) (lf 927843783054671912) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8657969261) (lf 738671709124853780) (lf 8657969261) (lf 8657969261)) (node (lf 3293511) (lf 9002776801278559600660) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 891794094777925652) (lf 1106053)) (node (lf 57727112241161) (lf 1116971880478507024) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813212455051) (lf 1080976068271767592) (lf 113813212455051) (lf 113813212455051)) (node (lf 16309182643) (lf 1098983322371915796) (lf 16309182643) (lf 16309182643))) (node (node (lf 2885902347) (lf 109964250185744) (lf 891802890870947876) (lf 2885902347)) (node (lf 102816619602099) (lf 864790088797028376) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804250415315) (lf 1117005965339246636) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056315) (lf 945860937456959544) (lf 2056315) (lf 2056315))) (node (node (lf 29139004497941) (lf 107215269134380) (lf 7453313361573549899818) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 119852807553052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 9298276005921082507318) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 134148204068959) (lf 17249018097) (lf 17249018097))) (node (node (lf 86441664369572614215221262) (lf 113263121031246) (lf 945857083797553208) (lf 86441664369572614215221262)) (node (lf 68723570810909) (lf 1080981565829988380) (lf 68723570810909) (lf 68723570810909)) (node (lf 62129722712141) (lf 9150548943038434689100) (lf 62129722712141) (lf 62129722712141)) (node (lf 3244331) (lf 972852292208853000) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3309929) (lf 8707754996888236507156) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 1135017066924834832) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15906480331) (lf 1135039055815114792) (lf 15906480331) (lf 15906480331)) (node (lf 139104664461493) (lf 972867685841567780) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 112159850840196) (lf 113260637044760) (lf 945846088681275428) (lf 112159850840196)) (node (lf 33538661834773) (lf 1135007169977434136) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120901657) (lf 7084369475098456277038) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 108858027065412) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 878307492130979886) (lf 9002902914162754109482) (lf 14429642899)) (node (lf 66524279119897) (lf 138546786959388) (lf 66524279119897) (lf 66524279119897)) (node (lf 7852564517) (lf 918844288031883328) (lf 7852564517) (lf 7852564517)) (node (lf 3227913) (lf 6272631650169745866760) (lf 3227913) (lf 3227913))) (node (node (lf 4362346521) (lf 981897981551394894) (lf 108858631045180) (lf 4362346521)) (node (lf 11806492703664705601592) (lf 131948911886376) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 139104127590605) (lf 105015709261880) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359031) (lf 1098953083654569992) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3228021) (lf 6272640672762163413028) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 117653515763736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583932433) (lf 109963377033260) (lf 7583932433) (lf 7583932433)) (node (lf 16712130743) (lf 91266445205542) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892722831) (lf 105564055535644) (lf 9002812839971183280166) (lf 13892722831)) (node (lf 101716973740181) (lf 136352864600088) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698504347) (lf 1080973873812209716) (lf 14698504347) (lf 14698504347)) (node (lf 1153060609606975724) (lf 945864779774967878) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1269787) (lf 927848737836482614) (lf 891810587452407858) (lf 1269787)) (node (lf 33539064487979) (lf 918836583665713180) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577781927) (lf 8855401031261475225664) (lf 16577781927) (lf 16577781927)) (node (lf 3375385) (lf 747672311913824264) (lf 3375385) (lf 3375385))) (node (node (lf 24741763391493) (lf 1135043458626453624) (lf 1062958370958917700) (lf 24741763391493)) (node (lf 12027736550504854511682) (lf 1080962874132037672) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194287) (lf 891817738707189768) (lf 16175194287) (lf 16175194287)) (node (lf 3506497) (lf 747678906567671828) (lf 3506497) (lf 3506497)))) (node (node (node (lf 22541666230281) (lf 3506557) (lf 765702103586127908) (lf 22541666230281)) (node (lf 16107552912) (lf 136347495235608) (lf 16107552912) (lf 16107552912)) (node (lf 7852466259) (lf 1135012667535654956) (lf 7852466259) (lf 7852466259)) (node (lf 113643491687329514818043960) (lf 860288695843356722) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1204243) (lf 10939105320) (lf 1098969576328691750) (lf 1204243)) (node (lf 30239992635415) (lf 1080983764853276696) (lf 30239992635415) (lf 30239992635415)) (node (lf 876645) (lf 7084387493895012302902) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 972892974609006674) (lf 2056431) (lf 2056431))) (node (node (lf 10478020867438799962132) (lf 109964049014848) (lf 1062950674377441336) (lf 10478020867438799962132)) (node (lf 35738222026781) (lf 119860189937692) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315742795) (lf 1117005970708299854) (lf 7315742795) (lf 7315742795)) (node (lf 3522847) (lf 7453313342881852227592) (lf 3522847) (lf 3522847))) (node (node (lf 56628540203047) (lf 927820693310242832) (lf 1099008059235991620) (lf 56628540203047)) (node (lf 119310502125705) (lf 1135009369000722472) (lf 119310502125705) (lf 119310502125705)) (node (lf 17248952557) (lf 860285395295158292) (lf 17248952557) (lf 17248952557)) (node (lf 3244363) (lf 7305712375291212873748) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 81370840268820) (lf 1597573)) (node (lf 57728185999369) (lf 7527082309176361648144) (lf 57728185999369) (lf 57728185999369)) (node (lf 8043708269824413548682) (lf 981897974504865832) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528306159669) (lf 860285396368900132) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1171595) (lf 1134996725959720976) (lf 1062939679261163556) (lf 1171595)) (node (lf 102816619585683) (lf 963869282075574296) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804250415255) (lf 1117010363385823276) (lf 135804250415255) (lf 135804250415255)) (node (lf 8255266875) (lf 1098983324787834936) (lf 8255266875) (lf 8255266875))) (node (node (lf 83417800140907063963435012) (lf 117658683621420) (lf 891806189405831210) (lf 83417800140907063963435012)) (node (lf 66524279136309) (lf 95660598984732) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990819) (lf 7896071256936496496698) (lf 1990819) (lf 1990819)) (node (lf 17248952513) (lf 6124985639985762959368) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564833) (lf 131954818441328) (lf 8707836081472738623544) (lf 1564833)) (node (lf 95509714816837451367415836) (lf 1135039055815114780) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 62129722466349) (lf 9150548944137946316878) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522861) (lf 7969885227341442498568) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630683653) (lf 3195245) (lf 8707773011286746021908) (lf 4630683653)) (node (lf 1053944578863022218) (lf 9298122862643030704144) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405532717255) (lf 963865983540641836) (lf 131405532717255) (lf 131405532717255)) (node (lf 1117027414004498612) (lf 1098983323445657636) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 13691388036) (lf 119859854393368) (lf 8707836070477622345764) (lf 13691388036)) (node (lf 64324987412501) (lf 918839882200645656) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711885001) (lf 7084369478396991160372) (lf 16711885001) (lf 16711885001)) (node (lf 14020102025499227619436) (lf 115455096930372) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 963870385950048390) (lf 1116988376039227438) (lf 8707836073776157229098) (lf 963870385950048390)) (node (lf 66524279021593) (lf 109963242799132) (lf 66524279021593) (lf 66524279021593)) (node (lf 16443547813) (lf 1080973874617516096) (lf 16443547813) (lf 16443547813)) (node (lf 3457291) (lf 7453223270889304653832) (lf 3457291) (lf 3457291))) (node (node (lf 1581217) (lf 981902377450422358) (lf 1062960569982206012) (lf 1581217)) (node (lf 12953526433) (lf 109962840096808) (lf 12953526433) (lf 12953526433)) (node (lf 1135039063399416012) (lf 115461539487826) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3522871) (lf 6567779561946705330196) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208302727) (lf 3375481) (lf 7305658340891777351716) (lf 11208302727)) (node (lf 16040452267) (lf 2953117720) (lf 16040452267) (lf 16040452267)) (node (lf 184725470298128) (lf 109963645501484) (lf 184725470298128) (lf 184725470298128)) (node (lf 16577781943) (lf 860288695306485802) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 112161125400604) (lf 828753597881057318) (lf 13892706439)) (node (lf 134702322573461) (lf 981896874993221656) (lf 134702322573461) (lf 134702322573461)) (node (lf 1126020317460381850) (lf 9150503893848021368884) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1007735) (lf 1062958370959122502) (lf 1007735) (lf 1007735))) (node (node (lf 3959644179) (lf 1080963977066709046) (lf 97863514751026) (lf 3959644179)) (node (lf 94905178124558541550600218) (lf 1135009369000722460) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66527500754985) (lf 9150666030031676768320) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490073) (lf 765686707470549000) (lf 3490073) (lf 3490073))) (node (node (lf 88255274414891845003001860) (lf 864770297587499024) (lf 111057654333508) (lf 88255274414891845003001860)) (node (lf 118211393167559) (lf 109963377033256) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911023) (lf 972882532000006152) (lf 16040911023) (lf 16040911023)) (node (lf 3195205) (lf 9002758786880050085908) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740061028098481635332) (lf 3408255) (lf 801730898189238308) (lf 9740061028098481635332)) (node (lf 1466419) (lf 105557411594264) (lf 1466419) (lf 1466419)) (node (lf 7852417045) (lf 119860189937708) (lf 7852417045) (lf 7852417045)) (node (lf 136905775554745) (lf 891817741525762098) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3422773267) (lf 105564055535656) (lf 9002920926362240368678) (lf 3422773267)) (node (lf 101717107957927) (lf 1135039055815114776) (lf 101717107957927) (lf 101717107957927)) (node (lf 942187) (lf 900825490804703286) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 1062964968028889170) (lf 1958079) (lf 1958079))) (node (node (lf 270363) (lf 927848738507571264) (lf 945857082321043512) (lf 270363)) (node (lf 68723570860085) (lf 927853678659469340) (lf 68723570860085) (lf 68723570860085)) (node (lf 109412288176133265261412394) (lf 1117010368754810966) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3260709) (lf 9002839845076273135624) (lf 3260709) (lf 3260709))) (node (node (lf 100617059360903) (lf 1134986279256293392) (lf 9002956974950468698186) (lf 100617059360903)) (node (lf 118760746303624) (lf 1080969471201902632) (lf 118760746303624) (lf 118760746303624)) (node (lf 7852679219) (lf 81370236354580) (lf 7852679219) (lf 7852679219)) (node (lf 3244369) (lf 8707664924895688933396) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155653) (lf 3277139) (lf 7453313349478921994260) (lf 155653)) (node (lf 1035927981061849222) (lf 810727101253910544) (lf 9002984000946279481426) (lf 1035927981061849222)) (node (lf 58829174300683) (lf 119860189937704) (lf 58829174300683) (lf 58829174300683)) (node (lf 16846332147) (lf 945860935041040404) (lf 16846332147) (lf 16846332147))) (node (node (lf 900799099506311300) (lf 89619861569552) (lf 7305739405685070168100) (lf 900799099506311300)) (node (lf 63225878470707) (lf 119852807585816) (lf 63225878470707) (lf 63225878470707)) (node (lf 1531287650886631444) (lf 963882476215304236) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 141303956054201) (lf 1062954527366152242) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161191059) (lf 138549404860456) (lf 1062940778773151782) (lf 14161191059)) (node (lf 135802102669463) (lf 100059182333980) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990885) (lf 927851486615552054) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 1062968272133914712) (lf 8658034801) (lf 8658034801))) (node (node (lf 221199) (lf 1080971125838446656) (lf 7969885253729721565240) (lf 221199)) (node (lf 35738221977629) (lf 1135019264605519900) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040943819) (lf 1117024662405972080) (lf 16040943819) (lf 16040943819)) (node (lf 3260711) (lf 972852292208787464) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3195235) (lf 945837291111743508) (lf 1204363)) (node (lf 32438613270539) (lf 9150395787665754980368) (lf 32438613270539) (lf 32438613270539)) (node (lf 5167996997) (lf 1080981565829988392) (lf 5167996997) (lf 5167996997)) (node (lf 112434676557187077582389300) (lf 891817740586237988) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13624270987) (lf 13086588952) (lf 90166933356580) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 837769590141796376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108004270019068054) (lf 1117024657037197356) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980598971) (lf 118760074313788) (lf 16980598971) (lf 16980598971))) (node (node (lf 98966046916740) (lf 138546786959395) (lf 945849385739649066) (lf 98966046916740)) (node (lf 66524279136297) (lf 13422133276) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852597349) (lf 927851486883987514) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 666607516205088776) (lf 3285391) (lf 3285391))) (node (node (lf 1564823) (lf 138551888470140) (lf 111055641018428) (lf 1564823)) (node (lf 516143) (lf 102258474057768) (lf 516143) (lf 516143)) (node (lf 110016824881924623630434348) (lf 9150566962934502342742) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3522863) (lf 7969939270536971042824) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1220741) (lf 3375473) (lf 9002956945263654748180) (lf 1220741)) (node (lf 59927477723173) (lf 2953019416) (lf 59927477723173) (lf 59927477723173)) (node (lf 113813011087502) (lf 109963242799148) (lf 113813011087502) (lf 113813011087502)) (node (lf 8121147479) (lf 105014501015590) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723147) (lf 10939105308) (lf 765703200144965670) (lf 5301723147)) (node (lf 64325255864357) (lf 1116998268757737496) (lf 64325255864357) (lf 64325255864357)) (node (lf 12765696389844703002650) (lf 7600923348458071916596) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 139105067245805) (lf 129755190755396) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 48932092846089) (lf 109964250480692) (lf 828760191998033970) (lf 48932092846089)) (node (lf 105565532897460) (lf 1080962874132037660) (lf 105565532897460) (lf 105565532897460)) (node (lf 7047274567) (lf 9150503900445091135552) (lf 7047274567) (lf 7047274567)) (node (lf 3440913) (lf 9002749773083725561864) (lf 3440913) (lf 3440913))) (node (node (lf 417827) (lf 1080983768276009050) (lf 1062968266563715132) (lf 417827)) (node (lf 614467) (lf 1135002771930857512) (lf 614467) (lf 614467)) (node (lf 7584211023) (lf 860277697908342792) (lf 7584211023) (lf 7584211023)) (node (lf 3178813) (lf 7748371182666264117268) (lf 3178813) (lf 3178813)))) (node (node (node (lf 13355901063) (lf 3539321) (lf 8707610890496253411364) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 105557411561496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361377491) (lf 109964048203820) (lf 133605361377491) (lf 133605361377491)) (node (lf 70926621122665) (lf 909832139498405930) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 2214731785) (lf 117660831105052) (lf 91266444918822) (lf 2214731785)) (node (lf 828761849185206420) (lf 981897974504865816) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 778331) (lf 9150548929844295155764) (lf 778331) (lf 778331)) (node (lf 909407) (lf 972888576562495562) (lf 909407) (lf 909407))) (node (node (lf 12550627467) (lf 109964250529850) (lf 1098976173398753330) (lf 12550627467)) (node (lf 855786745484361882) (lf 981890277923356700) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 13282160193960349040680) (lf 981896882375311436) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490077) (lf 9002776794681489833992) (lf 3490077) (lf 3490077))) (node (node (lf 1026919682161262724) (lf 1080943082922508304) (lf 1062964968028782660) (lf 1026919682161262724)) (node (lf 127008023109831) (lf 864793387331960872) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211053) (lf 1098983321566609416) (lf 7584211053) (lf 7584211053)) (node (lf 3162439) (lf 7453250299084138692628) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3359063) (lf 8707691946493453205524) (lf 155659)) (node (lf 57727112241189) (lf 963849490866208784) (lf 1098997064119681112) (lf 57727112241189)) (node (lf 99740291233316286277107722) (lf 927853678659469352) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577880243) (lf 81370840555540) (lf 16577880243) (lf 16577880243))) (node (node (lf 1138699) (lf 864780748316999696) (lf 8707691955289546227748) (lf 1138699)) (node (lf 92487031319406406334308386) (lf 864786790262095896) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 103367511432038939215151126) (lf 963883575726948396) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1121531563521802424) (lf 105015709040696) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161240211) (lf 102265520603180) (lf 9002812842170206535722) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 112155286634524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990887) (lf 1135017069474971702) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 129755190755432) (lf 17249050865) (lf 17249050865))) (node (node (lf 778263) (lf 112163609141324) (lf 909828286778523704) (lf 778263)) (node (lf 68723839311901) (lf 1117005965339246620) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772246187) (lf 9150512914241415659596) (lf 15772246187) (lf 15772246187)) (node (lf 3424553) (lf 891787497708224520) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597587) (lf 3178857) (lf 1098959680724041748) (lf 1597587)) (node (lf 90068884532267570048622626) (lf 927851484065415184) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1495254455082893380) (lf 1117012562409111592) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 139104933028069) (lf 945860936114782244) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13758505099) (lf 13423370264) (lf 909817291662245924) (lf 13758505099)) (node (lf 31339638579221) (lf 927841584031383576) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120901719) (lf 6862999539014284247086) (lf 8120901719) (lf 8120901719)) (node (lf 16846250171) (lf 134153237332028) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838675991) (lf 819750800632234030) (lf 1098971775351947306) (lf 5838675991)) (node (lf 66524816023605) (lf 119852807585820) (lf 66524816023605) (lf 66524816023605)) (node (lf 7315693637) (lf 9298122885732774887482) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 8707529810309797806088) (lf 3350935) (lf 3350935))) (node (node (lf 2214830097) (lf 1117004870861127756) (lf 129749620391996) (lf 2214830097)) (node (lf 1564847) (lf 113254932512808) (lf 1564847) (lf 1564847)) (node (lf 132507057873101) (lf 9298276023513268551766) (lf 132507057873101) (lf 132507057873101)) (node (lf 3277107) (lf 972852293282758664) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1006706695) (lf 3506545) (lf 1062930883168501780) (lf 1006706695)) (node (lf 25841409253391) (lf 13422002200) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583948877) (lf 1135006070465789996) (lf 7583948877) (lf 7583948877)) (node (lf 16712130803) (lf 945860936248999974) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956875) (lf 100066497314844) (lf 9002776811174164250662) (lf 9731956875)) (node (lf 64325524299797) (lf 117661166649368) (lf 64325524299797) (lf 64325524299797)) (node (lf 16846119123) (lf 927851486481334324) (lf 16846119123) (lf 16846119123)) (node (lf 17249050869) (lf 909835989198389318) (lf 17249050869) (lf 17249050869))) (node (node (lf 84628054252196339615170568) (lf 864791194952532022) (lf 97863514685490) (lf 84628054252196339615170568)) (node (lf 136352328261814) (lf 1116992771199516700) (lf 136352328261814) (lf 136352328261814)) (node (lf 16040911047) (lf 9150512907644345892928) (lf 16040911047) (lf 16040911047)) (node (lf 3195157) (lf 747672309497905160) (lf 3195157) (lf 3195157))) (node (node (lf 1466531) (lf 1117024662070427760) (lf 1099008059235991612) (lf 1466531)) (node (lf 1728707) (lf 918833285130780712) (lf 1728707) (lf 1728707)) (node (lf 16175194347) (lf 105012487749640) (lf 16175194347) (lf 16175194347)) (node (lf 3375425) (lf 6567788569145960087572) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13745036271623) (lf 3391869) (lf 7305676355290286866468) (lf 13745036271623)) (node (lf 16174817425) (lf 117653515862040) (lf 16174817425) (lf 16174817425)) (node (lf 1089990970752647314) (lf 981890277923356716) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643749955258445950943320) (lf 1062954526829281322) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1187977) (lf 136352529055772) (lf 945847186716393510) (lf 1187977)) (node (lf 1098979476296204436) (lf 1080981565829988376) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1777825) (lf 9150666023434607001652) (lf 1777825) (lf 1777825)) (node (lf 2105583) (lf 1062960569982378058) (lf 2105583) (lf 2105583))) (node (node (lf 33537319477269) (lf 1080966176089964602) (lf 909828284765143096) (lf 33537319477269)) (node (lf 9224227823600260169882) (lf 112163608428572) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925227) (lf 963883583377424462) (lf 1925227) (lf 1925227)) (node (lf 3440927) (lf 828737102253850632) (lf 3440927) (lf 3440927))) (node (node (lf 30239321546759) (lf 810727101253779472) (lf 1098997064119550020) (lf 30239321546759)) (node (lf 8486430125394151096454) (lf 963872580610506792) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8657969257) (lf 860278798225293332) (lf 8657969257) (lf 8657969257)) (node (lf 3342663) (lf 6789203541226405904404) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3539287) (lf 909808493555843092) (lf 1138821)) (node (lf 31338833158153) (lf 1134986279256424464) (lf 31338833158153) (lf 31338833158153)) (node (lf 129207314800843) (lf 1117004865827602472) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224480056519836713138) (lf 1098959680724262932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033385995) (lf 918841536031588368) (lf 909817289648865316) (lf 5033385995)) (node (lf 100617462112403) (lf 109963242799128) (lf 100617462112403) (lf 100617462112403)) (node (lf 119311441748119) (lf 1135020364117164076) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389615723) (lf 972882535221231672) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946361877) (lf 13423108140) (lf 7969822195638356869162) (lf 1946361877)) (node (lf 1515577) (lf 131948911853596) (lf 1515577) (lf 1515577)) (node (lf 1925315) (lf 900825491073138746) (lf 1925315) (lf 1925315)) (node (lf 2105593) (lf 1099008064269221996) (lf 2105593) (lf 2105593))) (node (node (lf 1319067) (lf 117661167542358) (lf 8707809059874974351416) (lf 1319067)) (node (lf 68723570745373) (lf 1117010363385823260) (lf 68723570745373) (lf 68723570745373)) (node (lf 62129722712109) (lf 9298122895628379537484) (lf 62129722712109) (lf 62129722712109)) (node (lf 3309867) (lf 74773770567688) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3342697) (lf 9002902902068126203924) (lf 2483101701)) (node (lf 837765199679471754) (lf 8043744265628499492880) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1941709) (lf 1135043453861691432) (lf 1941709) (lf 1941709)) (node (lf 1135043461982863588) (lf 105014367158308) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 112159850840196) (lf 113262784528408) (lf 8707809048879858073636) (lf 112159850840196)) (node (lf 64325524299827) (lf 918836583665713176) (lf 64325524299827) (lf 64325524299827)) (node (lf 14564384969) (lf 918844286823923758) (lf 14564384969) (lf 14564384969)) (node (lf 68727732019261) (lf 111063492804676) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12282159239) (lf 109964250431534) (lf 9002920928561263624234) (lf 12282159239)) (node (lf 35737953443865) (lf 918829986595848220) (lf 35737953443865) (lf 35737953443865)) (node (lf 6778560549) (lf 927851487286640704) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 6789140484234552836104) (lf 3293449) (lf 3293449))) (node (node (lf 4362346513) (lf 1117005970372755534) (lf 1062958370958917692) (lf 4362346513)) (node (lf 96718788228421268288241696) (lf 136347495268392) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9298240007368016167116) (lf 12818571324) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3424567) (lf 9003074032256896827400) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 6789149506826970382372) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 131948911755288) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 184725470298188) (lf 963870381587218476) (lf 184725470298188) (lf 184725470298188)) (node (lf 16577880279) (lf 1062954526560845862) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 107215269134364) (lf 828753594928267302) (lf 11745222795)) (node (lf 134702591025331) (lf 138551887888408) (lf 134702591025331) (lf 134702591025331)) (node (lf 16846119067) (lf 1117002670831239220) (lf 16846119067) (lf 16846119067)) (node (lf 1056891) (lf 972886377539240006) (lf 1056891) (lf 1056891))) (node (node (lf 1946378251) (lf 963877534855512118) (lf 909824986230325298) (lf 1946378251)) (node (lf 33539064487963) (lf 963872580610506780) (lf 33539064487963) (lf 33539064487963)) (node (lf 15503777959) (lf 9150548936441364922432) (lf 15503777959) (lf 15503777959)) (node (lf 3408153) (lf 8707610875103090622472) (lf 3408153) (lf 3408153))) (node (node (lf 55528357437477) (lf 79166716444688) (lf 1098987168514752580) (lf 55528357437477)) (node (lf 12027664488512300269574) (lf 1116991671687872552) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943823) (lf 909832137216704520) (lf 16040943823) (lf 16040943823)) (node (lf 3522881) (lf 7748380189865518874644) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79790579942186610048679940) (lf 3539325) (lf 8707628904894762926116) (lf 79790579942186610048679940)) (node (lf 131954281660560) (lf 138546786926616) (lf 131954281660560) (lf 131954281660560)) (node (lf 5973368853) (lf 112163608428588) (lf 5973368853) (lf 5973368853)) (node (lf 113643749955258445145505848) (lf 105015306321970) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3422724115) (lf 95668450738216) (lf 891803992664358950) (lf 3422724115)) (node (lf 65424633258023) (lf 1117012562409111576) (lf 65424633258023) (lf 65424633258023)) (node (lf 876647) (lf 7527109351664846848054) (lf 876647) (lf 876647)) (node (lf 2056383) (lf 115461539561554) (lf 2056383) (lf 2056383))) (node (node (lf 1279055281669775386) (lf 109964250579008) (lf 1098979471933276216) (lf 1279055281669775386)) (node (lf 68723839311931) (lf 131954818023452) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315742763) (lf 1135020369217814606) (lf 7315742763) (lf 7315742763)) (node (lf 3178789) (lf 7969822176946659196936) (lf 3178789) (lf 3178789))) (node (node (lf 88858040197222780681601030) (lf 963849490866077712) (lf 9002956972751445442630) (lf 88858040197222780681601030)) (node (lf 14497161414) (lf 109964048203816) (lf 14497161414) (lf 14497161414)) (node (lf 140753663541484) (lf 860288693830090772) (lf 140753663541484) (lf 140753663541484)) (node (lf 3490125) (lf 7453286327881157722132) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 1062930883168141332) (lf 1138823)) (node (lf 10920940896786378440740) (lf 7600869285471334072336) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8634004080183119200394) (lf 1080977167783411752) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8389599349) (lf 860288694903832612) (lf 8389599349) (lf 8389599349))) (node (node (lf 1269899) (lf 1135014318145765392) (lf 1098968476816998436) (lf 1269899)) (node (lf 6863008549520194945170) (lf 981883680853491736) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116164807) (lf 1135024762163740716) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255135803) (lf 12818350140) (lf 8255135803) (lf 8255135803))) (node (node (lf 98966046916740) (lf 119857706909740) (lf 972870983906459690) (lf 98966046916740)) (node (lf 35737953558569) (lf 98959536521244) (lf 35737953558569) (lf 35737953558569)) (node (lf 1597603) (lf 8855301948771138011194) (lf 1597603) (lf 1597603)) (node (lf 2105537) (lf 6272559592575707807752) (lf 2105537) (lf 2105537))) (node (node (lf 1269911) (lf 131954818703472) (lf 9002983986652628320312) (lf 1269911)) (node (lf 1564735) (lf 1135043453861691420) (lf 1564735) (lf 1564735)) (node (lf 68726792233005) (lf 9298122896727891165262) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359023) (lf 9002902895471056437256) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630814725) (lf 3244397) (lf 9002920916466635718676) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 9150666003643397701648) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 113813078204559) (lf 1116988373152940076) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135041812513980596) (lf 1098968476817285156) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1171471) (lf 136352529055768) (lf 1062939679261524004) (lf 1171471)) (node (lf 33538930286629) (lf 927847081589604376) (lf 33538930286629) (lf 33538930286629)) (node (lf 136354006221000) (lf 9150404814656219037748) (lf 136354006221000) (lf 136354006221000)) (node (lf 14020102025499227619388) (lf 118753631862852) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 13745439023113) (lf 1135002774548742190) (lf 9002983978956046925866) (lf 13745439023113)) (node (lf 106115288719541) (lf 918833285130780700) (lf 106115288719541) (lf 106115288719541)) (node (lf 134156258156708) (lf 1117002671636545600) (lf 134156258156708) (lf 134156258156708)) (node (lf 3522827) (lf 7748371176069194350600) (lf 3522827) (lf 3522827))) (node (node (lf 1335331) (lf 981902379597906006) (lf 1098989367538040892) (lf 1335331)) (node (lf 17248559289) (lf 918829986595848232) (lf 17248559289) (lf 17248559289)) (node (lf 1135037413930598604) (lf 12818645087) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3359035) (lf 6789140490831622602772) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355786375) (lf 3408249) (lf 7453232293481722200100) (lf 13355786375)) (node (lf 11745419407) (lf 95660598951960) (lf 11745419407) (lf 11745419407)) (node (lf 184725470281744) (lf 918836583665713196) (lf 184725470281744) (lf 184725470281744)) (node (lf 16577650871) (lf 105014769451050) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892968591) (lf 112163272884252) (lf 8707691956389057855526) (lf 13892968591)) (node (lf 101716973625493) (lf 1080976068271767576) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794253) (lf 9298077846437966217268) (lf 1794253) (lf 1794253)) (node (lf 1007727) (lf 1098987173548294214) (lf 1007727) (lf 1007727))) (node (node (lf 6107389979) (lf 1135007172595253302) (lf 1062947375842623538) (lf 6107389979)) (node (lf 102816351084699) (lf 109964048203804) (lf 102816351084699) (lf 102816351084699)) (node (lf 66528037642341) (lf 9298239982621621616704) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277083) (lf 765686708007419912) (lf 3277083) (lf 3277083))) (node (node (lf 88255274414894044026257412) (lf 109960826650640) (lf 1062960569982206020) (lf 88255274414894044026257412)) (node (lf 127007486189767) (lf 927841584031383592) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040714415) (lf 972852292678778888) (lf 16040714415) (lf 16040714415)) (node (lf 3227973) (lf 6567806583544469602324) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740061028098951421958) (lf 3441023) (lf 801730900605157412) (lf 9740061028098951421958)) (node (lf 32439284441139) (lf 13422133272) (lf 32439284441139) (lf 32439284441139)) (node (lf 7852466245) (lf 131954818023468) (lf 7852466245) (lf 7852466245)) (node (lf 136905775325369) (lf 909832140035276850) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5570453523) (lf 13423370280) (lf 945847188192903206) (lf 5570453523)) (node (lf 101717107957911) (lf 1135043453861691416) (lf 101717107957911) (lf 101717107957911)) (node (lf 876611) (lf 8043645207327418089526) (lf 876611) (lf 876611)) (node (lf 1153058960071049406) (lf 1098993765584617535) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 270359) (lf 963877535526600768) (lf 972878680487919672) (lf 270359)) (node (lf 33539064438813) (lf 963882476215304220) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040960235) (lf 1135024767264325718) (lf 16040960235) (lf 16040960235)) (node (lf 3309861) (lf 74771354583048) (lf 3309861) (lf 3309861))) (node (node (lf 127005875364007) (lf 79167790317584) (lf 9002983996548232970314) (lf 127005875364007)) (node (lf 14497161352) (lf 1116998268757737512) (lf 14497161352) (lf 14497161352)) (node (lf 7986896947) (lf 891817739512496148) (lf 7986896947) (lf 7986896947)) (node (lf 3293521) (lf 9002812830075578630164) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 286725) (lf 3342675) (lf 7748461254658811691028) (lf 286725)) (node (lf 8486322024707295297670) (lf 819734300642869264) (lf 1062964968028962898) (lf 8486322024707295297670)) (node (lf 99740291233317385855918146) (lf 131954818023464) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16443662547) (lf 945837291984273428) (lf 16443662547) (lf 16443662547))) (node (node (lf 109960357789828) (lf 107212047613968) (lf 7453313358275015016484) (lf 109960357789828)) (node (lf 63225610002451) (lf 131948911886360) (lf 63225610002451) (lf 63225610002451)) (node (lf 1761367) (lf 1080976068271767596) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284696) (lf 1062947375842844722) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12013723795) (lf 95668450738220) (lf 1098969576328986662) (lf 12013723795)) (node (lf 100617327796375) (lf 102258474024988) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876163) (lf 981894682144096310) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 1062968266563772504) (lf 8658034753) (lf 8658034753))) (node (node (lf 516123) (lf 1116999922857476160) (lf 891813888269008952) (lf 516123)) (node (lf 68723839311925) (lf 963883575726948380) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040943787) (lf 1135039060915486832) (lf 16040943787) (lf 16040943787)) (node (lf 3309863) (lf 74773770502152) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3260771) (lf 972858889278619668) (lf 1335435)) (node (lf 58827831877675) (lf 9297969740255699828752) (lf 58827831877675) (lf 58827831877675)) (node (lf 7315497035) (lf 1117010363385823272) (lf 7315497035) (lf 7315497035)) (node (lf 139104933028083) (lf 891802892548751396) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476885643) (lf 95668450738200) (lf 1062939679261229092) (lf 11476885643)) (node (lf 1482805) (lf 864791188308672536) (lf 1482805) (lf 1482805)) (node (lf 1108004270018969750) (lf 1135039055815114796) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16846315739) (lf 12818645052) (lf 16846315739) (lf 16846315739))) (node (node (lf 12080816260) (lf 138549404860460) (lf 972870983906525226) (lf 12080816260)) (node (lf 66524279136281) (lf 112155286667292) (lf 66524279136281) (lf 66524279136281)) (node (lf 7047258181) (lf 1080973874214862906) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 7453151213295266594824) (lf 3293443) (lf 3293443))) (node (node (lf 1564815) (lf 927853686511222860) (lf 115454224400444) (lf 1564815)) (node (lf 1581247) (lf 105557411594280) (lf 1581247) (lf 1581247)) (node (lf 110016824868412175078228012) (lf 9298140915524447191126) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3162419) (lf 945830695518486536) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1351813) (lf 3408241) (lf 972858890352525332) (lf 1351813)) (node (lf 1351139265865949226) (lf 98959536390168) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 130855776895118) (lf 963869282075574316) (lf 130855776895118) (lf 130855776895118)) (node (lf 8121147447) (lf 105014501081126) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301723143) (lf 95668450738204) (lf 765703200681836582) (lf 5301723143)) (node (lf 64325255864341) (lf 1135012667535654936) (lf 64325255864341) (lf 64325255864341)) (node (lf 12765696389844702937114) (lf 9150449850652492824628) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980599029) (lf 129749620613188) (lf 16980599029) (lf 16980599029))) (node (node (lf 84626873552489231146975240) (lf 963877534721294388) (lf 7969822200036403380274) (lf 84626873552489231146975240)) (node (lf 1116998273120780468) (lf 1116991671687872540) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7047274535) (lf 9298077853035035983936) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 6272640657369000624136) (lf 3457297) (lf 3457297))) (node (node (lf 1351843) (lf 1117012567442522202) (lf 1098997064119550012) (lf 1351843)) (node (lf 680003) (lf 837768490630152232) (lf 680003) (lf 680003)) (node (lf 7584210991) (lf 860280996443275272) (lf 7584210991) (lf 7584210991)) (node (lf 3277117) (lf 738671709728833556) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 9002758795676143108132) (lf 13356032135)) (node (lf 12953444497) (lf 13422100504) (lf 12953444497) (lf 12953444497)) (node (lf 1089990970954113218) (lf 918839882200645676) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306077785) (lf 945860936517435434) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1224996691971784712) (lf 119857706909724) (lf 1062940778772791334) (lf 1224996691971784712)) (node (lf 1098979476296319140) (lf 1117005965339246616) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 778327) (lf 9298122882434240004148) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 111063493050442) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111115) (lf 918841538850160698) (lf 9003074055346641010738) (lf 14698111115)) (node (lf 1126004372998078634) (lf 1080969471201902620) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13282196222757368004648) (lf 1080976074177642572) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522845) (lf 801715504489578504) (lf 3522845) (lf 3522845))) (node (node (lf 1026919682161262724) (lf 1134986279256260624) (lf 1098993765584617540) (lf 1026919682161262724)) (node (lf 118211393151111) (lf 109963645501480) (lf 118211393151111) (lf 118211393151111)) (node (lf 70926084186217) (lf 1098953083654496264) (lf 70926084186217) (lf 70926084186217)) (node (lf 3211591) (lf 765693307493105684) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548875) (lf 3408215) (lf 9002839851673342902292) (lf 548875)) (node (lf 31338833174537) (lf 981863889644126224) (lf 9003074076237361938520) (lf 31338833174537)) (node (lf 99740291233317385788735498) (lf 963882476215304232) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846315731) (lf 1062954525352886292) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885804043) (lf 878307490117713936) (lf 9002839860469435924516) (lf 2885804043)) (node (lf 92487031301390908245950482) (lf 918829986595848216) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215052822) (lf 981897974504865836) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315055288) (lf 891817741928415288) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14161436819) (lf 102259078152236) (lf 828755793951522858) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 113254932480028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892547) (lf 8043744286519220420662) (lf 1892547) (lf 1892547)) (node (lf 2105597) (lf 129749620686943) (lf 2105597) (lf 2105597))) (node (node (lf 516111) (lf 112163609403468) (lf 8707773031077955321912) (lf 516111)) (node (lf 33538661785629) (lf 1135020364117164060) (lf 33538661785629) (lf 33538661785629)) (node (lf 9224444023324234301610) (lf 9298086866831360507980) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522857) (lf 909801896486141960) (lf 3522857) (lf 3522857)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 7748524305053594992660) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 981894679593959440) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906480331) (lf 1135026961187029032) (lf 15906480331) (lf 15906480331)) (node (lf 139104933028021) (lf 945846088077295652) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13758505093) (lf 112161125400600) (lf 8707773020082839044132) (lf 13758505093)) (node (lf 64325255864371) (lf 981884780365135896) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973401625) (lf 900818893197967406) (lf 5973401625) (lf 5973401625)) (node (lf 16846119099) (lf 134148203995196) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838921751) (lf 837765199141748782) (lf 891806191687614506) (lf 5838921751)) (node (lf 31339638497305) (lf 131948911886364) (lf 31339638497305) (lf 31339638497305)) (node (lf 7315693605) (lf 9298239979323086733370) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 9002677715489687502856) (lf 3178761) (lf 3178761))) (node (node (lf 4362346525) (lf 1135019269370642508) (lf 134148203774012) (lf 4362346525)) (node (lf 1581121) (lf 117653515894824) (lf 1581121) (lf 1581121)) (node (lf 139104396091621) (lf 105013293342740) (lf 139104396091621) (lf 139104396091621)) (node (lf 3309875) (lf 9002983960264349253640) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1543577607) (lf 3539313) (lf 1098959680724336660) (lf 1543577607)) (node (lf 61026049810471) (lf 112155286536216) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302231057) (lf 837769590141796396) (lf 5302231057) (lf 5302231057)) (node (lf 16712130791) (lf 972882534013272102) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956871) (lf 107214597963804) (lf 801731997163995174) (lf 9731956871)) (node (lf 64324987297813) (lf 119860189937688) (lf 64324987297813) (lf 64324987297813)) (node (lf 14698569883) (lf 963880283500363828) (lf 14698569883) (lf 14698569883)) (node (lf 17249050861) (lf 909835982755938374) (lf 17249050861) (lf 17249050861))) (node (node (lf 84628054252200188107210760) (lf 878307492667850806) (lf 1062947375842558002) (lf 84628054252200188107210760)) (node (lf 136352328261812) (lf 864793387331960860) (lf 136352328261812) (lf 136352328261812)) (node (lf 16040911015) (lf 9298086860234290741312) (lf 16040911015) (lf 16040911015)) (node (lf 3227925) (lf 7453232278088559411208) (lf 3227925) (lf 3227925))) (node (node (lf 1351717) (lf 1135039058432458864) (lf 909835981346619460) (lf 1351717)) (node (lf 11953940561512599404548) (lf 927840484519739432) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175194343) (lf 105012487815176) (lf 16175194343) (lf 16175194343)) (node (lf 3408193) (lf 6789149498030877360148) (lf 3408193) (lf 3408193)))) (node (node (node (lf 22541129293831) (lf 3416479) (lf 7453250307880231714852) (lf 22541129293831)) (node (lf 12886327440) (lf 119852807553048) (lf 12886327440) (lf 12886327440)) (node (lf 8929206034056095482002) (lf 1080969471201902636) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950943288) (lf 1098983323848310826) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1319057) (lf 138549404860444) (lf 91266444984358) (lf 1319057)) (node (lf 1499191) (lf 1117010363385823256) (lf 1499191) (lf 1499191)) (node (lf 17181638816) (lf 9298239976024551850036) (lf 17181638816) (lf 17181638816)) (node (lf 2105535) (lf 1098989372571549770) (lf 2105535) (lf 2105535))) (node (node (lf 10478020867438799962132) (lf 1135009371618508858) (lf 972878680487854136) (lf 10478020867438799962132)) (node (lf 35738222026805) (lf 113263120072732) (lf 35738222026805) (lf 35738222026805)) (node (lf 7449976939) (lf 981897981886939214) (lf 7449976939) (lf 7449976939)) (node (lf 3473695) (lf 828737102790721544) (lf 3473695) (lf 3473695))) (node (node (lf 56628540153895) (lf 109960826683408) (lf 129749620686916) (lf 56628540153895)) (node (lf 8486466154191170060422) (lf 1080966172666970152) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13577380161132323242088) (lf 860280997248581652) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3162443) (lf 801722101559345172) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 945837291111677972) (lf 1204357)) (node (lf 57728185999397) (lf 7084360451406527102992) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410416439435) (lf 1135019264605519912) (lf 120410416439435) (lf 120410416439435)) (node (lf 2007157) (lf 860278799299035172) (lf 2007157) (lf 2007157))) (node (node (lf 5033517067) (lf 1080971122617221136) (lf 972867685371576356) (lf 5033517067)) (node (lf 133602945179827) (lf 918833285130780696) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804250415303) (lf 981902372551442476) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615707) (lf 105015709335608) (lf 8389615707) (lf 8389615707))) (node (node (lf 3556974613) (lf 13423370284) (lf 828755796904312874) (lf 3556974613)) (node (lf 35737953558581) (lf 136347495235612) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925283) (lf 7527136375461634375738) (lf 1925283) (lf 1925283)) (node (lf 17249018049) (lf 1099008059235991647) (lf 17249018049) (lf 17249018049))) (node (node (lf 1319063) (lf 119860190535770) (lf 9002956965054864048184) (lf 1319063)) (node (lf 95507501207548606221221916) (lf 1135024762163740700) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 68727060930637) (lf 9298276018015710412876) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326251) (lf 1062924286098440200) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630585349) (lf 3539307) (lf 7748542319452104507412) (lf 4630585349)) (node (lf 1053944579064422562) (lf 8855401004873196158992) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1695823) (lf 837765192095219756) (lf 1695823) (lf 1695823)) (node (lf 9298276040563618513076) (lf 90166933577764) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13691388042) (lf 117658683621400) (lf 9002956954059747770404) (lf 13691388042)) (node (lf 29140480991253) (lf 1135009369000722456) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711885015) (lf 927851486078681134) (lf 16711885015) (lf 16711885015)) (node (lf 70926889492541) (lf 111057050353732) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14429642887) (lf 918841538044854318) (lf 8707809052178392956970) (lf 14429642887)) (node (lf 66524816023593) (lf 837768490630152220) (lf 66524816023593) (lf 66524816023593)) (node (lf 16443613413) (lf 963880284305670208) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 738665109706276872) (lf 3326217) (lf 3326217))) (node (node (lf 12953329809) (lf 1135020366734786638) (lf 1098987168514752572) (lf 12953329809)) (node (lf 11806492703664705601568) (lf 138546786959400) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1135039063399416036) (lf 12818571332) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3473719) (lf 6125057704176870785044) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9597689991) (lf 3309941) (lf 747687702123823140) (lf 9597689991)) (node (lf 11745452199) (lf 136347495137304) (lf 11745452199) (lf 11745452199)) (node (lf 184723188580368) (lf 1080963973643681836) (lf 184723188580368) (lf 184723188580368)) (node (lf 16577880247) (lf 1098983323579875366) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706443) (lf 13423108124) (lf 7305739406784581795878) (lf 13892706443)) (node (lf 99517816152213) (lf 927853678659469336) (lf 99517816152213) (lf 99517816152213)) (node (lf 138003407855819) (lf 1135017069340753972) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056887) (lf 108864469794886) (lf 1056887) (lf 1056887))) (node (node (lf 3959660571) (lf 981884785264377910) (lf 945853783786160178) (lf 3959660571)) (node (lf 67624059232307) (lf 1080966172666970140) (lf 67624059232307) (lf 67624059232307)) (node (lf 1108016365720617126) (lf 9298122889031309770816) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424537) (lf 9002758780282980319240) (lf 3424537) (lf 3424537))) (node (node (lf 88255274414894044227608610) (lf 79167790186512) (lf 945866977925742660) (lf 88255274414894044227608610)) (node (lf 12027736546106338197510) (lf 1135006070465789992) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943791) (lf 945860934235734024) (lf 16040943791) (lf 16040943791)) (node (lf 3547567) (lf 747678908983590932) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9739988966106397196292) (lf 3359103) (lf 6789203550022498926628) (lf 9739988966106397196292)) (node (lf 131954281660560) (lf 98959536521240) (lf 131954281660560) (lf 131954281660560)) (node (lf 7852417093) (lf 113263120072748) (lf 7852417093) (lf 7852417093)) (node (lf 113643749955257345633878072) (lf 105015306387506) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5570207763) (lf 100066497314856) (lf 909818391173873702) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 1135026961187029016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942183) (lf 9150422830154240180278) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 115455701016658) (lf 2023663) (lf 2023663))) (node (node (lf 1279055281468424212) (lf 918841539252813888) (lf 891813885987291192) (lf 1279055281468424212)) (node (lf 33539064504365) (lf 136352864600092) (lf 33539064504365) (lf 33539064504365)) (node (lf 8255266859) (lf 981902379933450326) (lf 8255266859) (lf 8255266859)) (node (lf 3195173) (lf 828737105206640648) (lf 3195173) (lf 3195173))) (node (node (lf 88859811084653856798556166) (lf 1080943082922541072) (lf 1098987168515031110) (lf 88859811084653856798556166)) (node (lf 118760746303624) (lf 918839882200645672) (lf 118760746303624) (lf 118760746303624)) (node (lf 1990771) (lf 105013293056020) (lf 1990771) (lf 1990771)) (node (lf 3178833) (lf 7969795161945964691476) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1098959680723976212) (lf 1204359)) (node (lf 1400875) (lf 7896017190651223769104) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 1117005965339246632) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727597867061) (lf 105014366797860) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1400971) (lf 10938974232) (lf 909817289648930852) (lf 1400971)) (node (lf 8929061901273753084066) (lf 1080962874132037656) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804116066455) (lf 1080983764853276716) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599027) (lf 6375899196) (lf 16980599027) (lf 16980599027))) (node (node (lf 10000416900) (lf 131952334995500) (lf 93465468174378) (lf 10000416900)) (node (lf 35737953558553) (lf 100059182366748) (lf 35737953558553) (lf 35737953558553)) (node (lf 8929278100447367282850) (lf 9150449853951027707962) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 6567707497755597504520) (lf 3162371) (lf 3162371))) (node (node (lf 1269903) (lf 136352864952440) (lf 1062950674377801784) (lf 1269903)) (node (lf 532543) (lf 95660598984744) (lf 532543) (lf 532543)) (node (lf 110016824881924623630630988) (lf 9298140911126400680014) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3408175) (lf 909801898499457032) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1122437) (lf 3260781) (lf 7969939277134040809492) (lf 1122437)) (node (lf 33538124898341) (lf 9298239956233342550032) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405532717199) (lf 819754091852234796) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135043461982748852) (lf 860280998456541222) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3154255887) (lf 138551552344088) (lf 1098968476817358884) (lf 3154255887)) (node (lf 33538930286613) (lf 963875879145439256) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794139) (lf 7084387492795500675124) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227553852) (lf 6979878975) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 18143619751945) (lf 1135014320159031342) (lf 1062942977796407338) (lf 18143619751945)) (node (lf 136901614297269) (lf 927840484519739420) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892455) (lf 1135017070146060352) (lf 1892455) (lf 1892455)) (node (lf 3244303) (lf 7969732104954111623176) (lf 3244303) (lf 3244303))) (node (node (lf 303139) (lf 1117010368419266646) (lf 115455700910140) (lf 303139)) (node (lf 1153027620231119008) (lf 927837185984806952) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1135039063399366860) (lf 129755190755423) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3391803) (lf 738671706776043540) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 7748380198661611896868) (lf 11208351879)) (node (lf 16040452263) (lf 98959536488472) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 927843783054671916) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 105014769516586) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7600842263877932630150) (lf 113260637044764) (lf 91264028999718) (lf 7600842263877932630150)) (node (lf 134702591025317) (lf 1117004865827602456) (lf 134702591025317) (lf 134702591025317)) (node (lf 2072795) (lf 8855364995867386429492) (lf 2072795) (lf 2072795)) (node (lf 1007711) (lf 1098987168514957382) (lf 1007711) (lf 1007711))) (node (node (lf 85232590957988797898440714) (lf 1135014320695902262) (lf 1098976173398458418) (lf 85232590957988797898440714)) (node (lf 138001260109995) (lf 918839882200645660) (lf 138001260109995) (lf 138001260109995)) (node (lf 66528037642281) (lf 9298276011418640646208) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375389) (lf 7453250292487068925960) (lf 3375389) (lf 3375389))) (node (node (lf 125906229436549) (lf 918813493921251344) (lf 1098989367538040900) (lf 125906229436549)) (node (lf 113812943986823) (lf 1080963973643681832) (lf 113812943986823) (lf 113812943986823)) (node (lf 8855513644349823500462) (lf 105012488110088) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260741) (lf 6789167512429386874900) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740061028098951421956) (lf 3506559) (lf 9002812838871671652388) (lf 9740061028098951421956)) (node (lf 63225610018867) (lf 112155286667288) (lf 63225610018867) (lf 63225610018867)) (node (lf 5973254165) (lf 136352864600108) (lf 5973254165) (lf 5973254165)) (node (lf 141303956283609) (lf 945860937054306354) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10134659219) (lf 119857706909736) (lf 9002956955159259398182) (lf 10134659219)) (node (lf 135802102669491) (lf 2953117724) (lf 135802102669491) (lf 135802102669491)) (node (lf 106994141370981130044981282) (lf 9150449851752004452406) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 1098993770618060882) (lf 8658067577) (lf 8658067577))) (node (node (lf 270351) (lf 981890282822516800) (lf 101162049634360) (lf 270351)) (node (lf 68723570860077) (lf 981896874993221660) (lf 68723570860077) (lf 68723570860077)) (node (lf 16846266603) (lf 1080983770759037018) (lf 16846266603) (lf 16846266603)) (node (lf 3326245) (lf 891787497708158984) (lf 3326245) (lf 3326245))) (node (node (lf 819750800901554310) (lf 109960826781712) (lf 1062960569982451786) (lf 819750800901554310)) (node (lf 1663051) (lf 1135012667535654952) (lf 1663051) (lf 1663051)) (node (lf 8255332403) (lf 891794096455729172) (lf 8255332403) (lf 8255332403)) (node (lf 3342673) (lf 828743699323617300) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p32060 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a9a28ec51d2589079629d81e4a4cb073493252538756494a96dc05f24ed1d5e430875682df06b4073818502dd080e2aa8202a5b3133c0d4476b8ed6064a3c6c8610f194b5e3dc88139042204a3dac8610f694b367ea92cca5ab09640518238a56716ac2d7851e81b3019c2aa83f081ab036406a802ea3c3006c28381e2a07f143c0119276a04f409c239848108fa4092813d03f08f611dc813503fa07e120c8f050eda1da4acc533831f17b54ace19a92b2a1db2ae467d832317e911ae1e6846a9fab4b547ea848321d94b5623d84771fa54b4e0d7837302ae05ca968c48308f6478a3b3c7d70ecd4b3e0ae869d08c213125ecc6a506cd2a9e2e785cd0a3d217e430885e94c32a9c5ec8a65064229825ecc339064e2f62553c33b064a0cdc5534be1a05a47b423a91e688d7184c2354ab197c22ac232cc65907c2129a966cfdb21fe11e487952cba03e470c23c91ae88d7043c23552c98796163428f52c7808a022a962c50f004608121b4c3a906d14b0e021805b01011e5e3e5879697c34b0c19a831f17c14b0e5fe832319fd2ac65588a73063a2b12960c10508d94afe00d802301014af62a9854f0df90a3e0e2828ea5770f34082846aa5731a941b452698e1a49a295bc711077d4ad61e6846aa5672aa418e8ab8a56314e40f152af8a8a014c2b3807b255b20cc39ac81f0e694aae0208086a3ab475421c91de8a9315242fe82f509fe07e4396882a86d70ea41b552a987521a941b552a78b1a02ac11d52a58a4e159a951c5db0bae147a65ec71909dd2a4618b8a91254632ec19c8cbca5470c7c1938cc695230c5c5508a9106422a4a950c7010d794a7e0e180970461079e0e381e68fc3207c3f0529d8a7618da3a8c81f0ea1079e02381e6a5371bcc37485390be918fe2aa863ea53304640b9529781a6111a94ac3a70e3a06ec1df484790da21bc42352938e060ed2948c3cf0b2e15920f2c1c705c60792947c3c1085614b41e7528d8a561ae42d3528b81761c2c37e52858e3a4a12944c097045d1e9e43387a6a50f071c16e81e580920792942c1bb09dd4a0e94185330a5e47ca941d0a70a5642a217bc3a305ed01de01b83cf00ee1cc639887daa50300dc1e742038392019c12f8202a4ff0bec31f527d8142106a93dc7cd0f3b21e43ce476190de1d8293cc647031502ee350869f0a3d02de05b8015017549de0e48202a4eb028420e463f839218fa939c5c703d60952917c0dd245d49c6050841ea4df011c0f1418b874607ac2e3825503160be2936c69d02ba0d62935c3a90d5a49a62e686fca4cf0ea435786fca4cb184c08782a0a4ab13fc92a85a6a4c714a40ed52618416076492fc079233b1ddc398c8690e6103c60789198a32303b404040f1a2fa03c48ce8483201201148c8811ea4bb06fc3ba882d03b618842b341e1808e0782348c6a50df91a3634886eb0d19496e40688790ea5496610c81d8a4af13fc92ac83910ce208a8c8c0f123224672928c03f01da02d2919c1bf059608fc0ee519188ee04148c85147879e169c74ac7dd107b216441e4791849603842f082728e53142428182388e4317a42b240f18a6e466c92a87210a7642248be803d037e148428485070a023a5439481dd03b2083410c90d91eea016c102820304ba1e4480482b7228e0c1c01f802f021603c40d447918a12141c020802f247603c607880808e5314ec8448537233609148b747218a7642248be803d078214dc8cd852124ae0f3c29d90890a6e466c928808d003a45f401e81bf0a42142428087d90fc21c8439487910efa076410690d90406095c12592332229495e21480a1231549563be87290fc214ec844917d007a0f04290842b079d494e32e8139061d1fbe3f788670fb14946120809f2229493e00e80150109493632e8139094949260968645029e19d42d4c75b1042218a093c6750f6621e442d4121824e005c090408b813e02c2044c08b00260222004c427001116961e5924889e716a427985a4a49748ec08e52498b1a02ac20e4789a03e0b7c7ff4007800e00143c45247813e095c11c5245823a009491d80ef016148ee08080ff03511e0691d8780a45f177422350958bba112a837d06f0486425290dc1cd05b6486a004c009000648ba3c4c5fb051d1cb63968788a4871e1c3f5c81f0fd5490612b8272a45b48b43c8523f90ce1fba3f2c7210fc948f600380010a8e07da91dc867105948e64338790a46f1f9c3f85235800e000c919c575045d20162ba857322451c963928804a4630024000882f8a8a0f5a391c723105d1eb639287ac8fcf1c8c3f3522f8ae6102a3d4c1c705ba07823c1c78310d21ea2916c867107148ae29c91eea453071c0f05227820604920f1c1c703c548964338780a4471eac3c9c8590f2548860e381e68e8f212c3a345bf826604dc01745bb8b7e140c2dd521d826a04c4017463f80ce08120c7c18f030a1a641ad86bf0c731ef443c886a876f0e7c1db431b85a6040c15043198c7e141431c4317862e0c64199831b154d0c6618b8cff06322b1218bc32d062e0cac558521b8206182415041d9837e076290cd21b2432487484e82ab22a1486e90d82c105520af483f521f88c226a290ec2af058a41e290cd2192437486c15a82cb20ed486e84782b1229148668409145057245d290bd1710bd245ca90ac05f00c606a2909c0450249) (ReplayFast.packedGroup 6 0x335499592de97ab1d5c3e883b8954316342234a258e82218627080b69037069c223474199e22d1c38d8cc7035e4bec3e98765071a05e408a8aa08e372d1c94a9285062a12ac38d84df19d2056466a84b5154233940d58115025a4c340b8471b8e362d1c0f08bd5189603b41368ced19e21d041ca85990b763e243a2d09b043247221efc3df08891d0e7c490e70416426a3a0cc4b19e20e549778cd48e372d1c51287410e3633c23a0c81b19da4a140d6826919622f541d280bf09be4ba4674886109ca056466a87410e7612d4940471b8376206c676871b04d232c405f8c4b072a2f541df8315035a4a1425592e910c21d143a18aa10eae1d840a7818302e9206e0d6845319b6335494a928509c2137418a84ab096a33c46748aa119ca0454967812d2616206a9a3c16906d14b7e38792dea68b140c289863aa68714ec0f34729a452079c00a8728a6830f7c224533f822a05c299ec7cb098d130e23084c2a6770edc0ba93398eca1f4a99bc5e104ed4c9e0ab8381264d4cd60d4830704c94cce32a86fca663183437e532f8b96094a996c5670e461dda97dc38d25f54cae1c48c4aa653055c993c69906b54c962c18236a6471c0c990c3b7263f1afc98ec82b0f9d4c6e110835aa6331dfc3f15317a5ba053a98ad21d06214c4e35784daa62304540a5530f8c9604bc247530d8ec64c2e3ab814aa613205c3af53078ec21daa982c6bf0ecf1d9c43a530382ba1a741ad530180b649da97fc7650f714a069408aa0a5fb04b40a752fb8e060eda97cc53903cd4bde2aa83eea5eb056434b84c6a5e71f2c43952f1882248ba0c7c6990d7e063c435879d04a54bbe6789285154212d40d584dd25de3394674875f102e4b3a977c4dd19d20564976c11502e54bae38483b6a5d301cc55052dfa5be2a82973c5d30be94b963a487d2a5c7055c0ba52e1814202e2427c7d5109d4b7e0d581b909de12ac25a84df19ca33a408a812d02b211840b987630ebe204440b848d0db6131296ec75b0fa54b3e0ac86972527118426252918b960952944c69709894a060968ce4a4f320ac41347978f2e1db2934c12d0295498e1f883f880b3028c055844680af015c02c81a8a4c31c9c3b4479b8f3621d292ec193104949262e88448a48f00fc922c0b1003a0202919c5d10be9451e1ed84a697c3010c9144ab19e3211ec7a24881821e184c151487f90561b0a43ec523252121ee298925c90f3011492248778782451a2a4c1c10a9101de1e0807690df0c9493c486d806a4982434c4b12491219e8138be090c306b4073485989ca4b3a42ac6a124d1212e5308ab090870e7c949483787824a02417c579251120861e1882e903f14cc919481d837e498a3ebc1cb248d0a2e0e2828a87730e7c1dc4253874a094a116c1c3045908c60e182308467070c119422f838608ba207c3c5081d0f4e1e183d287b30f0c1ec42f987460be20fcc1c103f107de0e081f683eb07040fa4255874a0952205c3c5081509461d2825083b706fc0ed41d7837e075a115c1c3045507760df81dc85230714148428d838a0a321dac39f07690ece1cf83b287630e7c1d843cf87820f3a1eac3c307a90f5e1e183d688c70f1c23144c789ca131a261c4e509851cfe3eb873e81331f5c04c47d58fae1f523ddc7d70f751e963eb87a48f371f5c3cd478f8fae1e3a0c9c82103251d9641087648feb20843fa47cb904220723a4c8210e911d6e410875a80231f2c008477f8f961dfa39bc7cb0e6d1ec63e587b08e4f207c39347fd903e1ff2395c84b0e551e8e42587a290172184405481190c2204239cc86f0e7120ae437886c903321bc40c480990de20223dfc86f0f7d1e6643787988ee721e43b9473b90f21cea40bc879102d203643c880c8f7b21e43de47b390f21eca0afc84302bd20a642188548f8f210c3e340cb90b2032a3fdc8590ff51fce42c87f28ff321a43fc476f90ce1dba38fc8670e3d200643388008dcf2204373482790f61b9a412c87f0dcd208e43e86e68ee721dc373457b906e15ea27fc82709fd1dc641284fe8edf208c27f476d905613fa3b4c82909fd064e3b881928ebb1dbc0c9473f8ee6064a39ec76d03251cee3b4819282bf1d740af40cb8e7e032a04cc73d01311ce639c80988e571cec04c40118e560042393c72700211c7e38f801086b30e841ac435b87420d6a264c4e50991131627284c4891b139c246448b89ce122a247c4e7091d10261e28408881b0f142064407878a101a96ac1cb25a92f661d48bd8a56f0e9c95b52c983964b2295cc3a925714b061e692c0a4ff155493f41e1838e078294fc579253d49f61e5927ca4e30f2c938526d874249b293ac3cb24e91ea602487a884cb0eb41324235839608d211cc1cb047108de0e5823688430f2c210441b8796106a20cc3cb08310c6e0e6831a861b0eac186431187560c42189c3ab0625119e1e6846686db0ea41b6436787520d9a1b2c3a906c908160e482048403072410042078392081a11dc1cb04750a760e6829c85430734150446f879a11ba234c3cd08d107fe0e481fe87df0f241f7430b87560c2a187c3ab061d0a960e682a4853f073414f42a3839a0a8a11ec1cb04790fc61e483f087db0f241f643e987920fa21f5c3c907d510761e5841c883f0f2c20f446d879a11b21dfc3a7077d03661e480d8a58b14e493752a78396)) (q (ReplayFast.packedGroup 6 0xea41d583ad27c207fa2c9c03d037e15141e081db10f61df43bb87e10e460f3c9bc85650c32164c3b7428987520eac1d6828927a64f649ee93e1803e0a949efc50d04014f761d583ad03fd4f6e029814100f54f661d583ad1cee386c9e4ce8503fe4f64285803d07520eb400e805b047a372472c8219279209040ec53d987560eb410053d787520eac1d6829f053a143400f8206a7130ea41d58ec9271239da9eac3a9075639ec9c48edca7a70ea41d58ec11e223a0c9ce8609053e0b6c77a84791c150a261448ec1279b38d478693771bbe391c76b8053007a0eac1d693cd1dce08041d483ad0a1614fc14382371cd54f3672386fb034e0eac1d682010a16112493a53a1886e0f5a144c289279a4e849e8d3771b9d4e869d093cfa6ee378a9d0c27f274a4ed49d08575279d4e8613f93a50b1e18049d053a5a6ee37529d0c3ab075a07fc1009377003a142c6eb8cf58996107a2c7c27f07821bd40e287710fce0a0672383ab075a07fc1009377009600742858dd31baa107421b882084ff00f41e086f5038a0ffc21485730b1e0a0413f93a10ed11bd672383ab075a14fc2a2820700b6374a2c7c6f507521bec1d583ad27a2142c2c78207003a08d2140c429274909fe1d483ab050209fc67a53d187520eb41208237279f4ddc6e353cd85124eee9bb8dc48513071472383a907560eb49dd821903fe08047108e251c72012c00e850b0a1a14fc1e08037047a38642ba82871c52107421b88210fce1dc430093cd1c590a1e2ba83c1038a0ea41d58429012e0f3c3ec876f0e3e0a241438cf4a777391c9dd8eb11c4a3b6401e93c31d9a10a41e787e30efe20741588ea0a78700f472393b51cc609049e181d8a77701ac72386fb0dde4eec7108e390bea0fe42f4842b1acd4f361d583ad09960284236841f003e4f2e2858206a79300dc9e1c77d0fc24a3a9ddc54500a600d49dd93c3278f1dd43be87770fca1cd439193c5904201e42288564a78720749e0c2b11d394eee9df93bb106d4efe01a854500a60eb41d387e30fb61cdc9dec723266f01e499b8564a77710ac01a8053276e1f9441093b90efa1cd42278078a77320741588ea8a76f00d42a2805307560e9c3978775105a01ec40e8567054e0ccc33083491d314ed61d483ad0b1a02ac11e53b3902620929d8c50104014ebe01a82b910394eb621385a2a75715e420553a98a524cb440e4e4b89d203240c94e4787560eb42aa8067040d38fe1d583ad0832106c70bc50b003a081a6f6c58124e132ce1d683a704dd32ae9c78e1719560a9c71f8e470a6a00f40ee877d0fc20f3c72393a9196637b42128e4b008a4b829d4ce47084638fc9c78e1719560a9c9d3c535274b00f40ee93a38efa4e863f083ce9caf4ce40b94e4f8a8a0f4a659ccb31cae120c7234e4d899649c2722c0970af21032659ccb31c9e11fc7234cb399660eac1d38683069932ce088938f1956391c23c8e4d273a0b9262cc38118b12a361d583ad074e32cc1938a8c9c7f38fc722539f8856169a9cec3a907564e6e087861305494e662c085b4a72f000c002823124460a4271fd38f1c2e091411f8e3ea72b171c12887a58f4a1b9a9c9c53b03c54e46076826e9cab0ea41d68e509c7f39549c58e3ea71f1bec37783ad074e4e3613892c50be94e2e1d483ad26494e26304829ea70f0eac1d393858d060d229c1c6d106314b5e96b9362a703181c368863ca6fb19841a4537b8a8a014c1ec53798a8a4a92721c4912575390608281229957390c72093791955390e7218e1707560e9c9bd8cab87560eb49be8cab075232e461f82211c7e394604f82349c874d0c7238e571c86120c6f64e439cae0ea41d583a725be394472082af1c860d1e9bf8346a6fb0eac1d3834526f94cde0709336a6fb4df41d38e4327020c741918a92a703297c18f8bc89ca3395c1d583a71ca24dfc38d83470cd2390a9bfc6ef07561be41d383450d114df69bc8e4107560e9c9be8e1726f70aac9bd537da6f239041d583a726fa395c157937aa6fb4de472083ab074e07946f682ad26f70d14721537987520eac14f829d25be141430480171bda488472b82cf1c2d4dde1d583ad00b607fa9b0c4b126c14dd61d086990ee54dce98c81d8a663184499853718d321afa9b7c1ad02e94db60dc8cbca6d7067426d536980f646740ed40cf819a033c01752e5a5ca0ee20aac15502e90d660ab869906b14d9e32d8312a6cb06e427753638c9604bc17c5329872a08849945361825a1914246535f8efe1db29aec27b0c2e0baa9adc599148933961c08ce4a6b348740178295061d4d5e193812b0c8e0be29aac5990d854d4e09c84a8a6a31914338534f825604b462a410d821a04240d4534d83660e1c381832b07694c86381869726414d0606d85d126812a8611c85d515414d2e2ee80dd089133c60978cf0a6070dc41109302a6930d6c1db87bf0f9d4cae04f930c9897312c1e7530d8b0608e294cc15925314c2e01f80b0a60b14dc31b41f980a207e2977c6970d7d4ba69868178a5bf040c14e52818272129a8e3c7bb0dcd063e110818e99e3192c17b4ced8ece05d2674c7650f8533960ab8699260a05d239ec7570e79336e028854724c133563b386bc998f01140584cb18e4e1e52625c567168f1c8c3ed4a25a62e0ee23a0d1c72032120c8d4471b8e82289438d8cc7168e) (ReplayFast.packedGroup 6 0x15e421c83470ee9385e1148cab0d3700f434d4dfd88720f5a6e5ccab26ee02646e584351e19372e1148cab1b9609046fe4dcb9bbe385c7608de50fba20f46e5809908460eb41d385a30bc209c270bc229039e03e26fec27f1cd5379611480350132108c1e74dcb8aea15cc73593b51dcd1fae1a993968453372c11440098872002491b923084533b6411487eb1c41376e2a28564868f48fc20542298452372c7104229995608a41a38e34845308a46e5c347195508a61d68cab0756080429f85270132108c1e787db0e4637142f085610cc208a26e2c3ad074e09c26e1c607256936e69d181da8fd700f401b8dc48f77144c11e479781c202ca3b4c2c503b50266655834701311bd63f587688b8715e43cb929e8b27086c01b87e30fb61cdc391807b064e4a921a3c3ab075a4ec41a345778a1616f21a3c3ab075a07fc140c01303c509fe1d483ab075a08dc70b82348133026407cc0f90a52149c71040f99d8214d471a4099995602649bb8e471dae3b040d383ab075a0e9c0ff8201003a142c1389249083a0fe47738439084a358204cccab01320d1c13f82870dde1be407c866105021a2429b862f0aee3a942bb803d03b61ddc3918eeb0ad515de10b821926ee372a140ccab050219841d583ad26ee080429f85930aee08646f2868305c2376c23f8dc28aef00f42bb4593875a32ac1d582010a024ddc7648dcf0c5e086475242818cc20eac1d69377040221ec29f82811b9e39dc10c932d275d0a0601e82810aef076c201c7770e464a9207cccab013206fc1a3827f050e100c95783c1007a0a040ed87750efa1ddc3f287a70fc21c8c2c98837090611dc7128e8f254a159433186650c321dbc2e186f5062a32ac723839d1b724e2c6fe8e6305a615dc73d8ea10dce0d4c3dd8291051a03e417c4e8f87560eb429f82009c4b185c7238e250a8a3b449ce82e69c4b4a942b286691d1e1bd60298e248b2709fc143809905024ddc30b8e4707560e9c6e98593069a3a6a140c03d078206fc1d483ab075a08640ff820126ee21ec37a801d0a16372411e85fb1b8e4aec3ba87e50ede15e414052bb87520eb411e8dc7103e3732957ccab255e32ac95d869b03b54aee3bb87231956391c75885450ace0eac1d38669069a3a32957c21927a13a966558e471d62151475287770e461594775c5e10b753a961d583ad03b600d46e785bd00b64f2a201ccab013209fc1438ea5080620d43bf81db03ae00f49c58edd9cbe08fc74e4ea587560e9c10b821926ee0d346e544039956391c2018eb10a8a3a942b24ed9a6ee32aa752ccab04fe3b242f086d11c5314dc31a85130b691a6e01a93d0880732ac13f8e470d36100c76e469b8a8a1a6c2b24e25889a0f5a548c5010a1616e234dccab04fe0a1c04c8545007a076c3be87350eea1f9434d93770806379234dc05300f211441eb45c9825a4d442bdc5a90295026613f83471c420a1c04c8228880b0fe425e44038a6e0eac1d686d127be18d21a4c5370da218d2114c3ab074e212c1a68e1c81330eac1d6809903fe004c00f82291c760b843418de908fe38c2114c483023e37a204cc6611c8e389471a85910dde1be470e86890c524eec2a283c1006e014c10d92af26f2050441688331bd21f943d3873505b60f5c1ec80791c36387c0608487038a4aec716860101fa1dbc148871f0b9208a4202869b06aa02642bd434784fe0d1c14384031c6a0eac1d38e3b26fe1c6c33483491c390d1e13f82871c8e0eac1d68e29068e3b5c7588edd007a2a4433093771ba608640ed87770e464a9423b84830a7e3b446fe8207020a004c0914a919c8e0eac1d3871b0cd20d247474347868e3a949bf83ab074e2a441a48e969d4b0eac1d383451d49164e01e859303b53b36029807a9d4b151401e86ef0df21a2438d93771d36014c10c81db0eea1df43bb87e50fc21c8c1eb83cf089a159274dcde50cd2372a71fc039028208549b44e29880609fa1a3cec127a215141d583a7043200d40ed87770e46159c3308a9106923a32144c5130c6d0a1e15393d7050e38849e08e76850f0a9c9eb82891c360d1c70e8287054e100e29b86d11c7d0d1e1548e1e85130a9c144834705620aac20185370da238a271fc3ab075a4f7c31e4e299d164e1c75284710c7a181c751458fa6ee3732201c2871d350d1e9eb8e471d124f54741834704324ddc6e44347880600f41a381d888074e2c72c823f1ce90d1e3bb872326f219849c14289854e4f5c30b82b9058a39cc143c3ab074e0d1a13fc28904fe0a9c9eb8287080638d415c8e8288070a9c9eb861707560e9c2018e1b055e0d1c70e4403854e4f5c1d583ad05724f22143ce21057239da13fce47075a0e9c13f8eb11d8238842a293771b9e014c10c803503b61df43bb8735277909fe1448e4727a617ec9e682871c4a3b6413f821927864ebc766877d08521f8441b427f9c8e3b6413f858f274a15d49da8e62850f4f341438e3908064f3a2c9c7770e464de2201c03d0a8a17ec0e283c100a608649db93bf0fca1dbc1e783d708ee10dc2018ef91dd6132c71f4287a79a15142fd81c507820ea41d583ad0b264ddc6e28053006e07fc100801d0a1608f470c8575050e1da471487eb274210722c9c5fb07520eac1d68593043207fc10093770b1e00742858575047a371a9e9d3d310f63a0a9e9d3d910f7))) (q (q (ReplayFast.packedGroup 6 0x8fc6ef415f9bbe0d4c0af822d045613ec006c00d0521057e1a9929f1c020f040eb8e0f0aea057c118800d0515075e36884c882bf02640f982f505e6093412783531b5e07041ce857504621db404985ff02be16841cc839b0e1206bc92e415f813207ac1a9815f03ae0e5a264c537086616042de41d78e0602640f982f5049e0d4c94f8e011b5e07041d4839d0aea1ad4118876d104a024c30087cb1c0a13242658c6082bf0ea41d381d681f70d4c3e3839703661c0c1dc87d30f9a064c3b980fb01261a5c0af4def807a14d415388150eea1e9c91c80f51baa08fc1a9828b052213ec6f7822c9beb0a9c1d483a703ae046a6f7c09903d60ea45d24dd588fe11e401e8535054e20543bc883d0efa1f846ea8e5508fe11e429a8e671cd2181c3418def0c6a1acc3688e6d273e15b42b98de31cc937be29a803d0a0614dc6f18e6d1cca37b621483ce9bab091472a8e6d1cce39a429b86070da21a0c31a481581320eb41d381db041a3754137456387560e9c40a8df3090611fc7448e810ac64e1473945639be6120c74484791cfe181c1648535007a026410481db0ef21ddc41e8723187e08fc2b18cbb8d661b447428575273d158e04c83190c7a198429b8e831d0a151c2f48562987f395472c481581320ea41d583a7056232ec6ef8479090611fc40a82f1187d20566f78535007a0ea41d38ded102a09142b9842903ba1de441e85a718820dd46214defa71639bc7338de98a6e4e0240acf151d323be47828e6d0c0e1a0c6f488149bdb37b49da88151dde3b8c74885030a261a0c31d4ded9cde399c72d8e691cca181c6f186831bd3140c31d4de58d060c626efce551bdd32ee158809907520eac1d68cac99731f54432472d80ea386c710872d197637946f48e1f056602641d483ab075a395470c8cad86a632b46ef8cb89bcb01d4710872d1976387c70e8e1b1bca0ad471d93871c6201142388e411c5937961d48e1f00ea386c710872d1976395470c8353075632e404c83ad195a377e0f58bc6997732ec6f48e1d05c238ec0228dde9977386c0888cbb05d5378e2188e4c99ff0a443d8876c8f8b1e9c3e24cbb9976387a67cc70719ef19c443287d5077132ee04c83a907560eb472a8e1906a632ec6278cf3986e07ac5d24cbb848632ec3688e3899770ea41d38cbb16b60e2c5a74cbb87520e9c1c483951a41318e1c68c628e5b1cb470d809905e20ea41d583a71c3e395470c835319e633e41c58c4e8e5b1cb470d809905e20c541d483ab074e387c65d82e70c5e33dc67f8373169932ee154809905e20ea41d583a7187f32e465d8371187d2a360228dce8e5b386c04c82f10e5a0ce454683ab074e0ea46798e5518a2088470c472d9c360264178872c9bbf11dc7168dcf820a047a659c503154b144c31a472d87520eac70f8e551c320d4c55242878e5a1f8a03ad39d00ea0a1c7108e2d1b9e377c71d82db1965377e03a939d050e388423b8e2c9b9f4e741d483ab25be38b47108cb388f237a2143c2871b9e4e746598eb908f637e2659c48308ee3812143cddf1b9e01d49ce8cb3050e384a6efc3a90756182416c829e9baf48940fb4dcf87520eac16b92de996709ec710938905b23b2203ac1cf01f201d46594dcb8aea168a0ebc38d17c901d634d81d71c16375c6e581d7013200f407082090586076c3be873500ea373a6ebcdcb0d36075c6ef8e97273a375c77a847b1e21377e9ce8e051bea375c23b8e129baf0ea41d5860905aa0a7a6eac0990416373e0768dde9b971a6c9ce8eb91bf232cc23d80e104f6372c01c809927123b2416a8e8d0412076c3be873500ea03b46e7407580a2050403a4dcb854e0b3c9c44dc98aea169c1c0929e9957141428985bc902b0ea41d6823683af075c34dc10304ff011408f41d783ae00f404c820d273a0ea41d5827f1c0a11dc7098609053e0a9c16a881d1bea1ddc39180990a8e0eac1d38a61254909fe0eb869b090600f404c820d103a4e741d483ab08f23bfc304829f05aa3a4c13f8dd700a238fa13fc7770e4602642a3827f0ac91a6e0eb939d07520eac15382cf053e1824143c4791dfd075e13d83a90756075c15392df27120b3c6fc4229886637b20ebc099041a08a40eb8e551db908a61148dcf075a0e9c9c8427f8bc20eb41d380ed04e908a63bb87230efa1cd404c8547041a0eb41d38051006a4cda04cc09904fe372c1148cab04324ddc43d8dc8813308a4655869b102a09fc6558dd50452372c29481cf0132108c6558287103a1dd43be87770fca1cd43f087231bc608a46e585291956391c6e98de51d61378e1e793d09bab21ec7424dd38a8a014c9e24dc78efe075a40ac591102937160298dfc902b1bec37785f51b89163e03c92ad0ac90d1e39f881526c109fe70b8cab04fe0d1c9e88dcb1956391c7588545045214a410c8053278e07621a3c27f1c2e08a46e58529068e08649b98de4868f09fc70b82291b9614a4655834703ba0ac42c743478452372c294809908464e8a13fccab26ee385c1a38cab04fe08a46e585290132108c72383cf0fb248fc7128dd31b8e09046f184331baa025c2bc8439081538963f1877f195609fc70b82291b9614a40e78e4704324efc40e8e63050e09049dc4347995609fc1148dcb0a52073c04c84231c8e3ac472f824126ee3b146e78433050e086475a881d012e) (ReplayFast.packedGroup 6 0x4f8e21a85baa7c3118424653df896636129eec15304f64ae29e2c12b064e4f149b453db896a3b629ecc13308d94f5e14992b8a7ab067418942f782560bda971c37d25c54f4e96e8eb4a7a3191424753cf905621729e6c12b02954dfe029937f1bb54f2e1ae81a8a7930f6c2ef473d8e7a052a9e3c10b03514f0e06993c290ff21fc3e753c58b52053a9e1c09d01423ae49c88444a78305a40b0846ca77f053c2d48670a77b04e41884dd79bae1dd29ddc01f01054dce01e93729bab152c6ea4127824e4d8a9dcc197094d4ede0cb84eea76b06bc1c68842a76304342365373a6e63baa1cbc15919da4bba0bbc17702f605e20bec6f30dda0e5a0a8c67710c61d6c0a6c15102fa05329d7c18302e54eb669d8d09063e2b42857c425215d4e9619d8ac2a747299c0898b0aa74316642cd8d6aa707019c93b47318e6201fa031c06327054e7e2cc859b182d4e760289354a72f151c72387818f0215929c8c06509320fba9c4c72f00f14e1e00a801d010d031e00980c6a70b10a441b5383860208129c0c7b526c542be93a90aea6ff4ab403c5379804a02c2974c1ab25d14dde086846ea6d3191c33a5355806e01e49a9c731106d4cf62189274a677217c4245337974e2edc1ba8ba4a65f027c05a52378f6648da996c6230c4232a297dc2fd25ef041c15052df86d6059405c4e759cea01e296bcbb31826167461952bb8496391a957c05d07d948f62a38565105a20cc91287e1247a0f3a955c5fb01ea0a426f6cded079d4a9677182871c8d4a065ff8395161149ce1688368a4c303d474c5259976e2bfc1c68ba6a46f216c3385191803a08e2788c0a704713a6e3818e9a9897149c62541ef8c0207ba2e1c3c50b85172625885c890ef14b443b4e81825e3a02390c5230e4138fe1618e3e9e1b1c049aa4e7d8a5239f2782c0ed26153a1601c8e848d230ea4348415f8a5a057a43ec52310f9392e1d28e4a9dff0e949394eeb8a6a3baa720c0351c81100e109840286b30e041ac4ef985c24e1a77ac1af25f520be0e1882e9ddf034c9244eeb807a0f3a773cee71dd625bc1b988ee9dd70dd41c688d09dcf25844c4838111a53b8e29388369dbb01741f992aa9db319749404ed78c120b5431d42f78c8e0bda768c06507d53b262a683ec80c301840d44e97813208341048e969d834cc41514eb981a606a275ac1b3029522e60e483c90aaa02ea45bc8b71172147a758ceb1023204545494eb19496045c59c4ea98baa147a753c6090c693a9605484d3083d3a8e04f823a9d431c2c3434e9b8d2e4bbc990887302f64cf274cc5fb051d0f4e21c83d29d270b5415046378c1218da748d3611d1f4d44746c80d10b53a1616181da9c3714ec70d4e8380664f6a740d2d7091539fe02181e29bbf1e9c0e2876f052215b46ef4e7d8432076a73dc7dd107a167a73ad2250e5d39ce04f82389cdf160c3eb4e6d80a24da2735c05b007e4642734c5730edd399e195814b25ba0ed2732c0472725398e0128015023d2d1e5a392a49cbb0124914486d80a221b272cc0fd0521393621c80549c8f151c028821303ed390629492589c7714a40ec4e398c020bc41474e3180924ac2716d3b326c138962c185b6845b14d41164e1f90be208a70dc2df03cd015602a854b07ad21a619d88689c33140c11d45778a0215da70bc24b01c209ba707c6090545031e00e80b0818b0314063871e9c1703249974e058e120eca700d31d0d7937f61fa80869bf3010c9584df7859e076a6fac6af02d20daa6f9c06725ed37be389868e8d231c343484ded968e15926f4c10d2569377e1a8823a9bab01540fb4dc58a2608ea65dc6f70be932c625d8cbc995b160c2dc4c6184ae4c3261fc239186f142c93b490f8b1a107a43ec5730bd24eb240ac54500a60f5a3bcc5451b891ad617d82048ac71a9436944038a8e07e21cec5450acd0e5e31986d285e719749a9424f87d20fc402e83fc845b00f40ee41ef81fa0ac414881ef03b908ae01280b883e7132c96041f1876a32e433841ef8f4e1dd20f6c1c103da07bc930416d835e4cea07dc72d00ea03ec74e816d1caa39720b6cdf702da3aa401e85351cea0adc40a87770e461de441e877d0fc20f0404c82410aea4e7c753820d0a8e21f20b6cdf702da11e42418ea31bd23ab20ebc5370c7905b66fb8e75056e0eac1d382e5069a00f404c86611d4e08342a384031039057e21485730b4d03ee396807502be03ec03a8e77056202641d483ab075a39546568e5e81f737e401c8e77056236dc17282eb03e607c4762852f048a20543ba877d0ef61de491c87a70ea220f40eb87c7062a03d404c839d06a615d40b68291051608b411886b70d6a17f417981eb049e093404988251bea064c0d580fa83e303d401c809903820ea41d583ad2716397c11f83530992243c6278c371d6a07c404b8cb1253d07ce6fc86b303e61b4476241f380720ac46db852f048a20543ba877b0ef248e43d387c7107a05b40ebce551cbd05b607a8099073a0d4c2ba822d04620a441cc839b05161684127824d012617f42ff870902da0bcc92e415f807a14d42b182a705ca0bac40a877d0ef21f8441e815f1be6075c6ea847908fe39fc74086070d0607cc65d863483e7140c29b8de31d0a37b473e41d7847e30fa0afc03d0a6a0a9c40a8779107a1dec3e387750f4e48e43bf8def02be)) (q (ReplayFast.packedGroup 6 0x32de7a7844d1f3e349463b8221196d51465ba8ad118fa349c1be9464a89730246038b0b14ce512c5ed544d8c5e3a82864c4e10be215f42dc80ef0a024f9c86486ed26c94f9e12f827104020cf495b50c98be215f42dc8633258a43249f382710bba504c2be92750b7252b419f83150c664f9c255944d159231d46998d0302562db41c49464a89b3d3ca3582eb28a212dc2355413980e300c2268c00a19317c42be85b90c66141496280ef01d212f426f946d28d64ec4176944d04e20cf4a1d90c925ff300468194131969432696285f10afa16e4319946b05da12f4a3680ef0a0a03a426f93b1289a08a497f94511e9d3e7e7cf82130432414a7cfd073041643227a7cf9f1e9e083479d84251e713d3e7a784251e995146a288213043241742129058a8a3514485684252149514610592cc9f3f3e542128f9ea89b099c2ee944d06994bfe2f8857d0b7218cc962946b05d609ec17683150de6177c1389451067a0dac0a98b0b14ce2f6c97f8c08a9bb01440ed525f80a214bc0edc03524be076aa6dd0a7225608fc8d64731906e00dc3985495847e4712309c1cd2929043e309810ea9b300e479254d78a5e076a87bc43921ed53562969282a9a7418c12090c8a6333e248e4909b235a00dc77193191cf953467ac82411e69420e88882412105533e6c284b315a14c9e37986ed0da605f499354cd8c6614f2a62d4c516ba31941be8d14a8971c14a2554cb8de61bb4369817d0c563aa2a64cc77298f113463a54c5a98a0e241b98c5aa98b2c941b88b50a987055c0b6545181a606e426f9450a98304542e4549f864e4d1a524ca49293d52fe3e087a31c1552f61b9838918b94b6637d813925b20bca68bc37d1a2d52ee086846894930ce452454b98032009c05c547fa8fe12cc2578d7aa7631bec9d854b7836606bc52654518df617542ec92712786111405c9391002e5142a5ac70907714dce29a9372829306cc0a454b385f21edc128533f83564cfa99dd33b0bdd4bfe17b81ab25fe4cfaa58c7090bdd52be0a18ffea95b1bb437b94ab8c5e1a22a54c221221d529e1108fe0a94b02b4057921ca88b2f64a2292b8969b2d346788b94a947045453e54a187920fdaa47c69902ae1afaa00c6f302c2523c1b646bfa8021afaa4fcb4d063e295a9e4d48f05494c9e31592a2a5334a641ba838d16b14a665ce83731a6118de29b8636a4db15349e44ce986f249b467492988c7318e499347b78f461eda0bcc11302f152762be85b4a9373ffc8a282b72101526636d949790561aeaa4ad48f005d121608b86230909043e087846ca8df0a4ca378368a7734ee427743e787ce01a2a49c019004e02ca72cc5fb1cb1524625e936ca81b1bcc37b940c9493292c1908a48a91f1bec9e3c107278d523638483b4a9171c1c1da54438792510aa44c54d07e1521e30482a0a8870f2ca21948581a61112a41c53510d95206296842b273951fe56684ad15a551f601282a28bbf14042ef4d1d9aba2d9c1c08d1ca8a305ac75c4179870a514499c81788bbf140c2ef547b8a5a4d52a21c50f2885508e0d79422a8f325d4a3bc8d9070a251294ec609253951d604e809b035151ce2c38238a8e3029c0d4546f833a0c3aa36c013003a02e2a35c0450172009408f545d864e5172a34c339275d519e19c94668e771cec3a946398c724dc2a33c4b32891512e259944aa75f0e2408a93aea8970454a255465822a4ba2a0fc12d0c8a12cc199941ea89706ac37986ed064e512aa31c645025a15ee2bd8674a8c304545ae545d8dfe5172a2fc4b3283d51760d584b3022a18749a3545b808e022aa2cc6f30dda10d43695457870a4a62127c24f07e9515648b89150a3d514e0f59362a8a306bc1c283b4908706bc1c68843197250aa39dc1590e75513e28685130bbd4ebe0d593af0769513676482f2a8974d1c30b86d2a89304540d9838d10864ebe3e887d30eae1d949d753478256191c9f94c4186561c6a3e2c19709490e6e3e2839a85330a649a3436f86de2c741b98c4086df0e141b78b20a88f0c3c186813524ed3c461b38f1106d151160b28238a88714542ef544189764d92a1fc57d0b6d50f60e481cd061950ee2c38e72a75f4ebc0a554398de61bb4369480989664d842428809101d50de43586bca86b139c96786972867206441354318afa16e2a17c03524be3902754c5d91d5150b6597838d194d50ae37f861d0ce150a600d80290171509e91d811ea84b0e4c59154238e0a18742cb838d0d864c741da542198fe12cc53e541f822e18849f947838f060a42a0ec3cd07921282452c8a3114a147aa0dc69d02ba13120a8c1170abe1c14259862102a150669f48a770232291233bcfc11f8610a47e446738cee1b5c339541786ea1a64a0ac61d0d79037e06f81a8a82707ac96653d9894e4f642505411814608e2a07cd890c42335a6cbcd970c423372a06c4db033a12a2a05c69702b2502635e94018ece05ca43fc6ff071606cc43f9400a80f188c38d54058c46414293cd27925dd500e3df876aa8030e2c19c8842a7ff18749df53fd988a0cf462953fb8dfe187436153f9872a04549f853f790564bba9fac11502ed4fce2bd8670a7e316740bb87670d8532f625a8cbca7df0a4c92953ed82720c4a9f5c12f09192d1608a811716894fa608a811716394f9e37686f706861a229f2c3410d11) (q (ReplayFast.packedGroup 6 0x202a9cc5e91e2554d601b953509d254dc22b87f90fb64a3c9628f16aa6f012421292e11de154d627480e11ce23c4c77187db0ff2115496285e91e2d39c621180b682b73abc11f92c71ce1024e91c80930462056c38f55338c020a3aa98c5730819164e2a380510fb2164c91281f880b3174402c930caa5f1ae429585a08f1f07ac9b4821d0f1e2192a96c3ab0ca61bf2434c1b100e621a2487c0ab121d54a60339528aa572a540398a18aa5315541f6540fa80e503aa93cb0b00e62932a03c61d280d182e307860b0df95496775951d08a9548e13e8ce8aa4306ac0d689deaa3f1174a8ec7fb0fb9546e30286030df905d60d6839502e9546634b86baaa2f0e2c1db529181924a4292dc115095e052c92d848c82e705cca8ac7610f9e0ec2326c64f0c9a147aa89c3d1269554462c18ea2aa1f1c4c959864d0c4e1a22a86c645096219d2a85c3db228e068c2245509825a191438383b90fa21d5c408885f1d6a4d8423d8670a7a304b425893d08dc31c14a8485ef0dc21b74336949710b95426424885f0ce6541e18a929480ff009c20f407d8e1a17d2000c07f000201f2a82c5510df9540e310871b0c4630d2a80c1c904c953fe2288ccca54f4a9c13254fd836a0eda552c537154a16daa73d4e723e1245648a8917005d53ee280850b0b6d4d36839824321314d2602e80849c0306b41ca839688330e1c3818e0126990d6e2c4841884a715fc2db41858de61ba42fa417f869e494a0bdc37104421c242e3817b04a605fc0c2934882f71e7c3ce87bf0f9a0d6c0bd92eaa9f31c5427754f786ea2c1aa7acb611a320e046a74be596122ffc1c08be4a9e70dd45cd53b18a6a4ec2a6ac59129a94a7616c929c85ef0c9c17b42998d5e0a6273ec0351cf9510638a9440a77b19749de53838aaa4e0a67fc1c519fd37261218dc8a72b0e949ca5335875a4cd2a78c5dd0ba209c2a58d4f108b933eea5894f3064a0cdc67d54f39a160c7469e54ef8da20bb29f3d3e729e653bc6a254f3866e0cec55d54f18ff220ea8bcc42722f153be19a8adea5c310c497054bd98ce52f459354ed814e0d74085816aa9d70834a734ed987b63b6296ec867204e11fc2389044829352d496e8148a9d3053c96e83b0a55f153421d92ae9b7314d401e8db8a9cf482423c904e9f8b11dc2418fc5041a4102a72cfc1041a4b448f84f4f9f8a3d3c7e54fc588ee120c7e24fc19f823f4c106902882fb03b40be54e3814210cc05c54e185a20c4aa6fcd251a46113469354dd96de2dd42268b6ca98f045420094c388c240da2a7c54f0401213e42794b4a9632fd4604832117b552b65fa8c090672299aa53c29317b1444e2b985752225514663b94c718f94416294805303b53ec65d38a5b06722ed27aad1051f6208447aa51058436083c88253c9a792441485e820b1f614f269e48f43041a3d529e4c2192791213e42794b0a86330c45fd833914e14eae2ef9430a56f025c9d550c9836e4ada73ac0511ce921b6966820b10d942de1e483f88e671ccc1a64cb78a6242fa0beccb702fa42dc07790c8a7cf29a460a833917ed4176856821320b94f268328213217943262e883f9079250e48648021197a5222803d001201e11dc80350b78be205f2558c2ed0e670bec175417d82fa0ff465b4209956208247a08f3104223cd2104c733042e08247a947338e663dda558cab10436083c10a906282fb13840be4ab195624154109908a9563086410590da82fb05f485b94b9285218ac7548ab1196d3e86212842b1f414ec6296852721794d7e7e38479216549b6294852f0a6a47ba87cc42521f145ee2a79276a16f50e40be84e128611cce1068f4882fb1ccc0be50b1a162120c23c9196a163460c23d917a9f870114a134f83a1ba09048614f299f063c9479484771e5d3e0e7c1848308f23eaa7c1cf9908f63e427a7c479216d3cf610594dc9d0310aca3d422b802e08aa399ccb70e6617742d983fd15630fe425a946d29111cce65b83f907a20ff4255850101de4f9c074850301c249b413885df075e4adc21b843b062a0cf439947ffa14a41641098f388f933d841068f468e671bcc319932b0b664b1428285210d660a9c26f93b128d60bac9e4835125be00c4399881f0ffe0e643e487c70ffa1dec22b81dd1f85207e40f8f871e6e08347a5481f903e42641099056903f082c10c90e48fff2ac47a784570ffe1fe43bf87db079e3e6479c881f1eb92ac67cf823f10d91fbe3f7840a90db4b3410990bf25a23f1a399cab10e66296c5d78ba317562bfc5d8811508c23a047e1886d1e512ac65588f8b1f0e3cdc7c18f811e963d6c40e8547037e0f1c2fc857926bd2ac6a288fbf213a120c84847338e6642c45588f3ca16308fc7b28f1d09063d72399d451259a014403c87330ff6115c7e1cfc3214342847e0847b21513f0e2128fc3090642c2a28c1db00a24b3292fc20b24bd512e603844d180532de2708cb6a8873dd4844820b21b143263199442996f32dc86494b928521bcc37686d302fa510e3158aa6a64f0dcca614cb7a19232dca1494b9264d32de37680ef09be4d9486480e9288632da764c5d524e2521265bc4ab0de61bb437b94b928da50ec138817d256e1b4ca65946b24de0c54341833d1dae18ac93e8ec9097a07fc5ec93b1095204a4a259451196e32d45b68c751592348c08a837d294d) (ReplayFast.packedGroup 6 0x17e4231847b01e6385222ac5e909d21152239c5e92a71116e12b938287ab010420481051d6610242f495390082041429284e9078615146e087e90fca1f9c3fd882d08aa116c2b0842301c20f5475d8eb7014238ba1eac5251d6e132c6f1810f0ada39e430c81c50ee107ce0208409020a07cc75e84731d7507ce20485e907aa54e402081051d6e378c28981f287ab01042048ebd020b17a42c8852508561d24a92953908fa1fdc3fc87e50fb63704241928f106e11dc0188e03079602841ea8e331daa38246ee81051de50f5623b883707aa3b4c6ec84311d9d3b4e2488ed2820b071c082805d005d3b4e27284e70862132c6c843d588ee0f547694409808210247708ec6881310d42045535808e02c26b7cd99096a35baa71c5810a3d2a363fd87e888132a3420480411dc311dc77d84831909102602080eb08121094a9a85810452137c2de4e278be21bf2204c04109d2102422b80e1016d102629284e909ca1fdc3fc923f0fb60f3c2418031000611dc20494e31c07380c7704a8d9d8e389c546554385ae489a713c0eb09d21394713856d0a1615f42c085831d6e398404b840f0fe21f9c3fc8dc11d6613a405b946d01c24a5c22d83f10bc212d4aa0c5bb2a7f1c3c9b24e2789d2139427385b90b7a1c6405b9365096a137c6cc82291ba3174494b4a8d9d8e4b140208e232a7a37447138e23043200d4020852509ce1dd43be87770fca1cd43918dc11d662a3475e953f1d7612446b18df31c92151c028856508a601e2a9fc47b28d637ea546c041090237ec2398a8d1d7554f60768088aa7713d42cf553989d2109c20384552a6f1fe43f852af8ba23b7e38985f49dbb1c4c32886869d3f007c08f4c85951a38420adc4e902b5320e38c85f481ef03842f0827881d703ac07b8ec2900737ec3cbc04525c103de02080eb190632147638503084e3adc6f18ebb0846028407b88030ff213a42f4853d08b6011c3cb4c859d3e14e47118423059632146e88e4f81da02da642c5391c463b0c281852109d2139410c8e7d0eea1ddc91f88010e463b7475b8c8508a6159427a8547081e392404b87d71cc1321676185391c4639f43ba923f0432140c29084e909ca3cf40ed8e4900161f5c727840e990703ac02085030a423b7c29c8e231d3e0b2c21a8c83047e02dc73080e101da1f5c6e88f3d1c91320e27484e7190a31d47658c829dbb140c76e4769842e1da276fc0eb008213a47638edf0fee1154789c5e91d8538be059847b1c5d3b7e281923f1002101c75b8edd9bc603dc75d4edb808601741f980869d9f0fcc6b392af1d5f13ac2fa41f3890211cc6fd81f31d75390e00a80809c5f01146fd4e279cfa0b2c74f4e078142011405a4deb88661fce05080b48e9313a42158ede8323124423340eb808211dc020819101d61414281852109d213943a485391c5e378c715842508fa38cc6f58e271b821fa43f287f30fb2102400183ce9bd7390c2418dea8e9301040c885030e9210ac2128eae8e93381c6e0847d09061d22703c5030a4213a427287e90fca1fec3f987d908aa0f3c2f4800308123aba3a4c50509d21d2422a85e91df638447838e431db51d2628285030a4213a427287f70ff248fc3ed8ee3079e000c2048f130e92381c7708e431d9d381e2818de31da63b746ec40eb8082073c29e80eb084a54d423b85031bc64b8402284831c0d54d623b8f179dc2120c701ca8d1c0503ae77880ea9bc312d49424191808206446f04f139c06378c703461b8c361dba6f0cde10a4211dc77b85051e264b042418e0c9e2713a42658ee9084a20dc3ec87db247e1fe420384571e1e3bc60708ee5886a02da0c8c0410322164429e8043090611dc7068dcf1ded3b2e1ed84b507e91d2623e8ef303e63b92372c24b04e5064677884771d9603aca92806b0dca06040c886d90bde21343a480e69de33c3c29c8e369d9710942818ee91bc63bda757ceed1bc63bea727c5791cc103de2fc84e509ce118c07980f71c2b09fc6fd4dff813e00ba1eac483151a37fa020c3d500823854765842b084a3c5c77885811bc611e4780409b8136028422343d587aa3b2a71ec4e909ce300460683db181d101e27484e50ae6101a6e0c4e909ce393a1eac0411c2a0f5423f8f0a87ab010470a803b2a6a370427487d90fc61f6c3f2877f0ff2115478984e909ce17a478b92c51c7a3abc6f383f307a93abe0208e151d5e39f26e0cf1309d2010470a803b2a723c2c6e08521079e1f6c3fc845701c211542f48f170a7238f4a9b8db91d5f0b247575537843254da742c2171d0954e6020847f1c2954de0448de69b83010470a84791e0213a4a9b87db0ff211542f08dc12a723c5a6e0cdc109ca139c21a8d651ac6133426f84eb0926527437e55378082385401d9535879e149c78952318086021a020c0411d953b7e2f4845487ab393c76f415b9ace358438c923281d713a4a9a4041a46238f40208de709d203ac77587e30fb61dfc3fc84571e2603840ad8e4081d71094778842b1e2e0114a71404181d601049188e3d09d23bac3ec87db0fca1fe422b80e1010213a4273804b00ba0f5476f55359dd6547422b40eb80823704211842b084a3c5c7788581014249d405980d301d6509aa92c4e92a4948c6a9a8de71e2654dc02484e91bf203b478b85e908aa1fdc3fc87e50fb64a3c9188edf00ba))))) (q (q (q (ReplayFast.packedGroup 6 0x296284851b0c6901fe052807f0956010426e84b5096e1054217840709421aac2248491092e06941e387259b6e10ac6df46ab882e0f2c0208319054e174421d8e290d5618d429085090a761afc26587e909ae16fa35fc0410c2e1b8c0c0818d0db210ac3a48eb31d86388c5ba8ad11b0e370408a93f327f21fb419d8dc68d5710ec2e883cb0082185c3718181031a1b6428d860705e61fa42df84d70e922dd45688d09022a0c9c9f944d79df63b1c23c80451c2112862238d05133e1744a4e84a0880f01fc020842f096a029426e86170dbe06240c086d9080e111424880eb093911c69e7866c880f01fc020842f082a029426e84b50956185c36f818903021b642388449080e12766b58b6d1592348c1c0847399aa4bb2238c04109ba185c3718181031a1b6421d8d6b16da2b2408a946727e634cc19381bb25b2340a217c4df0149105605284df00fe029402084dd096a12dc30b86d91ad22ddc5698d8927f231fa203c4970876499a0d2c5370c6a546c6dd8db708f206921e3c4d10df9029603f84b500fe12ac27284b71b022b3c0528317862a0ce43558d38814b13946c080410c2e1b8c0c0818d0db202920d2c6070c1217dc27284e7074e0eac04c8dbb1b6236bc07e84631df2201c6d987b1062e38e2052d3f3022a2dca03fc041014a01fc37b81a50c0e4edc25241a58dee50749ec83db0876174402084e5078e3aa429d8537133e06f42038f131afd01fe052804109ca111c22481a507b60f9403f85910bea4d9435f84e1250a13945678d3916e635fc6c181150bd2519c7068d8125821f121e3c4e5132d01fe1e58041037a14dc2c0842f00fd06f67638f0708fe11c470892c11df5056e1e5853729c5029602080a5088e056c08281a509961f141a441a5aa36181c0d2415b814a111c208844907b6056c1e38041085606f21e3c44907ca0f6c223841508220f2c02084cb131a147c6b281a58c06069425241bd888e11241f283cb1b6e546c6b292c9039206f40e381cd1cc239247118e790aea14bc1e38ebb093a135c37e43c789ca139c1e3860101fa118c39284ff0a8e3b0a0adc0410a6e17d4082815b1d7a3b0c2f484cb15a21f149ef415b808214dc082842b02b617a478184cb08e23bda082cec71e0e11c42658efa814b041405284cb08e51d262158f12814b010408286070dee50742ea85d9014a147a239c0410a76267c64284071d6e11cc76144078e92101c7748e2b0bd254923a4d23f0fb21fc43fc87491dd638da642c0410a6e3b1c783847f1909267e02085370d4f3414250ceed084a3b1a082c6f7133e1282052c0a508464d94a4940a5a76e1bdc8a384dd131901060208105014a1a9a6b2c7e70dfa111c32a84150a3d3416213842b1d6d336637686eb2a1528d60c4818109ce350c5be8ad9071a3bd499c92ec82c7058c01746a78d4e3c0a4cfc6f308764dac252481b833e10f426d44a1894612840d186f708911f16a7c86510f890ed698f83b490074ce41da407f80fe147a400d28509ce13946a88b91071a20043b087cf1de9200627284e715d606240c092ec8ff70e340b646bf9afe35942298a2e8d4f11f4761457b8886111437b8465834612a2075c16926250296075857b09761fec05281f389be1a9a052c4ed0af612ec07584e7159a03ac2bd84bb0e2a1fec26e81f30082188c27380a508ca185466c41f389ce2dc2052c57b09761fec26e80eb014a010427381f3071a34da0f9c1150dbe06240c086d909ce1afc6b181f3084e3ada3fdc57b097603ac1ea461586860efa2bdc0eb0956041402084e509ce18546d28aeb0c3a369c3878b91022a15ec18a83391aa21aae0dd83be8c2b03ac02084e709be137423286148d4f139c6be46159b2618746ca40eb808212d425b80eb09c2139426e87fa81d712d4075846509ca137c6b24465814a04140208ec303e711dc2128f1681d7010425a84b708ca13a440184e50ff6503c05284eb03e6206c07544659ad218746b540eb89d2010440180a50c2a2004075846503e61a9c22186ab07ca147a401cd730c3a35d2353c0a503e6110c24b86fc8c2b0f341e48993281a110a232c4e908ca195435386150dfa0a5c0f98d051ae62b2c6ba945d16dd20064d1861d133d1f9e35386ab0a3d07ce08280eb0ba252740f98f0e8af71b8c0c0818d0db215ea22ac0d3089110263058466814b010427284e7014a102426e84e11b4e18746d284bb1aed1026082804108aa132c2044455814a041427484e509ce36446cc84ed15d62e4408a84551b46114c51a80d31b7a3f0c7064455814a139c27284e91b3217842e882290fcd102677b84771d850f5627284e71aed029622a83d50812010427284ed014a02a4400841e8fd31bdc21d84a8814b0f5420480410fd212544018421002a02942418dcf1b5e06a2401c7e90922200c0d386fb0891200e1ea87e9092a102402081a9014a33d42728801896a12dc27087fb9b0618746c043d5820a010426583d508a91fa60828ef708ee01022fcc0190056047a22ac1051d8510262c28589020a01042758dbd1d861bf424983d588ee3bda0f9c42b1d8504160208409020a07cc1ea84550846109c75b80a10ee217e475d47e789ca139c7578da28ee312442658cf50a26119a2fcc10508f6200a22ac3d503e60104204810509ca139c2398eb708aa1fdc4008ed31d76) (ReplayFast.packedGroup 6 0x33f2217c07f0e1e1c5402084070c2e056c38e84ab03e21bac376860701ae0f6c272842f1a7107c637184e503021b642738da71aa23694231843d03e1101e03f871d0e2a056c203843e88c71394273838d1721110635e931d291510fe27384e51b4a3544575843d09660104217c6170dc6060436c8cf6880f01fc38787190e2a056c02086070dda1bac06b83db249a010430b86e30dbe139436c8d811afe360c6838acf064e12cc3388f0310ba17a4a4b415b80fe13ac203807f00821b3428285130dda062436c84e70e321c7426e85b502b6110c22480d3085e10fc6a987fb172510fe02086170dbe060436c84e7087e2df46a1838d076e4c74950443f8b2e0412217ca3b1b56114c6ca415b89ba01fc02086cd0e321c5438e84070c0e1bb4374881b088e144c28285b50082185c36f84e50312060436c84e7085e041428985050b6a0104303861709ce056c2598ebd085628d46ca415b89ce2bc4529815b15b1101e03f80410d9a181c28286ed0dd21bac06b83db1036111c20884eb249a1c5438c939905b70414203842b0e92533c75e40d788ca1122059c5370b6901fe27284e700fe02cc06b84df1721035e06b80b300fe010427284e709be138436889bd13763644a65843f19c5035e05980d700fe139427382db062a137c94a83d4887b139427383d59aa20ce457542db81660b6c26f80b3008214ec29b94cd01ae01fc37184e50302063436c84e719c6517c57542db8166035c330807f0082139427382db074e137ca8d84e10da218ec6c8929505c22bac08a843c85b702cc03f84e509ce0b6c26f8d5085b71b8c06b86d90082185c03f80b305b619c443287d503020ee216dc4e509ce12cc26f8aea8167139c059807f172e035c02086170dc606040c686d915e212cc08a93f3062a0ce494a8d568167010406b8661016618d430186070c0a17dc7538319054e01fc30b86e30dbe139436c84e705b613741ea844109421744a4e8b930b2e114c35d8efb1d0e27d443880fd26ca217c23184ab14a619c440383270f6254ca250c6e30db2139c37e9267074e0eac0cd8b5516c62d2c2779417064212ac20bc87110be50aa1eac04101ae198405986350c06181c30285f71d4e0c6415384e509ce0f5437e8dbb1b6203f423188070f620a441c08db487ab0b6c02080d70cc202cc31a86070c0a01fc20b84ef032a136c21d83f507a912761908842882f105c16d84dd0ba202cca4e804101ae198431a8607063201fc30b86df0312060436c84e70fe21274a33847307020a6468d449d8082185c0ad441789560b6c26e80d700fe010430b86e30302063436c84e7093a1fb456c42db8082035c33080b30c6a3a9c03f861709ca139c16d842308821aac27784ab082e546c2e88da3094e35446118c970abe166437044178dc6139427383a7075602646d88d511a1e0bc442142db89ca01fc2738d910082035c33080b30c6a180c302851305b6174437e81a70e4a08a425042db89ca139c6c880411b4638a42cb8ec7084a49c477640b3808214dc91980d700fe139c0598b97172611042cb8f0f0abe2c42059c7e909ba010429b923301ae01fc27382db1b2a36ac578899f0e4a1d2408a84170996041405984d7087a13b4069942685b7010429b86610632185c36f818903021b6427387f1093a267c26584d309a2056ca33811508e610f41c082db06d2346a0adc6df0312060436c84e7157e2bb41c6859702b650223f8c0410c2e1b8c0c0818d0db2139c94284ab0fda2b6457685971e1e157c53647ed822a541c9f947e98082035c330831900fe13942738da7094e3544575945d1a1e1afe19e92948d57139427381bb1aa2129ea338aea893b350c6ca946715b1110627284e7172213745be417982d203ac2358178887f0464090843d9c2210ac6fd41f382d205e6357836882b73bec23c8ec681af01fc02086170dbe13940c481810db2139c06b81f309de4a149b28199033610bc0ad880115d635445c88da70c5e338c195817882b701fc02086170dbe062436c84e709ba137c21f815b14a62afc4f0838d19aa4dba0adc07f0082185c36f818903021b64273843d11c62df45b189f508a610645c98b410ba24924314815a887f01042738d95138228ec2298dab0ba24924a8d815b888e0f740ad85f4887b185c239838d072a31aa217cda515de35545ca84df034a36b20f9c4e509ce12ec6d284dd1b26137c2738b9515de185c36c8dad27f2326a06bc07f01ae0f5402086170dbe06240c086d909ce35ec5b88683159a07cc239838d252a34da1eac0410c2e1b7c0c481810db2139c94284df1a6e2dc45668d7d034b0e3423940d787aa01fe272807f0332035c0d284ef096a12dc6c04415869217d218bc5370be9069603f819909de12ac25a80d701a6010430b86e309ca06040c686d9159e28bc18b93bf00e6301206bc07f034e066402086170dbe06240c086d9034a546c26e84ef096a12dc26f84ab069218d4290853b0bea035c221899f092e499c24e40d780820c6415380d701a610f426582f3080e02cc3a486bf1b0902ce26b80b2880f35ac6818ac916da51746b443c7877232e433741a580fe068c37b8441094e12dc26e86f700fe068c22084a90082181c25384ab087e066430b86e30302063436c84b509be18d44cf8ac91ad22db46b5811528ce4fcc6998315077d)) (q (ReplayFast.packedGroup 6 0xa42556c42723b50b8e1718acd155a0b7c8cc847f20152b3623e8483208d2ab6827847f24190b8e16e82e315592b067e382b320f92abe01d83ce955b466423e91a094a717ec1484a518a4e48f2524c5270a8e37b2006c353001a08c251cc5d1291128d638a84b726c9211e42385ee945f2ea4504807314f927d632e93ec93e72d1c77149c18996043a4ddc3db08a926de2c484d1083d02ae055858d0471267e305846c86b713441ad42b985720b2c1678fee91c7238c15b82c922a1238e80f82b11ff922ce1539502916312b433a48af8486169c916929e90bb140c289863c908703cc236481ba6620a92403c25d24ed127e24f83f0900306e405092970dda1bec2ec93c326c91fee12b8c370fad1fc61d1812b0e7d1fbe38187ed82b205b214bc65706220c4c14b834e8fd312ec94247e7841e084c33a474989564a12124c59d0491185638b86148e7708040ff850b23211c962198e068dc708d4051c0a328e10a362fd835305191b86329868e8dbf133423346bba01a11e48c046aba162401a353c61d17ad16d6a038d9689b7043c17944d7916222bc01744a7829a12860d98bd4893b197425e447581fa54ca239c581083d11960d99508829304ac0d98148814b029417344638b324c8221fc52d0a4e14c4908443d8a4e32da217c3372749101e57c83351ab50f562008e9a878f0f1c6c984af15bd0f1e25684b315b10c8628a85070b690b6e0e5950083e30eb438c85d30df901d60f880751cee395472f83531d3907c616d809907520eb40f88cf285b70eac1d48c4f03e33a749c78e21048a08fc762938b1cbd06f62a38564834b0ea41d582d3053906362ba85a6831300747214181884a1fbc77541679bae07620b1c6d70daa118424684c51032203a082c73b029501fe1d685db0df90106274804100fe13940b184e71add010626e816300fe010430b86e30dbe13a40c48181031a1b6427384df02ce041425b8d6c820b010427386d9031a06040c484e90dbe1b8c30b807f02c6137c0b38b6f02c6137c16d804109d21b8c03f84ab037a07c4753810515d22b9c55e8843093a0c549298aac820b010426f86d9031a06040c484e90dbe1b8c30b807f037a07c431a8319020a0694239829929e904166d08d4f067204120dec16300821b640c6818109d21b8c30b807f09d612ac1d383c7037a18d4a8d8321016d0f1e56b87ed1b190c86133826d289d0b6e02084e70db206340c0818909d21b7c371861700fe058c6b68167895612d425d8d9d170e2b8c6cd87ed034a35220b1d28500fe010430b86df09d213940c481810db2058c6a582db02ce367a16dc07f008213a427284e10da2362c93e86a682cf2b940d28b8882c74a1426f816302ce07c603f80410c2e1b7c274818903021b6426e81f1037b140c03f933d133d059e020807f09d22dbc1fe806b250a2d842738b870c2e1b8c0c0818d0db229440b3924d0f8a29245c684b3277d059e03f84e902c6132c26e899f16f5058e03f804109d2139c0b3850d02c6065c0de8b870cb22dba0dec4df250a01fc02086170dbe13a40c481810db206f432c8d751a6a069456541bd89be4a1403f80410c2e1b7c274818903021b64273832082cf137c942807f00821b7c274818903021b642738167037a35245c38d9d0c2e0b6a0dec0410c06181c302851300fe12940ce933d09b5059e26f928500fe010430b86df09d206240c086d902ce26dc46f88b3034a25e20b3c4e70db206040c484e90dbe010403f8167079a137c3f3851f09ce1b640c0818909d21b7c020807f02ce058c0cd92850c2e18d438a84cb09ba06f40f886a70afa1bf432883219a92367416dc1a515c507c66a08d8f034a2b5a0dec7150372066c03f84e909ce2e1c4f98b7b0ca2114c37e85cd1715059e942861709be18d43e28d491b3a2b8c0d28b8682c713bca7c86cd0c69056e0b38162820b045425993f281af33b435e407f80fe13ac0ad84dd00fe1c7438780410c2e1b7c0c086d909ce06f40f880d71a8636545be838d1ac611041fa83371c79035e0de815b09ba01fc38e870f0e321c5406b804109ce18d4714899f05b636ac3a4810485b7010471484cb0c2e1b7c0c481810db2139c082859708562e4c6a98ebb1d7a0e3423a940883e306f40ad84dd00fe1c3c38c871501ae1bb402084e71b5236b46c984530b2e28e494b8349020906f602080d700fe1c3c38a815b0c6a1c6426e8cd90e3a010471486170dbe06240c086d903e2267c26581bc83e32db46998d6b034a2b220ded24d05b5056e03f871d037a056c2728321087a12d40f8432180fe1c740de815b09ca139c1ea871d19b207c656783391a7106f60ad84e700fe1c6427281bd1b461c746a88321008207c429b8f0f0abe308a0dec07f0e3213940de8d7f096a33620dec07f0e3a056c02086170dc6139436c81bd095612d433888650faa34e40c086d9077106f603f871d02b6035c02084e519b234e40f88537037a0c8602086170dc6060436c85e9078d07c603f870f02b6198406b86350081056e03f815b09ca139c38a8da482b701fc272871502b633646c0415b80fe1c5427284b51b01035e03f86ed0dd6010430b84e50c0e056c38a870f0e3a101c25581f101ae0f6c6c084070082185c03f860902b61c54387871d095607c4272842f062a494c21f833906422aba21fcac1064e) (ReplayFast.packedGroup 6 0x18d4011850f079a04944678207259a07ac46141258252228428c8507134218d40928899079a0cf4355833b1185049636c88990252187428c8507134218d4016801b079a0494465837b25951b664d0812911e1058e4dc8ced13a104a644c83a1134221d448c815706a233f4016802907920f343f886e70db21c1438389d108021cfc676893f037626e426e80c902d6272c09489c305e6257c45f832711aa06ac08a873c82530e9c67e80230052058c0948cf68fe31a7426e89ca8dcf22641d089a110ea24646b783c907960f3437389b9089633b426e893f13a215ec4de89cb0b8e26fc4e146e79132268443a89191ade055c26e89cb0dce24fc4d684008dcf13a40ab83a107920f342e580c90dce20943e5885913860bcc4af88bf03561fc248cc3811132146428389a10c6a00b400d83cd0c3a047c9654875934221d434c8d77135d21d64d088991aee26bc37f83810c3a1af443588750f7a1f5477a8401126e4ca448c49c78c8a26fea198858936b06cca5a49ad86e605b24d0c0290036253e27080b891db11849f548bd887222f244cc5190a0e35dc4d684e109ba18d44e388ed113226fa476ccfd005a006c08f894f096a268245ec3c9206a11dc8104899913223b467689b508c2289449181151179248e1e483cb079a40dc21c902e9133248c4d689cd07920f2c44c9485089a26d244cc923135a22644e6492389c223b44e98923072a13844e984dd138e35ec47689cd124616641cb81ab117922662298898910f06ac0d888869adf0f241e686451add35f6197833b0e3535ee38086ff139926f627384e5137925de1cf83a512ed22a61e583cd115135de21194289aeb157ca864d73867a0a4c1744901867624024a9c3c9079a254c17989b091ab0f241e6812d025623526b7c64711a935261e483cd0c8a191c6a4495999fa0f241e685c9268e26f417989589adb0e343f74cfd99fa35b425788ac9adb12b46b684ab1add343e1e4936d1a1d33f667e84ab0a32141c28a850f116e12cc4df89951adf51046a84d6d895e22f268dce5729f9343e95f83f699fb12aca0e86eb07920f34251d3b709451a2e329868a99ef09b406f4a25805a006c08f498b8912008c00d83c91bf9261e329830c93030d4c1489223253d25f607584e292f70f241fa4977880224d2244c97b12ee5284244851d130225f447e9101041e082c17190b892fb23f410c821b042643644be90609303528447e8f511f5a08341088f3f12fa3dd2244d4a111fa26042448fad042e478479f448987923e6ca5083cd05e626547d2848912ee3dd419e833f0e7e22b44d081b30e0e28924c0d4a107920f34179899512ee47844c08987067a0cfc39f88ad08ca26824c3d4a1130223f41e483cb23164614a21903f0896261621c8992930323f410a821b217125f6283928705be253a4bdd4a11f2623f48f4821923c2428a4bbd4a112ee25ec4be8977130223f4a3b8401207e418410990b8930325dc84b497d9e7e25eea50894511fa074448b49778a0e006c91049758a5a4e120ecc53503b1258e9a9807a929f0f3481391ed1267412c23c920492271bc436948d592be0bcc4e148ab87920f2ca42473f99fa1cfc4c5802d00360f241e583cd09c21c3c26f8977130225d49b284b5290a22ac08f897d12f6531c46a488f89564b723dfc37f031d1cfe46a8cf7080224cc1d294291a1e261c68d86ff130a1cfc44788270f7e4ca4489488f89ca13744c0473f9ae633dc1e683cb12c603ac4c081591a1e261c37f8d1b080224cc1d2898509ca1b9c447873f129e50d44be494f87920f34179894f025622aa67bc3cb079a1a6467b4985880224cc1e483cb0b82172c221897a911f100449983c9079602fc0648985111d343e687944112e933b61e483cb19d92616a42897a880310046878267131635bc6b68985089625ec283851507920f2c48985b70b3246d421c91ba9ae706ac4554d6f9a1e1004133898b11aa0e544894d6d84d6343a200cd0f04ce2354225897b1a1e00b400d83cb079a1384387897709be2604200897526ca12d4455811f12fa0454a614d658572238a45dc303040922a645d80eb115125961e583cd12ca03ac4cc4d5b8b324dc26a9c195077d354695f94a09a93233c17988e49a830d0c94a4d1d8e0a21a62af88689a370f241e686470c8a253c179897c9a1f00a400d80b09a0f046431194089a0b194425b941c99fb0f2495f83f912e9112e2ee844a99ef258c34b80eb1301112e1e483cb01ba112a679c3c9079617442254ced8ba2110a66ac0dd212932e634b92cf0dfe187440b9436996f12e476e4c978a6e16e2642cc850596238a642cc851f960ad47dd4c8585660b3483f4c4f8d9e1b2437e4c37aa3a11625ead00b22fe11e48c94b9585260d3a5c8c37526e12e2e26686b0971306e4a7c4b878a6e1a1a5b8c57d0afe1bf2199c33317912a7e5a28a5502322a7a170c2e1069d2d5e68e8b7116ae0e346974b7186e653ca576c42b084e427a144c503051104ce099810d15da13ba5aac60708d91a3e37b86ed0d1d2d1e93693b1214e148c8524aef8c4e18b428f4aed8dd612923a0c74115da404423e901e95db11fc24091ae815302a40d44ae98ca219741a545638e22158a572cae5209211f48284ae588fe120c9074ae38e4606f202ec1cb00ba0f2401f8dfe955b10ac5564acd89f6))) (q (q (ReplayFast.packedGroup 6 0x39ea075c5470a5208342b340bd8c9e155a043d02710ce223c4994085870e2e12041c213259900b601b8876805307340e586af06d9008e136834c8037225448b882501d612ec44c91e1104a020c07580230a1e0f3447e89450e2a00b400d88a104260864455899300521a0c19f820520b2417c23b90668053478409483c90796421421c90868037020c4a288fd0036008c0438507005217848f0812901d60214104851d207e097c12b86532a5a21d42628252810b020c4a288990036008c0438825005204a40758cfd079a1a0c1a1833f1e521cfc4a88111029100b641280eb0036008c0438129079a00b47bb8fa71f2a1a0c23b8fb2805b020c4a288fd113204a41e483cb114222ac4c9802d231a10e48c3402da3c22094075802d0046143c00d83cd0d060cfc102811f10d9020e0758cfd0046006c0428489171235440414085805204a40758cfd07920f2c0428d05097626544bb88ad112604b422884530362264c4c784dd088a266405e810511b102161e483cb290a0a9c075802d0036341425d8995115a264c0918085022e0bcc4cc4085854e00a42f08519005a141c00d84df09ba048c45689a50c7a0c844c781170b2e5012038c86d1e5100a6042802901d612ec6874029810a01c41ec8029025203ac1e4895111263bbc1358993126a03242e581eb04aa1e843da93631a0a2652042c99d00e2135c44b407181c24afc85b801b0046038404283d900e200a428782050af633f400d802301c2021424480eb0d06006c01180e1010a00b41e6811f1e510f6647e84a30e7901c603590b70982008c014850f040a0f244ce88fd115a25441358071126a07ac1ec90f50432478482d43d9805225444ce826b126a07ac1e48eef13260f2c28a90f70a4e0f6228ac3cb087243aa1ecc1eb025203ac33085450ac220b494887e50f424e041ec44c1914222b2225c7130d0d0bce2308922805303ac225833f06820f241e682f3112a22644ce89450a0e006c910873f07922274777826b111200a428a8239207e06cc094802d0046006c1e583cd11fa265448a893513263e7c096838303a208841d889650fa61f34725879d2522084c85984c1215922260d9812919fa00b401180290036265448a812d1111227639f81b3025233f444e87d10eae22840a7812d13292286449807311f9227639f81b3025251e41d84899915a225607584bb12f522261c194e8889703ac412844b09762672225c88901d622641a3903f08964afc44a4899a57e068c67988958e7a23f4456889500e6224a44ac12907920f2c7b889851ee5222641280eb0976006c011808723c209ac81f820911f9221e13f86aa90eb53447bc482599fa262a3f8c64b11d915ee8f08208825315ec09488ad0e7b0f2495f83f88dcf1b442de457b825203aca2088ac89af510407544c58e1652aa246c197077d04a62468129066a2224251c0eb288223f2246c0eb02520cd467e80e1257e122425d88fc868f194c1884163817e4c1c0ba410589ca0412092c03712c503ae1e483cd01d6058c3878125096a128a082c115020904960b18d7709c2263a075c1631aee138409280eb134e35dc46e802d004600a400d84d7023e045449140eb82c613840758d7711ba056409289a909be26f444c802d004600a400d83c90796112ca428445126e225405e83a5035a135c0968346824b35dc90f80eb9aee04941e583cd12ce03ac4d5418388c212340c1928882c71464283863511321b9c39e88750fe2131423c84dd104a10e42bd88870e0a1bfc0b14887824a22641e483cb113a26cc4549485110e24044ac489d805a006c08f85190a0e18d409288990a2a143c1e483cb08c2270c4b489b111ca22dca42946728ba221c39f8955281635cc1c98946904b11e4016801b0792047c81a44c59132209439e83c910ea14642838635079a47d437384390fe215ec26247f19aee04941e583cd0fe113161e6802d0036047c822803b11321bfc1e491f508723bf46bb81250a2a13744508697113a131440b886b2a324a3c3ec87e5247e015495b92cd0fae44e2450c8e9022a22a244ec6ff00820f241e581590d2e23844508d4911ca110c9b085c1276520961e488750a32141c31a83cd23ea1b9c21c812511320f2c4b888f101d6272c0ac882490eb226430e88f1079a0f2c092897101d6272c0ac873d090611dc016801b104a047c491482591e201041e483cb0af626e44e1844b290a111449f889d017a0e940d688bf11aa0d1a39ecd77024a0f2c1e6873d0fe325f44b3473d8a32141c31a8899005a006c1e6873d23ce1874478811f117e0454812473d8a32141c31a873d07960f248ea8125113200b400d84dd0af6209423088e9023e1fc445448258a3200b428385150a1e006c472811f116e1fc608a902c8af70f241e583cd090e15ec4a989b911c2517445a473d8dce14642838635024a2264016801b07920f2c1e6861d08f625c407589cb08c2270c2bd89b9023e22f2373c5190a0e18d4016801b07960f3437391d723be11ec08f90228dcf00b400d83cb079a1b9c23b8483023e40da373c5190a0e18d4016801b07960f348fd8479023e40f220bc41727f51b661c4816c880346b421291ba82530c5494a873e824b04944d086d91132187439f83750a32141c31a83cd144a4b2a092c02d0036047c09483af0802232428c85071342) (ReplayFast.packedGroup 6 0x474013801907160e54469411d804e00644c4811d071223ba08ec905023a141c44d411d828e006470b40a58e0653f477a8884804f23144938019004e3b9c0e681c7122224343818ef50d321f4c3e687cf0eca1ef4415835925a61af408882bb0c2e0bac4844027924e231400c8027071a2442015c6010fd607ba013c0290032118c4884019828e073401581c90396006428e80a5004e23cc49381eb0e02074c1b388c50d2607b414189090726044c08e8fd083a7147401389270e02051c05288f303d607340e4890d0d3207b40e9890904fa433a0f6c14711e607ac2e383a5039207b449088a30abe191c9ab8e53238d009e052851d0a12145c013826d0b6e051c0e381c903960bd41fd85990af6089c0f5850e87f70bd405285090a2e009c13685b7028e071c0e481cb120a25bc0f58221218a432c122905285eb029428e85090a2e009c13685b7028e071c0e481cb05ea24140f583fb0a31128e862824120ad0fee0a380a5004e142428b826d0b6e147417a890503d6072c0e381c901da128c9e482431f3d0bd60e681cb06ce1a4c01482ef028e171c0e381c90e02166417a83fb0a1f419411f90ca85eb051c1d281cd03923aac873914f03d60bd493c88fe814b051c28e85c70a12145c013826d0b6e071c0e480a50052155c4ab88cd11ee257448583950e021664873909b041a1452052c51d0a12145c013826d0b6e02944ae890b0a1e16642bd40a5828e14742e383a5039a07244fa80a511e6249c451890d12361c0434c84e70a222484322882310be157c19d950c8a2307340e48510814b009c2eb89050a0e07340e380a48baf142428b802704da16dc28e81cd038e16642bd80a583a607b419e80a48af7051c0e381c90396439c84d912101da08847c4820b11f114762848517004e09b42db81471206273c48f851d03d6256c2ab896d06fe141a2abc1cd0392072c1b383650de24f5228ec1c70392072c47583950a33431482b824121cd145642392ee8a230d044c3450f92ba0dfc4a544a3838e07240e58f31047e3d1a1fdc147044e0e540f588cc8507146c28485170a222292013c027003202c2113c8f3072a23020f6c1cd038e0d0c33841d383a624244a0837f1291074e0e9837b072224320e9c92706ee25ba0a3c1470a12145ca5c828303a6099c27085b709ba089c1fd80ed03da128c4c189110b322622251c4a311d6273c3f789c489471c2425188ef0fda2722251c59908c723143f7891c87f7230448188fb11e6241447f81af08c5089e11383fb1222234c1be896087f70fec462837312190fee1b8838911a10b6e0da94b4850b27d425e41d383a6051c38e84a2844f07340e5836506ce067c37982da83a752e40a38285044e0fec01081d30a22135e25a9262894752e4141827887f7074c28d802b0042144427783fb09ba065c0cc83f108da0b6c37b84a485734a1413c428583a60a0c4c8889108a2266a141c1d30a36142428b81c90a22072c134826b0ba609940cc84e109ba089c141945511ae265c4b989a3072a1fba141c0210a2232f493142278042006404041ed838e07249e441d381ba177416d41478a2a241c0a3893106e20e2c49784a31279053608980730299051e48388f5114e14744968147057224bc44183230af6074c0a383430aae24aa0e9c8a7028e00840e3801903a6135c13685191115074e0a380210392072c00c81d3218a082c7ad850f0101074e0e981d511060ae449781470a3a24b411382250bae083431e8285050607b231ec1cd2299175e45381470042072400c850f111602040398f4a8af707340e381c9039642048a2910f0af6435228ec9070bae0cf449588f503a2051c287851c8baf07340e4830d06161bac246457b844e0894142828303aa074c0f64147857224bc0a3857b1255051e2eb833d125a0d0c49d864711ea229c18a8147057224bc0e381c9039618f413689390e0a157c337885b0f660bdc1a98f9f01da3d8231ec63d127a1384a49463d857218f449745d7839a071c2eb892b0ce317e4172463d8702231a0a3c1cd038e185c0a3921905ce24aa0a3c3150a2a185c15c892f039a071c0e481cb11ea18f449582eb06860cf4088893b114e24b4259814704da24e4382855f26d2218c42d875b0f66053417b83531f3d051e453812b11ea00840e381cb0032222c0408073028e1d4c3d982f726ae0d4c799820d1ec1051e0d88073028d18f628a85d7857224bc2bdc377120d155e47a81d1057224bc0e681c7068224b413e90788a3b23d44458021038e00644538519810201cc79b45158042071c0e4801911ea143c040881e8a1f23d4283c1c7039203b440f416f8eaa1d643b0874702dd135e47a893b038e24e42af9098877f1c046ad42b9839a072c46382b906ca06541b386e9077e229c0e4819d0de20c4c49684a3127a0d0ca2e893a857307340e588c70a3614244958bd906ca24f40ca819f07260ae426b863d039a071c471909c89af0e9c00c924a898343a484e820b1f150ae6463892b0726073401581c70032229c08e811305723efa014c1690051128e0e681cb17b112262eb826487b31b0c36a86c0879b1bc43758d5306d10f2e323812b0eae1ed442f814b05ee19c4088935c879314d479e4321892237ca179c36906ca09562c58e728293543474693d08253095c13841238cf219fc37e411f89ea)) (q (ReplayFast.packedGroup 6 0x34f24b1c423215d2586829824320ad257e865823f21cd25762188dd092b703b47b1495980a2082c740495783d6340a4aac58b046d24fe49e893f169e0dfc5b549538b161bf2371c23511ea1b8a461c061118606a24a8c65d02720c4416889f4929b47348d6848320390fae1f483eb05031404140494ba1ce3e2410991c892930eac09c865d03520d8c37e494794be29941968a72928b082425192bd0401250609c865d05260c4a49fc37107162d6a49ec389072a0df46904939927234fc1bf8d1492771c34369493987160dc46944937aa364cc4175493587060e3c1c88b6a926716ac2d780bb123524c6089871a8ceb1c1433a492f8a6214d4a6a90c0925b01143a348a18b322282354c3a90dfa49ac354492b8c9a1a1a493c537051216da491d475017123d600e88f491271c5c4494921a4de1404a23491f80c20fba48ed21503fd246e32b86fc86db0a4c1b64919867e18a4344491787f20ff425c9488922b194c19f84c492231c2ca9648e1a452079c00988e0921b4af4102490b86061bf2484c6f1170e15fc354c6a90a3d241e282846691fb142c47e460b8c1637a2482c54d07d9195e32d86570a3d240e7b082411e8124062c486fc91ff12cca1548fd8a26197a47dc5031d4523e633d86810df923de32f86fc91eb009409d48f3a6620c6a342c67d0d0a1bf2478ce730a0649ba477c395158d23b62a6868e91d700dc293937e91d316f434f851e904320848b948e78c9a1a22472d0df1fa2120c87448dd91ba1bc426240b1813a02c2471c6530d11238628082049177154c45d48df9eda52bc8b748219042472246ec62f11b31c2c36948c791b2231c5ae48d987160e245bc47338e660d3a46bcb75071234ea46ad28107120e2c58c48d388722054546845891a330dc77146e78a6e1b9a467d175059e3ffa28ac5151d31233631f83f89197193431e48c993de0e5451948c7872a34fa461c49907d523062938dec917f51b493b458f80a2151c2c742c7858e427245ec4251b71081e95e8206916f03bc07481a881af056434b80d6916b22d44ec811913a922d608a811713d911be00f846e915f041c09d48ad8a6600e46fb48ab815a00ba093c647024d22a699882a089b313640d048a78aea22ba11ec363047905960b28161005d049e0f58325024d22966fa810e8f4335943d08fbe914701cc0d88335262e0b6a1e6c293079922860ac8701072a227e97792f32511035606a8264913b095c0554821a03a3e2410d91b500a6227439787370fca1f8c41a8821235a3e247718527089a376a44ec21b1d05226e9de846a913351041a648978576498244ac4b32621224e32993e48ce7157c19d86729123223c63e8c750b2e3202447d3a11ace16746c3488d8dfe5052445c1150966527a401c1af06e6200c9694029835e0e14a8a80289113182c9bb4885a45e2a82441c06107d921b627a840a90d71ddc3918dda90cf00d49d44847806a082c73648258a1a18ea3f7c02504751fae00992768f931f24197832915711f26533832b17e900ae1a9802a87f70fec77147c587420324a01931a8f87144c28285b88f070ea438786a50a99192e3258cf1091a123c30087831ba9128e74b84a2830721cc3e588711022060a246c64b27d50f3619e83cd28de0c3c374848c8b6317cc71345ad8b5a16c428f463186864322314c6310c52147a3e0c26d10951ef66fa82a48acf4df42b347a3844252fc994406180ca01823d0d09d057641e21b6c36d0352098496d4769a70648bca9446f58dea0f5a3acc6a30da51d1e04e80b88e7f1bdc37686888ad7045c19584af025a4f4c1d845698ad613c42b4454d8a9a541239ed2431ba9006e00d8aee82b7006c0ad46df8036543a326c01b0c991b0e00d93148c27006c30946c18036529235ec01b1d51033e00d80ce8d5f006c9ac469980364a8a347c01b256519c600d8aa68c7b006c94540bb803602ea2ebc01b243916fe00d85be805f006c017451f8036147a2e1c38d276a164e98e83d88af71a3c76f4557839a072419f89868a3b1bac9b24519a01608347de45158a2a1eba28bc52d00ed14563fe84588a2303d42fd8cfe8a1f3e7c3e48f328a0f06cca7444c79f064152251c0991c6a084470e41a183421bf224fc39527e1118e0da83b8887b1c0c5c8428d856a0a321fdc20f0b250efe294876883b300f40ec43598aa2127a17ac60f0dbd0a0e29a843c84fb14a47424227896e1f120d2c1030349035600d824b028e03520f7c381291d07b6764845483a706ac976417b843250ba0a8c33b02a105b6381941682bb181c6f4411d8386170a052c219220900a60d79456804f14b42cf401980321384a5c401980321374a5c40198032009c08e81d3005205b40a388d311ce234434b8221260605740bd87c30f821ef447587cb0f461f342638e0b014a0ffc6e888de82db00a408e801902da25fc4b58703264d05b601481d3023a009c00c81470d2e05640b6896104424ca43e187c10f7a1d943e587a310d605d426383bf111a0ffc4c18dd11c1625e20b6c15903a60474381816c8053074c08e80290aae07b40f789570fde23320f7c1cd03960d94013814703da0474381815306ce1a4c0e981c7039205b40f788c103d6128a0f7d3230366227a0f6c0190396155c4a681d3004e071c0e481ed0a3200640a381eb11f507b621a94b883a7) (q (ReplayFast.packedGroup 6 0x51b41f88dd1013626da44cc26d1131255e29b863492730eac2eb802f0352042c18948cb8b5e16ac2f985f10032232c05d868f069a1bf4306860305cd245e3298b7112310f961f28eee8a0f04ac283483396e218a2377cc3514ea2ffc614833908c9016602c930d003a0fc2263d51b0c690b86600895719690b5e6be82d706520cc456242d78e360cec19b8a9283b70ea40d440618bc20384135826d03b64e0c48180ed01de131c17086610e2648cc2fa86f30b9e50ec37781e124de011c9c9806102fa148434487a905a20d9c16b893f1f1246b441989a321cd0b5e0ce926f0a420784023939301c2011c49f892308460b5c472c9a91066084c4724833a356472c241901a85af0b5c48b856910661f8477190df12b6404248bd0e5290246aa377c26b05c21c4c2fa943b0b9e173437980ed03b64e0c13685e10f0203845a3891727922354377491792c2264437d82130b1e235401b803521211e0600c898880c3018448b888285af0a9c7c38f4b1f163df47ad8547085623042b28a51000a00ec41682211e461e9c16b8a531ecd1bee9a68245269a090488f46ef92ce257c84d898f1f11131e37786fb0be90b86481826b03b64e0c13684c7069a0d3c17081c724de011c01189510a0201944b583f11472026a170c26d098e0d3c153834d05de24e4076826b03b64e0c2f080e10f024f244a6896712be01442a384030f0e489439a8775105a01e473e8565006614947e482e12181257e4af9064929b269c7a1478184da131c1a682ef127209ac0ed93830bc225344b1852312c2084c2a38781080525864b08241048a43124b1c94d04da131c1a782a7127209ac0ed938301c2534c92f934c929b24e40768990898f24e4076890304d6076c9c185e101c2131c0e3926f008e140429089210f8225b44b74921a77a0c443618065014237441f844c7927203b4481826b03b64e0c13685e101c2258c26389211095131e43a908d129a131a4bfc5290b1d258e076826b03b64e0c104890304da258c00c884b277a0c444c980650b3a28e42fa870d17fe30d419c8a7492c703b413581db2706082449c80e110ea131c028896292df43748cf8f7913464602011d4e1004525b64b6896f12fa090c86189a3222125f686a89a322d125be88b824322e125b67ac82431ed925364a6919e92c73a04841495b8066163a4a6c529131d24e61358e731206394438c926a92434ef418880651472320a481c6eb1975234e25a83fc861f0c445ca831283b709b413587190bea03b418781db11a642ac0f083f902fa231c8da48d3a87625320edc0ed061e1c642fa826b28761bcc777826d0bc2038446981e124de0fe40be853b1206076c3d482d11271076e37b873f03b5240e0be88c71f11234e076830f0e3217d413585cd1dde1784070890311a6269485389631335234ea1d8b4711a6248485e4903a8762d1c4be88d381c241d44ad897f227d0c3e38c85f504d650ec07780ed0b9e173437d86f30dee3bbc13685e101c2240c0e381e124de0fe40be852112de234c4b682431efe468c21580371dc6163c3ec90e1247e4cf42a7917b2362246400e801f242a391418784bf05a20d9c0b5496da876231c88d48d38bc209ac1368eef0e3217d42e685cf01da03bc481896f24de14840f083f9038e50ec37d86f701c226544d58243135a153c8bd8919242a4cf4469805324de14ec29091a5132e25b43d4899c935b090c469933d21c6268c8d249ab8bc209ac1368eef0e3217d42e680ed120625bc4ca81e102fa0fe4a1d80e1118e4464215899baa3e3b8a4cac1e107f2073ca1d899b048626524d4cf7d13433c8c2418f8a932b50ec4ca499b82fa231c7ad496f87f250ec4b7912f048646ca4b7d43b03c205f4070899b04864cf44b791b89337231c88f49038e3217d4135943b134203842f080ed0e3217d4135943b12063bbc2e68991267a234c4d2906e9207178413587190bea03b4a1d80e11206266c9a64999a0d6090c8484985807a151c4c2498980361b4a4c2c20d11812536898823f236924e61b389391299259e85e913f124308fc8e441db87f2014c0ed81e124de1404290850312ce26144c48920930b33ec1009181133243724b3d1ef233e259c211842524ea47fa0edcb4703b642f48468985214d076e029897f233e08540ed8c09065a2fd24bec97d1e85269e4be8f62934b14a44bf430fa4de148428083f903c2071c07089a528de24e48d191b322d610ac4c9830e934b33ec100918722ee435c4d1c0370b1d26864d08241048a446a4d0d06d0486424a4cdc2410a5e266a4ced015237a120c8d2496f884e25ba4cdc24512fe447a4c8c9911e66090c79b496da21e45a4215896f12da45b24ccc21311d5265e2158966932b038479b8f5b1efa49bc215850312de4cf47c049938d824f9a4c8c24504823d6a4bfc03512fd263e01a858f8426163a469c42711a5262e82e8f3a93130a4c16b893910410c3e18a8cfb06220c3c3f5929d05260b5c49c8f7f236e404c334814115a5261610d88ea8fd7079c91485010fd5260e280850d0c6925fe10c937e92fb08fc7c4497b885630dc94749798a6a082c9ce449b916e126c182813a92ef525489d4973a1f243c24b8cfa11f2d25be21c84592a6e4ada4b6c0a10862134c20d496b8bae0d324b4c0ef116e01841ac4967a6aa01dc4b2c33b066a) (ReplayFast.packedGroup 6 0x26c3f387070dbe18341dc87cd0f3a4a440f58465165631541c28933188d1f9e61e8c9b19262cc44a28ca08137138426f809a8993137c9b684ab0046016400c8a89148a2a0c5428707070a06bc2308a77077224cc3e88a791022123214bc05904da510448f936d096a12ac14a802304d624844a88963061e06cc09683b90fa21f343ab885f0f3a3ad408893e909920a5c30686df0c8a1f9c94844c98e3209b41358dd10ba248cc264938d05d91b7e0d99509187518360d99509191917c6a298b1e89371b7c46e44738eb62c8c189c1ab11290a5613685f1069e0d3418a805900320a542b589330c710a5614a81b919790a562f8829529210c3e595838d19390a5607683f904da17c41a683ab00320d3c2398719126609ac9c1849b09ba10d436080ad120622dc1878313052a05aa24dd46d147218341f844738e324db46e8934112ba48cc04d84d10456134c24d85b081371c646e885d12466026c23949338e320eac0be85f51266196c6274963924206cc4a883b90fa21d5c0a7812d19362caca338c9c92a31c1c3818ca88be315aca20826d00b24db433e86830be2061449d89508be3008c13680590be2254434894c492a30c5431c4945819204b4082492195160e34522450799020e345924061870e0e14599402380b2008c5d480231242008c02c94411751008e076802304d617840708945004609b402c85e101c231940308a7d066a141a4a2c06111cb4e0c1fc472d8e5a085e10b9099042a3e1a10bc21704363cda396d171210208647b6406180c20cfe19f8f87041e439219fc21b04223d2a030d17122d23db4293897c80470184136834f004603b418a8507103e0b7c19f45bd890616b623d91a6852f31c45448b31289232a2011c0ed07f209ac07680612706207c135938304da0d341a78951052e008c09a83f10a0249ba011c26d069e0b441359383069a2544011936712060fc400992b0852f09b41a6826b270600642e883dd26820a5c0988047013600ba14bcdd104da0d341d5834f0032008c14b86f112061cb42d685810a7216f2030c31500c24db43419441067e141e136826b00b207a49c18eef18ee29f4632894518710cfe40f87a911c90186a20936d0a0e0cfc1368059096e0182283c06b0ad60c5402c826d2882141a4a2c1b3252249ec1d849398d820c42490d36d037232f402c8bb504da2e9c2558a5b122f0ce448b491f923e31c419a8a88923f0cdc19d8a7a922f2e9c5da8a5b08ca2eba283cc6518a6141c53e48ed974e296c18f8ba28dbf1b7c32784c4917f07a4100809981324af2030ca7d18ca31140308c788e5b1c3477788ed24650fa676883e88d63153448f4639990229f4632944916490fa69c1936707d118362bb85f48ad712ac9b64061836615aa02cc059258a01822f9c96515720cdc56943d589220faa1d9c5250b1d0c167be821321bd0166030843500b1075e49a8b3907162d220c7c98b047e3e7c7af40f986fa2ce202cc0f9075601842f8801900b216ac2d78657189d03ee1b8838916a5016607c80ed00c209ac13685910aee01640eb932b118e03ec10493bd18162fd45dd8c010e060c147778c030b960f54602818f1bea2f9a182d46d07dd075e02c80ed00c209ac1368591062a4cac0eb88c7103e302c5fa8bbb0e060ecc3e787991056091c1108be71bea4bbc60241d780c215dc07dc26b117d016607680fb04da0fe413593830412235403080190be603e42bb8cab01da03ec0eb83f9060a0184655930504d615dc9c180f9277a01640768209075617cc2f8859128da08ac1f88dd1045237d476092190e362ee45e38b0317ae1bfc1108638860b018400c85f301f215dc65580ed01f6075c1fc826b27060eac4ab82ed05ce24b402288b7061224820ebc3ab0ca6245c0eb868881f75104136834f01f603a4077826b01da01841fc93830aee03e42f8801928da0c1402282d3127227d426ac09b07e10c1607c83ab00c216c42f98b710b7a14dc65582eb05fa0a4c45b84d50d6103ee1369441069e018465580f907560c1417f88b7125a255c17540f98e5a018407c85ab01f603b42f9826b04da006499590ed0c1a1f044b186c91289258e8768bdb17ea2eec5338c0903661c1c1dc87d10f6a0bdc13d944512ce2f9a396c26b0e5a51b40ff495b925a0baa396c06104d603e42f885ab003216bc136834d0c9a1a449928345289a12ac153831501f603843968be717b62fd45dd8a6704420dc4283906922320f24862472d81f603b413694c5103d03e603080ed04d615dc10080f9041203ec13685e101c2302c5fa90ed071645a47b6908122e214d44be40f981f603b413680e1068a0a9c4ad80990e5a03e44638f3d1b99256e03080190be615dc136834d068a20cc135820101f617c49b6868528d612dc349806104da16444b1895b18160e2c5fa496385d611ac076807092b7302c5338bf503664c8a419c67b106518367458e5b047e387207dc60d28d603ea465c36102160a9244cc37107122cda3e0c5af0b5617cc32688e70d8a16c2306c95b113203b403085f104d609b400c83f9270608244b187c10c1a1544627460d8b5e16ac2f985f10032232c05d868f0dfa1834a8d9333288a486402c8bc717922ee44b3c3712951258e2d785ab0be61b7c47386c50a99256e07683fd07f2510425a8061195615dc2f8865f0b62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50847ba42b994162eac0398a7e828b051415c8b891dc90ae60a287150af64d9415c457b8af605125adcc070b32302a5a7d45d1811237e04c831c828b2d3c0dc84ef0dd21baca9f8023252a237c2dd8b5b05ae212c20393e728de166c49f91c523923e2410d814496b716ec94a83fd118e223c8b948df969e54fc94a802304e210d408083fd0be60ff4463917311be28e2335d3c705410516335814514e52d3e7729295133609e259ec99d15050ca61948d3d0662330206ec5dd19aa03749534b3987b62eba59bc97d23312bbe26c81a8915702bc4554a7994f240042409182958b17a42b44abf884616ea554c23f22dd2a9e18681e90615273e2ee8aa68ce319c4533432386460cec6854977939e25dc12282412239273e4e790ba954f0374132467197b60c9c604423784ae1cec13783cd046e19c411a473b84ae1cea549caa9064a2b4a546c6fd0a9a197a542c0131d3d195e32b830c950709bc13c80d104c929ee01b803b1e4129e623e847f201d29de568855f15a52996221922f0a9d2946138810184fe398c08080ff116e331a51ccad10b322b52152d3c7054928961ae816a9447027c05c487f90fe036250ec5990e02380243cc0e910f1274e04f89d184b651ca4e7d0710486425a4e6c6bd252d09c61d38270939717a460348cf919e4202151d3c7054527269cf92d69237246c68f83811abd09c61d6826f84e209ba450c46111412576289895c938b35ac699838d16d926f669e855f1a7526c64d889be876b0e341da499b8046266a4d8d2cd136226f20f8c903030a07c24e1c0ed248d26fe7a790a0937b539496643f589760fd24dcc9b9095a12bc56249b99aaa12cc55f49b3896629b2123c59b048d26c67e294ea935f046408b8a4e935b09bc9738278810b02146618b3d071a3372138c02304e126ae1a98bc68f4332143d04085810a351c1c98b5e810b0e1404249a7856e426248dd29916d11b2e36586c51235268e487922e933b53c4a44499b920606140f8826e932f48bc06c45d5888a11542ea8ea4932b02e447a89229327118444c498fa09a48ac2419210931724ac2dd49898646344a370c7150dc11a1e1a783450e2a194c343497d975231fc2af8c7c817b07f405e44d989b2126a0edd4870c12041e085810703b60a7a4b7c71b1796157c669441f8b0a107a4a3c70b0d110a5638882949203513ca8d45858b0a24022c4c5850b121a123e4c4cb08d11a8e5e9844d179d195632a8453089a287232aca23089e337a199c6550f921a8c66042d785ae251c199833918810cce1998bfc92db24441a24967872a0e2466449658b16161c47c49638da2249a473c70b11cd141e2838c6492370eac48d48ed82fa313a3ddd2b5010d10be1ae87bb0549016602c88ec880f50c4217840680b30164628832314f520ce8f490470906483218fc70b063d1a06340883292bb14142db4951976e296c5da8ba328ba2bfa4a2c6bd089124d66008d690abe359a2f9c5f3295924ce5c0855f170524ae29b86cb16e216e246ec6570c990ade15b82c905623fe215bd14d056e406a445c1ab1115219e10c8866916306cc46e4899835622c21b7c89906dd018649a806091330e0c44c4249872a0922465c6091d2518462188e0686b3184446541e980ca0d6204cc1e90131058e0d6816282e70cd40b94921835a346a082c1ab02091e3e192878e923f0e4c68340938386024a48bc1b31ccd23762569508916304b492d489584264e5a357d43d0d5d21fe91793828fcf199c43f47cda2fa10948c547c19a8a18746a3470d85920b2c80746df88ca31c2187c30f18d51b0e48f8fb08d5310ac212918e8d470cd454a468f822a1874a0446718a16007493b4337866e0cd457346558f922f2a220c6ff08811936a1e86c28c732c2c605838d17e9189e3138be5071a0dcc5f94627963253dc58443b5835e1c0c1da460da67205da303c5bf094915ae3ac816a8993191445844a38b7e1244034449b821a267a1cfcc4d073e310a030c061284a31ca024c0492a850a06100828103fd0c7e326892b0d8a1bf218ed21524ed09b630382ea84d7109c7c7409b924229ea02cc335063a29e2011c26b00b209b404d8ba70046296c24d8bb70e1a2bfc1b98385174a2e84a5386a527ae05f40ca819f122225245da856b122d09ae04d8059174609ac5cf83a504da2e9c0118a5b03660c7c095936d0956126c5db84df17622bfc1b98385020a04545d28ba101923ad40be8bad0ea61a44777880d092e1fc45d7449b80b209b404d8ba700460e3457f4473835e0ee2194c329066e1c6a232cb31071a32a21f2c37318c50e7e1c68b1c852f1a9449d42958d461bf204dc05904da026c632809b04da01649b68295123e0a5c25e83e514fa06cc26f936d09560e7c0118059003209ac61c8b2518ee31ec1c280c9020a3114095893318a50a5e02c809b0a0e008a14ac2950046016400c829708ca0cd44904465a6da016400c8295052e12ac04d826d0c710f963868023003209b42e883e524661a3c2d786550d52531214bc71309360a5c34486270c5a4d0c33884a30f8217d214bc6f90f82240a04dc26d00b24db4a2084ab096a247c04d8c7114f631ac0968645052e218ca158c7309be31b459184610356496a14bc12d08e5026e02c826d2882247c9b684b50956008c00c826b073e0a5c26f84c90366) (ReplayFast.packedGroup 6 0x354ea2087e904e9130e1ff8411165a1a5c2614d51963e0f345904c978b02325a3e2c69d0f8904061d381009a9b290c531837d14b5352602281b7074e492a118c575046134c629587ab0f5a1e9c41e84ff10a2167c694c5590c49226e44d85d685770aec955472984ae08dc3944d218932342a515cd67145611446b04d1f86060802505c1ad02e127264e48a0a885f10bc8f991dd2056457489583c50af20d4c28843e9a7060fa268dc079255a0e722c5c58b0471345e4bc8fd08f071e0c6874d139a264242550c09f1541344e86f8f3d1ef911962328d5f072a2da2687c3ed096a0fc2685c0650275245e38489169a0f0bf415181a89a0b50b46374c59892a37a2623cc5918e511be23783f093eb1c3c369439f873e2f2a1f7c54d07dd08f64fa936707e1068600c853d188d029e05381a10b1608f267ecb0b16ee157c5ba4c4d9fae43f423c90ee89b7136c9294ba5a80e4cb4626492f925e4a0a386c1c900ce00ba1bbc70d06ee2e9457f4cbf9e5a08647e4490b8a7232b2412c501104915ae2b1856a86bb097c48542a3814e0d746e282a2853b4f1c14e4c678576472a5a8c44d1ab92b0621f842f885e47c429591ee885f148c29291f283af10bc175406180c2075a1c1c383164a0e14632473da98a4ae4283439f97520e3c585438387060e3c5ae41d783ae0e7a335c66b18ce2de41bf8b508cd71cf4640429d8cd6513c14e49a7856e2b044d34945928a246a232c46507160e245ce4bf384e2248a015c575005528960538a2481f31e841b480f8978f109c95b442f83524f1c2174b91978e2bfa2a8c55107e12e1e5c38b9117390dc61b8838b17e5310e120911892cf4f242878243103d09ae1358f9683af259c0eb48a987164c8a14ec29d11512dc67e882bb219d2c1e15a82cd1f9908ce2bc823292d326c45d04945978e0e4458c427f929a09fa48cc9eb140e285448c8a1281073ca404187ee923351744eb407f8cb601fa1bbc38f06ee2c1a458c3c10786473a073c1b525ca039a33fcf23203608647df46798e0a1c045ce43dd87ba2512059ce29016619fc33c8b708aaf155c48c402b847e00aa325c70712d110be053842e8bb7008c2dc40bd8bb602f21efc3391161036e06d83de84c3017c130460f8afe183a14ac3a705290eae381951684c7161c131412f825e192a1b6c3ab06d90f2e19383ca8947004c25147c589d21f1237ac3c30de9058e1d2816282e706bc0b949098dd2242248cc6531231144615d851080570ac40154969896651a237cc6f912d11e06385878086bf27441af4bc787260e3c5db4ba586f22e924d1d29504f103ee07d94bc86bf0d7c37e48cf9346273a386cb0317420df45e3436f8fde26fc10c8f28853f0a8414f810b255103e61b78cbf01f2310a131c26328210b1e38682c199f60b041638fbe85830b0415f8fca8e1b233c386908f059a3ef267dc2c3057a0b1480f49b39366309c2578a72936712b44d94cf78abe31e2679caa3095e339a532c63f14c9331e9179383198d31c62588645025a3a3c247426184c207fa577c01727750a0e6388283215214948524493892a124c5774ced8c8e04ac9df429d87520a72303ce631b9e181a0ccc19909dd0fa64fa83e899bf0b4c0f94687869e12ec3434cd58642468a4cbc99707f1331e222844301b645ea06fd2150602037a650c49101b10d8617e82ff06c206840d44c9b9936328265dcd3b1b0e0e345ba4ca1859632767d9820b220d326e1658c93843208347ab4c89841a3c6a40dd3c710352e2e2e385c5177d069e17a81a70d62133ca5d460f8d92183c5c54c859ed24344105907a99073d341068f9498f31c1499d8674850b0a141a641678a8e059a1b0c1a906c20a8a638c2830a6614a48f84b4f97b6302c5858b4f14cd21ee6fa810f06ce0d9430793c086b321ec1ac44a780e6129a26cd383040224742a78553033a067c26c84a89103043c6fa888086b3080448e8359013131ae7a290bf0426419a5d1cfc7059a42fa204c467289e1022083c107054122969a5863f139d175e452939a84db043c136846c866f0cdc6a6833b0bad168e5d185a298cf0df41ca8d288fdf539c968904108ee40a21afc58b06be1fbc40d48b3802e009470c81e28d4f22cc353871a98c710ac21391a4834f067c0d386b081f703ec68b8b5e98ab092c44a4c51807600dc7914c4781761b4a4a6c01726f123be477894d149523be1c488ee9883319c53f8b271916519c6444c3d892e2a3261dc0231dc92f9601180b6918f008c05b843517c9141e4638506986f2fdc6008c1514d212d44588c0e97cb07c45d3d29504dd083e794820f259925361c58a588e7b2c941c08c5a87cf26444a64137826e036c1f340558e7a01524a9ce5512a63a8a5d1ce95079d2e7e58783951841246e5d0891b17ad22be45793ca823f0f3c08f88c0972b04ac082466d90b619b25c8c37d1a612e1e1ca837f16b12cde85a84791f91246e1ca8b028d771aec8ca46e18a5a39ec94746a99ef24374109919e8baf0cdc55e432d80ce1932194c32917ea2f2c1968c088af71aa48bc918089ab4a6448d41458c7e07f409c84d50bad016602c928504f22e2402c83fd250a0514a1086c3166d01661fe8023028a28bc942857b0dc237bc02c86511eea29f42578c788af7051401183fd0af5282e5d98bb70b2e2eaa2bdca2f0d86)) (q (ReplayFast.packedGroup 6 0x110620a8272887702d483f91650312434c20c8f6b02221e8402885291c7e151c1068e7d108e219c3ba87770286489439181f90aca0bdc32385ed246d106605a907f083200f48af44198312434c8b28547016a41fc1068529070e459c2f48565106a1dfc71d824522a11056070818921a6459405a907f0a523a240768f6b082a3cf41538878882b02d483f80e10312434c8b285291ed61e8479e4211a65644320c4d165031202d483f8e6b1ed608641088257221a02d483f915105ce486411f8ba08313084412b910d016a41fc0c4823f22a1062605a907f1cd63dac10c80350a5239043ba877d0eee1f9439a8723031202d483f8e6b1ed6084412b910d049639043ba9239105e458c3be87e1006a1554031841522ce4a3c8af44159d1208a477284d3116d1046294821910d63902108c0b504221e84080826e8573194c4a342119cd63dac8b280b520fe39f43bb87230efa1cd43ba87e5043200d429493830313374c8b040b583c2084405a80230572459c0c4914901da1ca48b28f6b221a086c2f48bb304864542108c0b501c20ae48b381892292434c8af9165042203b4a408f6a816b062417491510572459c963910d0486491c7b5915f006e02d21fac49110fd0ae60c48e3105d1062696281e103123dac16e8ffd006645448b3926f22ca14848af82b901c217a4215928f0b1e1f74869883d0e5244341218dca8573457c8b2804703123dac16e8ffd006645448b380b5048644344788729265e092c8698423254902d68b2915f24de148402380b508460fd477185750fb2443491288f10e52092c72390d2816b02d4050916308520ae21fac423033106268b391510312090c88683b9813e03b4a9a418997c2459c8af91650a46010c16e80ed07ea0ee43ee883d031202d4218887d22c50fd6211842924a202848b143b9955e3ff21c3c0ed1dc90dd61ba8393071a2f221bacb03070e2c221b6c6eb12250d861a793d706990c2621586e081bf037c48e42db9fea10a47f8423d8c5e12f211ac23b046a142c2c383ad0c79089e3418ed683370c2440d410786c2041a0ccc5e90b4505b60ac92928293133424d4127948a006e0b68b2b0292185c0cd801b13d6008c5978127095e2c94a208b3109be1c1494a8b2d062a11847484127803627ac1b6816d165612bc00d89eb00462cbc599870103322c6c2e3819b0292185c2738b310632191457f86730abe216c09393751aa1006e0cd8149003608f416d8227165d0b6e38e83a72a361052113c227047b2c943f4819b96460dd40b68b2b0292185c0cd8b3106da27ac38a801b047a0b6c2318b2f0e0617d43688b32847b05b459581490c2e2c8c0cd8b31047a0dd41b689eb03661f443ab843b25f90dd619a8afe833706cc2588645067233e20a4caff02da2cac0cd8b31029227ac0d88645095e01cc19d92fd0ea61d6c406886326c223fc2308b3309be2cb20a4c19b166205b4595801b00462cbc3828aff0abe0cec0a484c907a2218c22a881316524d8423085d08337066c4f5836da8822c920cdc19b062a066458d81b102da2cac2578aff00e64bf43a987b304de224c2f8419b964a12ec3464199964a066c4f58aff00e606645918335036605b4595812d047a053c3a98757101a1f441dc86d70e0e123c59883d107e908f60b684af1655066e0cc8b2302da2cac0118b2f0e122bfc19a89b50fa2217c59294411aea2cc20ccc19904d22cbc0cd8227966205b44348b2a83374a1425d8b248333099c4f5416d83362cbc0b68b31164a51044f5801b0332130a0cdc16d1662231400d8b25096e194438a8def196232dc2fa8227032e066c47c860f0cb224220b6c16d165e1c6459284b526ca27ac0d8801b03322ca494284ef1646065c0cd870706720ee43e8885f089e2c9c26e823d0c8212944a6899e847b4a145918339047905b600d8b2503322ca40b6844a833312d41ed8cd9033211220b6c16d163e191c1ba8b23067226d43e8885f047b138447f8b3282db0dd45918339136a1f3c41587d30f961f444058b25096a4f6c76c8139249a0f841f18b2908be11444f5936503721ba43878b33089a2c9c26e8b2d021e12cc242816d251208f458e8b2102a60db21bacde11649006e59286ed0b8229142088b2909d2006c1ba8b2f0e0a1064599844113d64d9425a8b2b030e174659684dd0897113459341878c8a1a5c2309361101e204440c8823030e4a22220c41116520dd42288b2e883310642708b26883310445948375089a2cba1bac02313d610445948375089e2c9a1bac4dd165a1384522801b0966174c58d83a508222ca427485c116661bfc30e869706ea2c8c0dd8cbd165619142308e2c86eb2ccc01189eb0362174c2e686f3075e0ce467c84410c8e0dd40308b1f16420a4c788401b948a104459486f7118a2cc42e884bb288217342e7844b13d61fa430b801b0c522c8c5998b1d08321a5c2278b2d09ba2c9a2e8cb2f166251044f58411098711445944411898629142e88b2f165617046a98b310e0a1914258886913d6034c57f855f0676543467b814910c60f44409844526c210442308b27165a165c26f8b3290d31c144344d538ba217746a9486990d22bfa261c3db1ab510ee0398afe882335545988411165a10ec5228d5b165611849b0880f103213842618b329ab71bb437b84b5277135562ee85d1164a) (ReplayFast.packedGroup 6 0xd8627093e2863b4f8c24d858303960c741b085b311cd0d869f183072656095c1b084df119d0d8625d9412863b4f8c995825b075a1b243424307aa2203b49f1932b04ae099c12d83ad09361a9418384e1121608241a6834f06c20a4c4ad43078b06072c34282090a72239a117c49108dd08561ba8bff17ae0e1458c420da19209ba103c70f096a23da0cdc0b7004631d42dd8a91040e0834665819b071e2db2106c0231ace099c65a85c721920c545648631067a35a449a8d0305c20804323812b20c6439411f94b2840f008c2dd8267196a30041d390c90e222a445648d67131a073c29c92f91bf24ac471880bb0c620cf400982071ad224d468182e10e0a1e3c7a981431fad066e96283a7152216ec05b81b72192099c0768c01103e0c7468f8201125a24ac19e82fb0f42332a07cc701045d020601f80ed1bd5010e827902d00863f2c10a80f920a214b4208819b1e5e03b401f901f048a02041068fdb24820c1a0ecc42b0331020607c905100863f2c80f8245010240b49b984230852021c997903d10f627047f580b50f420bac4d5419b80863f2c07c9051205a08640ec817f88564dca021c08101f2414420880431e5e05fc7ed904f04260ff44e5417f81f241443948feb0aea010c0408215205a14b402c83150bda413a040d04f033603e4828902d085612ac0408f2f024a3f6c25c8fcb0e5205fa25cc0f920a207640cdc0f920a2066c81e8573205a10ac10a852d0332413a10ad02d007a00dc7e580431e5d066e82780f920a240b4215852d0336085479788370fba20f425585e9024a3f6c44e8feb0a2e372a10ad02d08220fcc2e0419b8336020407c90510822413c1fc85e918f9066e07c9051205a10ac0408f2f0956413c0928fdb113a05fe28b8fea82f703b41fc412580a200dc2968ee30426151c3ec8a4926aa04944f992250bce06c4a4f840281f34b14040902d1f963cbc25c900f042a03e473882c71b7103e679780f901c2139207cd04f1e5e3f2c25c900f042a40b4709817b07f24e0c31f820308b6097413380ef01f202b4057817f278e1c3207cd00f205a3f2c07c8a691b720cac5fb40f9882216ec8168e13084a40f4050822929de26dc36784d3203e066c07c44b99e5e40b42088e13209e05ec10c8ee501c213941fc93830c7e49fc1018267060605fc62785ba82ff0ff421184331b72265c15384b902fd139620884e50ba110462b2905108223fac2ba902d0a5a020479780370bc210ac2be44118aca41440408f2f0bc2413c2f88fcb02f6116c81a81d9082117c681680811e5e413c2b290510a5a17843948fdb112a092c47845ed83c210ac3c48243033115960408f2f0aca413c10c92c51f95159682780811e5e17849628fcb02f614a47378feb0bda159441a877f0be239022f6d04f01023cbc9628fcb02f6151481a85ed270517c611f901e8bdb17840408f2f04ae3fac0e7901f047e413c10c8411206a18fc5588ba10f420bec16345c181da413c0218fcb0b8241442f481d918f9170672780431f96108c77587d9247e1f9401f8433207a17049a4903489cb40b4219903d08464b147e58eeb12f21f647ed8e6f0ed23fac81a809709c9174681692c51f9616ec82780b701da3cbc10c8c0109be1094114903c8b8310e472692b71fb63fac9278c60810340b407680811dca4142040c081008607647e5430788560c1c7f54081807e03b40218fcb209e10ac040937300b608347ed4043808615fe07692448afb168c28bc243203d07de01f87f283b3091480f417b9fb640b401a82130a8e014427781f7049605ec9b98a490bd2414480f932b047e3faa0bdc0510426151c27781f7049614a4215905126563fac80f823f03b205ec3bb845315c513be02882190a5200d43c392250e6a1f844168079106e114c0de44e7a2b647c415d902889cb48fc3f28053087221b41eb430b9a4251d209ac13506150c961928a7517c60c9c61a4325864a262457e432586760c945594445804628e453e44438886098c22244cda3ca47cc23d902a89870c0c2258267069912de0be8936894b10dc22b4107a662041a24dc537195a1384712448f8aea495c6e544858eda1ec474c419b83520dac0cd86fc88c7008c5d943078aea0662054c1c9278e0c1c054802e86e3045408b8b02845f171c2cc87be83130dc499b408f811e1ca489c82432385023e8f39209011e1e543f08ee31cd63eaa047c729227215d493791e7241214842808093011e3eac980824b246a0662049c00b009608bc1259276811f148c77e8f01078200dc28b947b1dc6086c3ec87dd232e1e9c41e926f0a0608440f087a90fae470c0c482a7208a44e40e280f5027e04f41218575012600340c6871f1b9617f42ff8701011e178c92e445f91ea028a225c6f10dd6026468f44418cfa12f221dc71706821a2a20cc645132510561d0869d09ca271a1a4c43502471b443738cab0aee15f4091834885cf095c3eb82370e760954a1d885d12224d1213ec2ed0d360b9a091c5370246094e2bf88e884230b440f04001843209f40a0919d0001059e29b8253287e23e449340b5816a41fc8b2818921a608342a384191ed614a48a881670bc2159444a883504961dfc7208245047e08448b34167a2ca10647b5843b1ffa02d483f818921a6083401a915100a2105429484410496059c11f92c72219))) (q (q (ReplayFast.packedGroup 6 0xa0407483a7036e043c0118057111e386c023874703520ef4369835b0ac625543d48995040e4a14631849525fd015e066810f04ce06dc01183a700ae4e1c04f9475013a05940ad894b040e537202bc0cd021e006418a8267036e008c1d3814903fe386c3d4805703c249bc02388b7067a140c2df815b083a0b844b989710426263a103c37d072a0e3ca6f92a906ca0b4466b405780ae48c20ffc0cd021e099c0db83a702cb03b445b93c902b70c0448e414981ae0334087826701da51b40a48c3f27910526a36892d01da033408782670046259c0ff927705f61afc1a088250f42332c669844d1999035e02380b8819b035c0ad80cd24de14041f6801f036e0e9c44181e10686099c10883e90292386c08783bd0ad62d3a0adc14901ae033400c83bd04ce06dc01183a701d203b410881e124de011c1a1833d0a0214142ef8ba91776300c6038c0917b6299c14087050256081c03481a902a6056c0b28b0b180a2f9c0d5837d0f89081e6048bdb0c8e13a45dd85cb074a2ea400c819d0b7e0bcc32f8be70dfa088434987a51c15052606b8023015a504a06bc0cd036e0e9c07681e1067a0fe41fe80d7004a0c2a06bc0cd008e02e406b83bd04ce03340f0833d0502008c93785df0a0a03b41a180e91c36040408781b7074e108c2f68ac101c2052410382631e524b349ce84cc84c717a43f742078046102206bc0cd008e253a066c0d7021e0ef41338023019a1384a0987e9040e1afc04f82390b164d1436942078fd24a1425a8267036e008c1d386e308be158c35282390a1627444808206819b008c1d689c901ae087c1d381b704ce0ef40809285019a098c19e834306c202ac087829d0813131c619429d853a2e7c2268c17072a2c321d6c0d7043e0e9c0db8267077a040494280cd04c60cf41a18361008212ac055810f062a13741d684c717161c042048b9f072a2c045898b17160a0e9470586970c8e1e92263c02314e22c54618945d17bd10262cc829c875b29d46108b19178a2f8c61783a501922e5214ed1bb213622f48d6426384ce008c5e986a3075a2f5c5e78bb9179a1c0470584dd0f3e2f4448d93f6819b0a9c0668de50f410336011829d019a098c2c586850dfa0bfc1a5429d9a0e0a720ebc019287639cc12a809f015e142c28186fd0cbe131c2df81d6875b2f5c2cc8ba081af17f41b085c1250a138426e87e9096a157406b8a4314de29d44508a6c81af038413380ed06c2043c1f385c10bfa0eb43f4855d09ba138406b8b17186a102461640d786c217043f4855d01ae17c22fec3610b8217c43f4855d089a29a406b8c148abb0d842f8802314e2157461843ad875a3a042fcc999048a310a2f8c267177e0e940118c1d171629ac080810f161e17c45cf8c21008216643809121203a08840898beb179e37d41a1833d1836307c5ee86970c8e49e22f8c267177e29ac080810f0bf217f4890901d0442044c2f845fd804630742cd84e1181917e61be838f0be32fac5e7856305aa2f622e0cc030046299c603844d1802138426e8b0b16b6302c602840983560e54380839681af1c149428409089a035c25a85c081af303c27084dd162230a406b8c228b83300427084dd1616302c60280d783560e5430e80d68abb10241de8023184a4d9425a8c06881312c40968645062a099c011840909c2137c2fc844d161a264c608440986c212c409683150be21024133802309c637d42ae844d0b8115765868bbd182e1e8c5f444098cc2043c1b084b112ee121c25e812d0c8a03b41f38101077a0c54133802301c20e9c26e84090bf22e2c3828c790aba0fe41e8938318e2185c3108fd51e7a26fa2f8c2670046272426e85f90b322f1461785f1163117e65e08b15185617c61d280c902090eb602888e512c10d860118bb3175a17142748a5b089a4a145d58ba909c2137425a87e9176e2ec45d78bb50e02061a087c435021e0d849628019074e0404942834905d5043e0118a9104ce0d8419e8201074e1f0c07680e9026a06dc16982d5278e1ef41d69285021e0c1ca2592fe86c30e9c0118267275616ec54880ed250a313c364830715d20d822f6c6fd0afa30f41fc410389be329a067c019020601140678d488bab1e743d9886e8ba3302c5f38c030f462c2a2e0cbc1162a30cc3d18bee85c3359c6b08cb51a060b846b180c91dfe1edc9b145b382b24cfa015c52f0055168e16680f50bf62602010c01d004106960d288f28afb03b41fe45658e1e1d6202fc05f100d07261e288b0826b008c09a412f825e4d8a0a2c1c90289145e4d986ee87530ea4457411f8a46047a272c5f90c0d128e29685a280430084251414d865e053225cc19f0ba9026e477809a893714dc365446f88a6113c6b840a3814608e2208cfc3137d0eb601187c30b76137c115946b0da211b40414375a9e24a5a1b0d2850d0a12f218ec7050e02362209ac4352a824cac18e8267026a270c1b08a9127c6095c12d83ad06ea0c1c1a68c4f05fe0a12183c3f928da343a09ac36127c64cac12d80d1075a04d40dc8375278e0c1c0768c4f09be0fe451286f8860f0c7425e932b04b64f8c1b08375063a0c1c12b83ad277a104209ad32b04ae11bc09a93bd06c22a4418e93e304b60dd41f8817b097911be1b0831d060e4f8c995825b075a0dd4208c7c31522313c378820728250dd694b84df121d) (ReplayFast.packedGroup 6 0x1ae42fd8211040e4b1416f8ac1084610c400180f5054e098c11283c503921da487542638ae6201439490ea844b07141124233a58a0b7c560842313863e5c7ca8f4d086217a435c87691f1e3e340e485730a8a08ca108c5fb038a4b1416f8ac10846270c1088f971f2a10c42f486b90a8e3e3c1e2857304671dbc41c859e842317ec00180f5258a0b7c56082d105ba0a9c0198051042247bc21885470426477421783c5013e516c6ef80e12711084600192c505be2b0421182d10d72084421891db078a15cc0e39129013e49bc47885010a061414917823b06a207cc28884810a9647a48e8847b045e478a108c4230a8e084c108422599fe0df492a42118d7217a4390882d10621e9c41e82bb06fa13ca103d2c505be2b044e1800305a23df48a591ad235e46ac01985e9040e437c1828895076606f4070882d28b61e9c88c8ba904420aea103d1ab258a46b42f482df235e0b448a585fb000603d44e18f7d00662b0421182a70022468ca9482070ed2104c0709534802317a40e283c300a6151439491190aea123c3b68cff044a0042103c63f2a520bbc21b851483ff43cc95d88f083b316f496541d7a2b247b48ec85a3224d057e0e1848102be47aa0e1d12d048647ca0afc243224d04767ae84831ec903ce1a184bc8013549c4f74003a58a000a003c0531a35000e16f82dd0086000c16889c3205611dc821902b209a3cb480e8ffb24de14042818de3207600dc2928425079e1f643f19239244a001c39b82ef00123f6410980511492391c3c88078813b1d1c45b80b680131ca41008fe904960d4c04b8232800f1e9c9128403051a3f643948fe8800b23ec93740038382011c16f82dd008603cc04e82d1000a000c55682db144617ec35c852b054e10ac8118fe3100a0d4c006811d10722144694952e800700140e082df05ba010c07986b9013a14ac16882a7000e075c001818d0011000e6f88fdd1fca000c7f14007808e0b4493787471916140c95c8ea2800b13840e14003878217ec0e286b90a5615cc0af8d3124aa20e441f85410a8648fc414862508ee19942ad8559023e000c0028007081a294c1d183572866506a004c2df05ba010c04e852b05a23fd47fc8ff10ae6066423e803700123fdc78f8edb1fe5063635c852b0aea063441c800da4721e9c00641d79ff240e47f381c786a6229a0e1c42303820b7c16e804301e61ae404e852b05a20a9c0e185a71072210491c87a70fc2071c7fc9029001a3f9c41b81d6838f027416f82dd008614ac07986b90b4e20ec39182a7038e13dc2f486190ac1071e29585a7107e20a4494892524aa18942ad8bb6838715cc2ba90391fca17a404f8ca7004654d2006c5fb0019070621881658142035a079c09d05be0b7402182d1138603cc80a901b2022314421881650ada15d49388fe1032307cc75141658a560762079c9c305be0b74021809d0ae614ac808901b18a210a40cc409d85ba03cc80d82dd01e60b7c021809d02ca0ee479141658e523f4429588f1049605262f4889481e7027416f82dd00860b44153872902923f4c7f888f124de17ec12590290a061414751835103e60ee47928e470f0a1eb41488e5901e611b48124149813a1ca416f82dd008614ac16881490bf63f34478824b1ff20ee478f8e470f0e22543f0859b1dc5052604e872905be0b7402186b90a560b4415381491f9a23c40e0824b1ff20ee478f81651129052604e82df05ba010c35c852b05a20a9c0e281c3029205943948271038e23c4023926f013e092c2818505112a3a8c0f992cd2782119c2df88b70115052616f82dd054e027439482d1062a49bc7eb85030a0a3a8c0f981490a9640c43f7819105c505267518351008614ac3f78de3029215cc81c41c3813a070c0ebc2dd07723caa0e1c09d0e520b7c16e80430a560b44153926f013e140c282823b06a207cc1dc8f1b0a8e3ca40a485731bc63c9a0a4c3c1108633fa04ec2dd008e0b7c02182d124de027428085030a0a05241218fef0bf615fc7919011078215d40e180430a561d0423b90171bc6405404b842912ea1f6491f876f1c8a102c2a284bf086e08bc809414985ba05244e18f1c82930b7c16e804305a23f742fd81c51fc21ae47f1809d008e0a9c0a48165878214ac2cd85951dc61f643ef876f105234a20a4c03725c23f942b98308820b014410980370b1e166c9aa409da036090c7f340699efa090c7ae40579e5a3ed42418f968043294c14886012411006e066810f077a099c0db83a700ae008400d928509c203b403480e91f86027445f84d905ea12f4341836e813b0cf41a082fb1bca503c3d080431676045454a4069903e259c335809f047227442c585130dfa1a140748fc3088225240eb8ae88037015c1338c77187203241338c39074a008c63e8a7d062a4a1427084dd003612ac6408c7b03561c040ac8697020a247c09593fc8043015c00c83bd036e0e9c04e80e9008e02b401081a90b7e12f49b240218042015c056804701da03a413383a7036e078419e82810f52386c0668019033a01a4017810d01050086937850101da03a413381e1067a0a043d48e1b019a0fb41f592850042020a04ec34303c1015e011945100ae02740768023111e0334a6e84df14a249f40a48aed048a318a0a4c0231ace2b242f481150cfe09147e3409d8046537413381e1067a)) (q (ReplayFast.packedGroup 6 0x3d42189203155e1f641e08033038a1c7c04b914328b603849aa82130e524422010c2df13863ecc9628fb50a463e2c6f3800305a202d407a800908460b74153831507fa3e641fc84ab00762abc3ec87db0fba1e9c391883d1e52098c1218431023a23c4937922f0a02140c2828191045d00264e182df042201347cc80090422013416f91f080130b7c9628021042201348f985e916ea008c004406d82862b52026c04d0422081a026c0910d72084402080c5009a1494010842300060b4415385e900da032c279859f048615b48858e730e52092c44a90d081970a9c00180210422013404880c5008201b42f486b90a4a108c168883b0e46032c218835122aa229c88587290449032e41c87e504220b4400180c5004201341538091008201b421891550ef2454c1688211054e000c010804d01220314020806d0d7211ec8ab848122b21384248832101e6434469f8213031101b62f4842300da149435c80cb0f4e0aec1a883532962108c2cf856d0ae63a8c2189122819717a43fb845c80db03d42f486b90066149407180e50196046c09e807300da06f441688392a761c820dec5fb01ea071435c85250f4e0aec44b83a106a60d540c9875d0f72078c2cf883f107620a43918625037a4d5a0f1c4fd0ae61cac38f40cb81c617ec07a81c50bd21ae401985250e961d3c3a687510f4e20f439188570576167c31283a106ae0d4c1aa84f509fa15cc2b786630cca1c84413806f0e721c7a062c9c30422013429280911efa1ae42f482d1018a20e47b485fb038a10c41198f8f0a8e0f1473440c58846167c2b984311f1d024610892c5012246b435980210c3a2ddc1a18506812300842708b78809b084496291ef0422270c7ca852b00820844010842300060b4416f82dd054e00cc8d58ebf22b61ae40e280f50bf610c48ed83c50ae6071c89481e30c4a214442b88530f4e1dbc3a8883d09ce225c324811b0b3e0d441ab8355027a04fc2f285eb1ca2497412580e3018a013404880ca83c7084415382dd05be0b440018423004212048d5852b22b61ae421891db038e44a42b983c50bf603d40e2847b23c64b1414681e30c8e190c242428d8862476c2b984230b3e20e43d384e706a239440f884e11735078e0238ebf00820b4418a85e50bd619d442d877303c61a4c28185051d464f041b442118006120c96282df087e000c01d842313860b7455787d90fca08448e58f8b239a1d0496585e9050243a419091b70ef210c48de421180060b4416f80b501ea00ec21192c5087e270c55787d90f4e1f9491c847908fe07141e082dd04220a3402b8f1515ca482c14891f900a61de49bd88150e3e480c2438437011a132c25e858908410a46248832101e60bd488489f5042618e2146c00305a20b7c05a80f5054e4b1421f847f08462abc3ec92390fca1e9c108803b0fba20f43ed872300820c541318423258a0b7c21f800308fe2abc3ec92390fca1e9c108824308464b1416f843f0006270c55787d90fca008423c847f05ba17a41488f291f5e0474218828d1f4623c4726922f07aa3e72148c423258a0b7c21f8003155e1f643f2802108f200ec140828d219a10c43b491350ef244ca146c2df24de1ca4281850521fe3a8c9e0927325362dd2131c5e9033213cc27a84fb0ade15c435b856105220a3c323942b0742387a108c2df05ba20cc3f782df258a484400182d1016a03d41538431240207240b091408393090c1a980970461058690080b511e249bc91785010a061414751835103e60a44233822f09ee121c1e991f68043108c962800305a20b7c1538ac10392084413180b52396484407a8aaf0fb21f7491c87a7107a10c49008dc92282516c93788f10a0614141338ea30e7a0d440f9816108da0082131c00309060722108c2a705be0b4400192c513860724560842304c608442418fb484232abc3ee883d0fb21e9c01d85e9090602d47c580f50421098e00181c9090607242118ee30fb21f9416f8003258a00ec13191cd086217a48de8779236e1da4874828184262922131c00305a20b7c05a80f50392108c77187d90f4e1f9491c8315054e4b1401d8ac104c610c4901877923f20a0414885ff051a0ed41ca929f2286516c632826711e10a3616f92c505a202d400180f5054e07242118ee30fb21e9c140828b05de4894937863f0a0644241098e4718162f9c125944485030d441be837306a6450ca2d8e5104ce3192131cee30fba20f43ec87a70bd20846108830909e613ec1be829084230e541c08acd0331072621189c3258a000c16882df1582081c0e491f123e63e6421885e90066477c10890f3198e1da48ea8d71030a1ca449d83670cd508462f4858f0a8e084c070872128b620b4418912d247220f46e441c9840e4b1416f8ac10846270c16881c922b63da48ae84310bd21ae48aa85730b3e20e4420883b0fca48fc3fe87230ef2454c10884372a5208968688213037908465e3845922160384a2d41c9840e4b1416f82d105ba08440e491ef21e210c43b491d30a8a1ca421741c9840e084496282df1582108c35c81c921de10c48ed81c70e5244a20e4c2070d72000c0e285fb042208cc0198041258a0b7c5608423054e0c540e484f509f2150c2a08d31112e0aec1d1837d06ae4a34420883f0e6a20a431281150cca156c411807b0f6a013c17c41c9840e) (q (ReplayFast.packedGroup 6 0x311466083891675025613880a2811b0af415482bf1f7501ee551838d148d01d600192f880df1664093406d8006078202bca430232297a026c2710da202ca01dc669008500862508eb480231b1c3668098801f3bac1e785272115003628c8fce80171c2423940098012091411f8fe880133f241218fb8800b17e4a6d400380da00440058003054e001401080090d7214ac2fd824306a615d415d800d0f5620e442887930b4218941188559001e1442019c02314e100260628003002211ec02b800b0042120c892887b0066045403a804700121d1c05b8d4d24de084c28090c700c622da019c0c50006004423d804d054e01b40058005090601d40238009007600cc892403b8d72090c01d404d8006004400584830902002496282d105be023c0e0815f03ad008601080030022013424091e8809b00440238009000601d423d91e3006749bc04e8505032e068c62c40058022000c2418004804301340084005a58a0b7c560806d002217ec0e2800900060b748f7848123d6001415d87af0f5a133401080330142024467a91d30ada15141e184fe8067000c02b803300da03d40e292c523ba0f14393805100a643c41fa91d28043002404680d6800b002c03692c506a20d4c002912a8023011c16f92c50022002c001806d00120b440e0920323e61094010808f22860d4c037874706c901be08a8ab480434b1416f8011001601b4037800500420d4c8a1406f80220b7c96291f3000611e490580c510f5008600882df258a00248f981c1240610945a940118022002405b401180420044023800924de03bc2808271045651b449192e10932342c1f8833d06e9008693781df0a020b7c4e192c500460024168827107f22244a1c8455013a1d1c00d806325720014541401185be00448f689c307fa004400180570286002c00492c505be29f404781c280234b1416f82dd15ca0c5416e82df0006270c004806d00ae002c29683c1006603d40e2847f05c63c24785801123fa10a42b989750fb21f8c91c92250e6e072489e87292206151c02882810426391c2a4876f0e3e179c2f180c30bfe025403d813f027a4972008c08700de44f443d835307fa10ac691400b80160b7c96291cd235e10ac00582df258a473402b91af2396000c019802100160b7c9378501008e3ab400480630139002e962800b0006120c8d6400b80da000c02b8009054e032c026800b235612048d485750a5617ec01980f5038a11ec8d380e5234a318c07190df00223352072c0a109961dc420d91a3086e014c2a286f48017032c2ba804d0a5601b42fd800300ae00cc07a81c50012270c1fc847b090246a48d591a70922002c8d2887f21be038e1e2809719b5032e00184830012023c88c40578006270c16f805700d3032c7c5405780ae000c03689c305be03140348f990856270c16f82dd000600240368057018a01a47b2835304863ca443d8c5c80d3120c034405785be4b144e182dd00ad032e2418f7c80d33d7403485a303823e3a01dc35300750316004808f808e288a037c4cb121d01b616892c500de457403782d105be02d400489c3000601b403a808f07f2011c937809d0a0a11ec0cb81a3093237a48ab409181421dc2047c2d105be02d4037800922961ae48ad85e9258a023c213816522a9023e6b58d67287201f2036c06f00da0b448ac406d85a201bc8a582d1138601bc7b482d105be02d435c8003138601bc96280b522b60ff42f4866700da50e41b6807d1d423612037c2d105be02d4026c4830005002e3e480250ee1002600480030906002a004c00b0012270c001806f07fa0fe402685ac80df00244e192c505be0b741fe83f900de0134266406f80161ae400489c307f20ff4218806f0846000c16882a7009a023c04880c508f6455a062c6b90a4a071c23d91248123448c8aa82430319023e93785030a4a1ca44788ea304960d44048808f1f1e052487540919ed20524868408f8ae60f140e285fb1a620aea037c00913860b7c16e83fd07f201343f7403b87360aea010c08f21d1002e01d92c505be2b04010842300161f6441c8837235e47c42f4843123be21f40e1872911e23154879400b807600244e183f907fa4b1416f8ac100420b4405a9239244a002c8d791f10862477c1e28573039244b403791e7092221fc0ff406f8f4e0b4416f80b5038a0a9c30084750ede0bbc2a3863f21e5002e3d3800913860fe41fe80470006008401982d105be02d407a81c5054e0f04005871f011a031404893830c7e1c34177828f051611d42fb8351116601bc8e18353227103163d387e5247200ec00489c307fa0b7c00182d1016a03d416e82a7239610c490081c9228205843f74091807600244e183f907fa0b7c001802108460b7402680330bd20a04966404d89220132047c5e90501013693782710a0a119c95a84cf021222dc4a6400ba47e1e9c01d800913860fe41fe82df0042108c16e800b00a2013421890fb2a624b3493784bf0922241a026c00913860fe41fe800305a20b7c05a80f5054e18fc177828f08ea0134904843107e901362fb800913860fe49c1802108464b1416f8ac100062abc3ed872300760ff4026806f892232849788466809b13dc047806f0e4100ee00489c307f20ff416f92c51582008400182d1016a48448f98431007601448848cc7194211e4905403b8846) (ReplayFast.packedGroup 6 0x39e17e824e81832db46f08ecb052227c45bd80c116be093c52783390e0e039c1488a4f13e201cc5864291849e008c5c08a4f0cc212d4190953f0e3a2e1417f8b5e84a703b402c424f97060bcc5b68cb1037609bc25d88db0ba607c414881f106c212ec2bb8253049d0d860118ee5255d0bce5c182f304f251045b6432d8b3222a217fc1b317060ce4a5a87d110be1874259867316190bf6527833b16190bce3f48b6c85bb045408c8a94822f045408b8b3a853f331c26884d305b908d604c8062844f1144540410597f2307c53583df1831007600e832c81c700d4a6c40cf8ec20d8204ac2d505e6076a016c10507760b543888609005a0bfc00d80ed044e0ff2016c02d053e04141dd8267046a0bec17e82d5268614842818095019e220407680e2805b04141dd8267046a1acc01642ff839a1af40698106853f04141dd8267046a0bfc3888609039a14dc362810f0d7a06f2016c2fb068200b429b8ed6846b0b5430492f7053e0d2c1608094805b0b54067826707760d0417e9345012a0d040769419024e4d0c11a93c90a1e3f042ba842b10ee00b401e8f18846b008c5d48bb314b62e840668bb507f21c140d5941f1671041616a8235069d038e070800507ce04140718b36820b258408286fa81c70b84071847923810b86004823f08f244da150c96112bd08d616a86090c5a19ec38581cd05420bec137814701a254b413286a528fa08d2150c2a1053e00941704379892e0b6a1bac09924ed0db6541835d04dd07f6172863a828f092c0a38698830f0d140fe8a82808301040c341638082058a1b4c04126e90d96020939486c301043b541938082064a108c21104090d7e074827e86bb0b8c1a641e38c0a078a1adc1070f410c5e2c08deb0866176a091c0190245094e2e9824b028e19443898cb7037a4b9c18b825286af07ec5d3435595aa0cd469f43538de626dc22342918b5e16ac14843498e023392190c4b526c90c7e919827284e309c4208415b84e2056a04ec27101390a9613882a4815309c4054430b84e212da184c27110f1037e13880de860b09c41a4412384e2048a17cc27107dd0bce1388d06820f09c408342eb84e23f0a151c27105450b8e138835c85c309c41af42df84e2124a0d3c271034d0b7613888de85b709c454642d184e2107a160c27112c90afe1388de8857709c42c242a984e223b214ec27113150a46138831e851f09c4340428d84e224da145c2710d61098e13888c2846709c4482423184e22432117c27111f108961388684842309c490a420d84e222da103c271111107fe138854c83c709c42d8413384e204ca0efc271189d075e13894ba839309c4a3a41c784e2546a0e2c2711d710576138815c821b09c408641c384e221520e0c271249506fe138923a837b09c437e41a984e206a20cbc7a112d10646138860a831b1884021418986f203aa0bfc93f024e05ee1f28c4682cf0acc15a804282cb26f45fa41618c8e05842d4867482c306ac9e6415f822603aa0a4c1af1575049631586330a3d047e090811d0b6a0c64021411d822a26bc54b411b84e2059a084c135016d03d6175800305d102ae9a580ab088503ae808804f809e270c79140cb8856046a027c037009e407494780cb1f7e1f6c391901b009e4074732806d00863ffc334821b1589032e01b806b009e407429681cf203619fc07a82411fc2042477187d90fc61f6c3f287370e4603ac80c80cb2026116c7e8811b8bd22612075d01b02123b8c3ed8723039e01ac33f8db9054e013c80e80f504823f8401b80e3095603ac7e882570fae09cc2f0811f0ad21acc330861f0512010a075cee30fb61c8c3ec81bf0a5a0f044c28547024a03ac2ca861a8213013c80e80f504823f8480d852d0852166c80a889d015631547e840f5839e01ac33f804f02fe4072079c06b00b103961208dca81c7013c80e80c308564042061c0e301da3c8c7df803501c2013c80e901b0cfe17a44bf89a51fa2404c23182410185038e07180ed20223144027901d0a5a3c8c070804720360ff41fc85e911a2163c21b8fd12726328407240e3a0220384027901d203617a40768f2318a2234414084371fa254a480988eb0cfe086c0368ffe818b0a9c97c82c68187116c7f0404f809e0e1c791404fa022406c9628fbf01c63f442778e470496013c7ff88c7018a2afc1fd404fa58a3efc808901b01c63f442778e4704964cac7f0806b0cfe013c0618ba9084a088480a8be71bea08a2071c06b258a19fc80d90110a4e038c02780f318023bc421993550ed2014c80940f38846109480a85810dce03ca072c0e50085038e138806b003201640718423084a4054091858101e7010c6f180e588ee405a071c27100d601647ff92c50cfe3efc00c8db906920b02065d37b1d9a12c41ce40c5841a09ca061cf231dc61f8c3bf8c51103a0a9c3ed87230fb248fc91285270a8e0a042018e4712f20bbc125856703361144219932b202a4adc7f0404f809e05ec772404f81863b940769011086a406c791802301c203142c08c970b72013c29c82671f7e4e0c68b40c5804616ec2938f23106e1f6491f81351fc2405495b8437021e1b44027c0230a4e3c8c41b87e30efe038402180751f7e19fc73e847d0e624d545fb8c13009e245a061cee52022030c21290148187008c21185bb0167137c11440a38706))))) (q (q (q (ReplayFast.packedGroup 6 0x1fb456d40f797ca2b7407b89de805329a45f28add023a157c56f80291591047694a83bb023a2b7c30a813c823b047409e41579bc22b2208ecbe515ba1c1494a83150e220cf45558647016e099c53f8a8f0b8e17540f5878b108a216c10e85ef0cde09042c8861706ca1a4c369402980522ad40378be515ba047406a85650ac62b6c55d8a7f02b21c2436c411d80de18bc54b8121023a03ac1c78a7e805303540c4856515b601bca2095210976055c5f28add00522a5c6a08abb0e121b6453f402980de0a9c4d78ce92a4604840218aab055e10ec0148aba831301bc3178a97024204740c4413d952e29fc090806f071e04f20c9c4bb0485035625d81ca804b009404f80d4831f165c1a4404f85860af402740118c9e00444a3413f8e2a238a007ca79001d04f608e80ea826f45ec2fa40df8ca61932026d41905b9006e036801a805f1c042cb81ee8037037c5d481b7077a099c00d8801026e294406f8023027e25f4a9e802f009904de2258cc7053e10c4168404d81c250647e08f2b1f8e520c7eb402f80364a1406f8023027e25f406982ad2a7a006413381b7067a04f440f802f14a2049c02682d50bae1fba026c02301ea185c02693c914fa31f46298c7f0bd6222a017c80101a602bc25e84e1086204dc94b802f280219aa09fc01b01a6099c1a0813d06860ef406f81b7250a28d43418309027e065c08681a70f92521209fd53d24ca020c12940df81be099c00d80d31541037e07682670036034c06f813d032607544b3850f047e1ffc09f818f084a10d40cd41d58326006c08081d5252e04fc10b41d5832604040ea4217828600220eacb0b04a60e540be8c0a8327099c00d80d301be04f440f810101d6050e5338115161504fe01182290866137c2dd413da706153c22440df8036034c1338023067a0d0407680df027e04f44b78cfd04a60e3c0af8a76827f0cf46a4413d8b2204f44d382fb027e0ae47e382cd217e00b431b413f903e085a09ec023062a1c6c6578a951286334c5e585c70e0a17bc424884d108a1e3442f879d2a1a333c09c820d02a604f40ea82511f0e207c075911f02860bec111822119ee19cc8a686430a2104f61d28f4120e63f1c10e813d027e09340c94251847e3d841058250857308fc1648fe6855b099c550801a81bf0cf4133801b14a2094c4b3938301be331c21884b884a72f2c1cf8217a74603aa06fc3bd07760c040e4820d063e037a0fbc0eb29360b0c1569078821f043c86440cf839e085a062c159019e4cfa02dc4e100b600ec0fb90c921d9016e06281df007654fc011805b0939031601d81f721921b4439f817d065100ee12980ed03ee038436786d109c2510426f83210572141429c846728d609f4062871b1e521fbc4df800100750ae627080ed0032176c28585130b022734183429d8242045c00641f789c230ec3e186d109be08ac236888681e703b41ed83f881e35064090800c811702e447a8bf280b716ec329829d057100fe18c94070085003e8be919901e63dd4293803f001e466c2f4808b21123bac06587dd21b220f402d80e50ff64452045c0f31eea03c473f400f807e03cc7ba80f1001e39fc844403f86b603cc7ba842303ee1f32007c35b01e63dd4078803f062e462c045911506c2178437281cf007a003c3ec9239155220ba1b0c0f31eea46644c28e6b21b1022e0798f7506b600fc045435b81e603b47ba4339955a413219bcb4505ff048407542fd854e0d6c16342f385920b2c02142e992da0d3a140c4650dbd090e4e183fc839715f4772410991aa4962040cdcf08d603d2006d001021240349628081021240342f0800d084610942dd80b320090036084900d20163ef41748eeb0fb2489400681cb1fbd00360068f21265639bc1258e471f9d042604085e9201502061218fdf02120204805410984863f7c140842302110a0600682431fbe39bc7e782812015090e1218fbd0396090c7de803d0a6a0ba4806842b0aea066480542e99f7a003479082e926e6086480542e98846109480285811bc61b9c355424384863c84006900d201603b496182e884870bcc962900d04863ffa179c04705e610ac212900d200a14e418b42f3a016149c77187dd107a372c962900c85d340047e780cb1f7a16440408e7f17c214ec174889b0d5502068068081200210ac2f4809f0e523f3c78282819e4229ec1404081a00210ac2f485231f7a032c7758fcf0fba20f40728fdf113a4014179887c801b37e4735800d01023f7c8008df91f7a0bf49b981cb847e3ffa040d0011bf23ef40e581350b060bf47ff8db9054e0b1c15885371fda00fc04f8e6f11ba3f3ca438aef20163ef401e854705fa3bac4608db918961f642f087e505fe40241f990031c9a020217fc661054e199c4b1804285fb1094040c08120090bce1228ffe85bb048402142918c1a3bd208bc11705ba2932127c045037e1c32082c3370209039e09693e081831b1c36681bc80df093c073806f004627c452781b101822df42588b0d00e64bf43a9880d26c21d6c4318645285611845c284df16fd01be0608b7d049e12b41278b0d170203045be806f13e23474527406f9702039c12780c116fa19143308b0d126619d443287d505222d7c4318813149e4d841278b0d01ce03045be864504ce118459a8b7f0b8e137c67b806f17090a4607389b5149d) (ReplayFast.packedGroup 6 0x77e07584c1059e3cda0eac58d0911015e0908056805710ac7ae8c851e7200ac7c841d39f4209aa062c33d0189072e1c780f0838701b494a41bf81a606e4175419f892e11020ccc121153e00320cad4a3024d061e2378a2a80af1a9c02b8042814706645d4407598ca32049908c7a80c73b9401d801b026a008c13780d100ea2a0c0518063037206a421a85bb0f86077c36486d105d222ec261822502162a1432887ba8147008c09a803b003601d4541826f030e154c15494fa80eb00ec00d826f04be01d44e18023032a207c21a85bb02fa028a0cac03b003653c4011803b086a504a01fc6b3007d057e1c9815e8217067c0ca81bf021603d20dbcc0313fe1144603404d974a01320c6c2d51bc9062e12282e082df207c12293c8820f0eec083411b80ae03ac48d8945172102ee3e9876527e900ce01980bb162900ce0198278817702ec05f80f10066280408d837d071e0e5494a8bef17a630cc18a86bf17be29c4095811506261d4c3aa87b30ec20bdc9ee8a0a82374a142558c07096a29c46128115025a541c97440bb8fd2301a019c0bb18662c54078839502362fec0198101029b045407540bb8066046c5fd80bb17a603c458a838f066d046e019811b017e12cc38383af080e2c549d78bb28237510460340bb82fa006486486310e220334080801b00060cf40748455007626ec185815705b61a8405d81250a79044e039838f029a044c0b7410fa52a212a079c0231586113455e40b3a7ce30da01dc435004616ec01d80ed0046038408d80750316070c0db81cb15221f0c08780f301a6099ca36828324ee51ac15f80b3252e05f406a827113624b347948057017e063479e41cb838610cc0c5811b021e516494b41c38316070c09a811b03961a1c48a817d00461b3c1b641cb8d92062a0e1c0d50699062e01193e282371b4429b80230032046ca7d895d051e18d208dc023023504be29b849b0b6d03c608180f104f1040e081944118f903c60818d41031602dc6248103150e51045d9801b065e03c2081cca5150e04bc64c8645024e045425781ab025a070c44c814b08c21d6c64f886311fe040a0e1c1c3150d062e63e84e1194e072c65287e9024e341463784dd0316327a0e5c4e1194e2a1c0978c9909ba049c64f811508c21874404418b8e062a1c0d583b70fa61f2c3e88811025e062c64c412f825e2a1a0e1c33b1765069e1938cec825f049c0978ca7034e31bc6828ef50fa61d949fa8126834f049c0978ca7034e31241c98336834f4a540978ca7024e0cf41a18c5728ba3292097c70f09c2321c63e8ecb064232442278a1081fb33c424680fd025d066e64e8c6a80af0dc402b41998ba22eea0cbcc630801062e0b686db01cd05960e186a50d22173c3c0410daa7e141c076805900da043401185bb112247247c4909b12fa059410c80bf18161f9c533410d81da01641a6834f00b2000c05781b926ca51fc375924d09ca03a426e810d04d905ee0bd804301d60ad47fc417b82f6453416680b482f70acc63340e7895e039a072c52f01c905e649e817a82b706740ad41578a02055a012c01500490076009801c81c700f407141498356052209ec19f02790516388856a80cb01940a241638a4e06620abc50d07b9055616f8190827b065415140f985da0b5a064caa50192255a044c01b0111032630181e2818b0a9407a40bf98122ed409e80bf178609a461882671406032461a80c5182a2c5c50e8178818b031409e40c9827a138460a80c5817e2f0c1348c3104ce114c50140bf827a1c741d280bf14060c845398c27136604b407c8c3509c2137c58b8c2d0356056423080c5267e03243b18c1f102207b41e8848a81f304f438e80bf14060c84613802318622ed407c8c1509ba2c5c4508c2c81f32ed409e80bf1406008c61880f917e21c043598a730846138c58b8395022a127ca038299079a4a54075831b03e502fe1d2813d037602fc3c88c31250a32f42558c2714e604b40d880c5162e30d45da8a73027a0e54a839464818b137c58b80c5185904f660481550e362ff458b8385024204f4075415582aa30c458b81570e1e29cc08a84e1182a114c2268a03183e137c0dc817d252e0c840698c2d040e0bac613822908c2410c2f4904082ab2c5c5da802314062ff41c48155186a058c60a8c0914e64fd43af8761102e1f3ca7e86d5089e307c7658c2702da137c61641558046280c0aa8163182905560da83ab0f9e20ac3cc87d30fea1d946b683890b3a0a44124932307b205544568695089e1dd4241923f081e10b20c4c25b04761a840de4163962e058c0ac817882c7058c0bcc4dd1859058e0b184e11869058e58b8a730046280c07b8bfd037609a45e18bb502c604b46048cbd184d055e61a8bfd162e3bd43e9876514e630d45fe8b17071a4fd207bc15901ed04f65398931162d0476a958bca81ef3bd41c6933903a500a60148315252a2f9413c8029159251049f39507005304745648029288203da08ec0290fd22b22014c06f0052047c08e8adf02ae2b643228ae10c3a2f9456e8701078e4d4442d88630f964b3c56d813d0f661e7440986bf14d22aac0c5930f2a262a3a09ecbe515ba00a4570870115ae17141b48ab51bea16940bc411d80de00a45708adf0c3a2f9456e8abb0b86166453f402994fe2f9456e802915761c24037838909be)) (q (ReplayFast.packedGroup 6 0x3e02493bd007a03b40118079009e04c40078dc300b200cc00c8a51060a014a007c04f03464ef400784bd04460242027d3bd068e0c4425e851c80930124087804e801f06e4175800e81232944355404f809e01e601d803d01da008c02c83f9168e00cc03c84230af60244528805280f300ec07680e100f217a47bb90db273a45fa027c049007a02fc0278a5102860032027d29514c1012601e804909ba06e402d8023006628d4a208a5101d2075c029929521d9012651a94410e2a008ca0980d310020d4ca36822b02760be425c820c807b03b4104403980462d446a340279efa009c79b80391cba4d0c4d0403994a200e40138f371cca03d201cc0271e6e01240138f3703c2009c79b82d91351009e08c81cf00323df40138f8900c630ec01c85830e5a3db46dc82c50556013c7c58f67243614dc304812f028e4caa013cf7d007a046400f81cf0bd2032c215928f1e961f8c3ed87dd04ae1dfc391883d024639cc2b680270d66029c3968f6d158a535c1df8661054e0a247c541239efa00f400f80cb1e9610ac2f48119094615b43eb4119803e073c7ad8f7d007a04647c483e70bd215d421584a28233073c031872d1eda00e46dc82a70242013a01cc0631eda10947c0803900b61842067c03d0856058a053c243132101a612b844b04ee0cf41dd83bd04c2153c053403981d600e47c2847f1ef900e606780390586007c40e877d0fc214a40348f7d251e0f3c7c48423024503be61d818481cb008c430402181a2008494a8d3a812f12bc93440218042025c6c3402181e2039446b8d3b15a22dd40d5802101a24fd43b087cf07624eb41958653098a334a010cd8501ca34ec3838b7501a22b442f993df022a0f7c0cc80211af204ac68493ef1006349a072d29501a303946c380d11a76006c43040d195a203446c28b750c9603c2068c0e51b0e2dd403184df1afe0564568811501a2350431788d91a7600cc352817306e6349a072cad101a2025c69d8d4127be039204bc09715a1039656880d11a82006c19e8d85146200cc68486ff0c3a06c403981a681a32dd466981cb19a6046417f409783661c0c35983af19760edc3e9876527ea2dd204ac023006617a400f8aad0c4e138407d409381c2520203cc0ed2302467c86e8f79042601e203ec4970aa101e607680e11ef24e7486e405b8046016c9f14045a706034410180ef008a093c03281c880bb17cc09f90ec80a71aec2f48bd480a319c41918a92806b099c01a40379cea100a01ac8e50035007e4e18037003e47248d5807900c61cb48b89099006a011439291b9117a0a9c1559227229900d60319171006e013c7388db8803f01e484c852f0b223e1c8d5842b106e01743ec87e30fba1cb4124881f24721f943bf883d045a08dc01a911f0aea0394029801f08a2025200fc0792356207c396807d23660f5c29f8093134e014417d86b52396007c465409380f2090484c407d80f2207c396909924fe01f2029c053012615548d94095806e025493f83f91411025603c8121134d00d603c91ab0856017440f8035006e490201ac07921323e1c01a85e11876472429791ab085620dc02e87dd0492207c41e84a31b9615b43eb911e80fb09044d34079a35600dc13f80511cca472a028c48301d500de04b805100c600dc035c02300b616ea028d1ab00d603848e4842b00a242644ac90e500ba1cb41248237274e01e431f834507f2006a03cc0e901de0bec4d380450381017684c937300ba36e2028c037235610ac014806d22e2050452880ea806f025c09a909900fa46ac0358037012a472201bd0e500a200dc035842301c2018c01d9171067e4e7403c84f10a621cbc8e5922503ca07e407582f1022e0b648a6413580fa439421191ab01c203b44bc8f8680fb01f404bc0ed1f0d01f603e91b903a207d48d5813d239204d488f8579012e0604962909883eb10dc21c9529236501f603e81d181da07447c3407d81da10cc7c3807d2391074601d91c9027b01ac2188cc703a21da409e41d1a35615f41fc8ca114a246fc23c80ea80fb01ac03e813da36646ac21580e11f0e00dc94787db0ff202bc97091b90872115a03ec07d2a510256296842b1f0e03848728959273a426419f806d22e101f68d58f87006e4a3c3ed87f908560384252405d8df60a9c09082a7213203ac4d382c3059e04f48b891cb0c12017497d820c80bb0b0c8b882cf23960744153805d25aa0b049a2405d93a6027c2c880950776017412a823904ea08bc03e828880bb027c297824b04ae43948d5894d261610aca438e0f1f0e0174143883680bb37548d982ef053607d402e80511f0d0926396881f00c6472437d824384ae112c1034241903e47248d5842b024208de15393a7046e1bea11fcc3b1205086e61d899a83ef1c6461d923283e3008c61d89ac82b730ec0f840a782b6029c0d441658e5a094a046c1f7011a003416482b320ed046e3f78f290436020c22586aa810f09a404389c30451021e0ec8063010e046c1bb829700ad046e031867d023605941bb422981061fac1b741d983b203aa111d3bd08d6261a110ccbf2099087663b93af16dd081e04f8206842f0a4c1a6420793a609bc2c583bd037907be17d83bb077a0d620f5cbb700e62a2a0f1c02302062e6c1c48d5c83bb038c0ee41df83be078c02182cb1e31078e16482cd1e89) (ReplayFast.packedGroup 6 0x234c5b1400b8012002c9ad94410016295c0048001062a187404d802e801700240009441003a0c54005806f089a01bc2cb81b3296a1f3c415843d0fa21ed42718031171a2d6476581f304f60a4c5a64031836612cc30e8701296a33e4a4c87ce801706cca208001062a1374093859907164c84017861d17310026a2080ed037200640048b6b14b22e7400583df01d22e5c25a813307ee0f8c455400ba8822e7452c806f089a2e3c76583df172d0026a208001062a002c5638d5f03561c1400480391a9e3b2c6ab84b1022a518c2af8bfe80132b1c0d594411abe000400e800300c60c5421184dd1ab231cc08a84b302b24cfc528876301861d5c1e5893d0012025c6808d5704862502005d441003a1c24005803109ba2bdc04d87ec8063510400e800b0e1200042719327006e2ada00ec34f0001002ea208001001600741b984e3006200de10b81f28063510407d84d5089a34ac76583df1a59007600081af062a02eca46400b80020c5426e800b0fa61d949fa83890b66328a009c001062a006c009801d006234fc56a8b7900161f4c3b284dd0b66360a018c01d09ba00dc000801b00622d745b98127296e1a5c19640378002006c0dc84ab29f20432018c0010036004c2838701062a00c401d81ab006e28d4a248d391a7a1a5c0ac868e80772ae456794b7264100de28381ab289201d469b88a11a7100c6009800100360c542cc84452892319200ec013004600744488030803b00740098001062a2b544da87d30eca2b54000801b16f2141c9fa4031803a000400d8031089a00dc5c484ab0076034c400835329e2089201dc001062a008c565944929b900de018801d0026000400d94b7006e000418a8a4d28462b4a01bc50700020c54a5a87d30eca008c99186dd109e4fd467e4031803a004c000801b062a00a44da87d30eca01bc4e293f4805f164c702401d8002006c55c94610002006c699844d1a6a03b403680131a7e165c55c81b900c62d740d5802f1a2a00741ff80311a7205a40e2803704422fd201bc00101fe337c909403182b24bd49848170803b06e494b94850dda17649b29391038a05a427140138002006c031870f2a7e138426f801301a606fc40081ed06a6067c0de82d102fa045c00e8d33067217a481584252075007600981b909be138400081ed2a7e1c3c069880106a607fc9c881c502a6067c0de817d022e03b42ee938305a2035c0df84ab00c60c5407094b7296a1f443e987570eca05c40378a4d0672074c33b814b0bd2038c10c812b006e3f62009c4e12a7e12ac000801b062a008ca6e8013089a00a46998709275e5322009d53f0956000400d8315159634d4384821c80233a8c2c38952801f040c0f1839507162d9a000c011001e008c0108001252a016c90b80470a0e531427086a5011e4b7a008c00f252a17cc87687150002011c32993930d11003e00081b901da011c00783f907fa019c00384b501a618fc0f08a511cca21fc05480f4801f03b41fc800103c200042be84b5008e4a540dc8011001e023c73280f517e6022ca36819d0346267499a826e801f06e4000857d002212d4023800f27260202008c35f05d5003e000804727261384a2092950d5603b4361820f11aa0762003c0d92a520f846874001800e003c0008031003a004415380ad015e13840768059004612f452880c9130600ec033802106ae01440068013032a11142cc811516f100ee102865d0d5d007694a801d00d609bc12f803b004600842f98507242d00ee07680590e1e08f426f86c7018251b424b84db046100c6007800104fa007694a82d70539004605784e1000203a40dc81c1252a03b40308164800303b402c8001096a001c00883f8802703b4070919f1ef242340529188802310c443f400181da016425a803b01d2003c00381b90046004c1378129002205741fc899701b201140508437017200c400e86c327ce101c2cd803d166e000490384792099000601184070b3600ec07680e105c203ac00084791f5100f601d80ed01c247bc8158f970002429a00ec03b0046038402986bb020625ec841401181da0164003801304de097c07481b9002213ac0aa401181da01640038013096a003c0088091008a03e2009c0ed04ce2392008c02304de4d2c04893e7080e1134082400f974e1c54003800f00be06e451a825f0322099c076805b05d651046f980230042014c876833300ba194ca96862f0aae141c15d86ad0e5a0254410400f800e28d4a208df30e2a008c008809929f60bd45d38267017a294401090ed00a5001e003803b2882003c02481b901d22d1c03c80a7009e004c28481cd0a3607f2009c0ed0092001c0dc800f01d200ec5a38079014e013c1fc8059007a00740579441003a004c07493bd004613ac04e830d252a0b5c4ce8a830526254a04ed441277a1bdc32d807d252e4a5401180330c2e09bc36182d701662a0c0ea821f024a042428b82470f363c3200ec02325c2007437b929703d21be4553809d09ba4a54a768a82803b4ef4011801d1272288c94a8b3c814f03a41754079a77a0afc23585130a0a146c32b404f81da03841388f29259a33ec79e400781da012402781a3033a4ef401e81b90046038402c8033097a198438a898700b629440e68b470d82504c40083531752299c5858c0101be0a2c08a859b006240cc79680072099))) (q (q (ReplayFast.packedGroup 6 0x1ae4051cc6b1926066a042c0a7010901e64e18078810f0a34062406980d2099203cc21b250a1c640fb80cd0b9e01e404d8d0e80f301e438c80cd0b9a08fc463815b040e07dc03680ef01ca0fe40f88a51010e19ac06880a2810f3c441b5887b031a067425484bd0686021a03cc71902b630ec04d8136803f009c10c801e80cf54f4006405d81e231dc228803c801b003405c8f78801b29440068f6f00ba3dbc21580670b223dbc03c8f6f0f2e0034732889d1e6a0f9c06540799cca3ddc2c88f3500f20b9c43a407985ce01e2065d3a70592009a03cd113019d019e7a48f6f1eee019c0658f3480cf29440068e6500bb120c7bd4053843243ba020c6ff0c8a039c02081832a3220342f1866c80a3022c660807903ee33142278cc309c204847588cc9032600fa01ac05b01a6014c259811500ce00d419e80a500a20394078855f018500d6033805b01a6014c25981150356048402e803f00be0394078870502a2157ca0f8091208e12d401a40d380b60d0c090805d02be029c02f40d19386207a066cc3b0be9032661d94fa818f0de40de40c3864e0582060c4b128c501960329382817b0cd425340418dfe010201dc03b004102e694a80b8815730ec03180aa817330ec04540b78242024c01f40af981601cc02440a789c2023a034c2e3046100ee05780a7089a00ea000c00100d102ce00092c68163000408e40af8002061a056c001036d02ae00089a28153000446440a7800228aa052c00112310276000894c8137000406340998002195204ac0010161024e00088b481230004517408f800202da045c00104f10206000827280ff00044f2407d8002289a03cc001142d01de0008a1880eb000450f406b80022762033c00113f9018600089e880bf000450a405d8002281202dc00113ad014e0008a1280a30004503404f800228a2025c00113cd01260008a32808b00044ee403d8002282201dc001145900e60008a36806f0004507403580022832018c001143500b600089ec805700044f0402580022902011c00113ed007600089d4803700044fc4019800228f2009c001147d003e00089da801700044fd4009800228ea003c001144100164f1800180125104003800509c252e407681b928da03a4175800100da1c3c031853d07f2002c2618203117206f2005c0ed2a7e0fe426f80e9037212d40eb800100c601b4387800b04ce158c4fa81a10d3e055c06282290199002e26f84e12a7e1c3c011826f133a233c54180250f0601f40c4400781da0014270946d2a7e137c3878001005a1a0c363800704ce0d741a68285119e01fc26b4007800a137c270822b16aa1b1ca9f80010d0600b430b80ed037251b407482eb00c601b45a3870f062a008c1378375003637841fc83d103fe343c5508bd9000e00cc05f8705001629745368a6f14c6171c20a400b98e22fb45d78b1106fa0532003c0ed0002018c01189672792207c07885e9134e004a002c00101da001c00d94411bc24a1413381b900c6008c0368a5101d22d1c00582a7067a00640078983031a0574100800501e225449e4881f0bd2004e076800100c64f240708c4d00263cf47ca802b274d004e9af87fe800b000403180ed01c20f9c00282a112ce0f240498b36801f000419e82a704ce03d40f7846b001e004a00cc00104ce39cc47e8206802703b40388950801f000403180ed01c20f9c00282a1079226fa005c00700021c749428a51003651040dc8319009a015c074800100da03b41338063006a259c4e9820702aa046a004c0010046004c06840078046001c0078013000e0024005838d0031001e0038423000200c40099441003a0a9c001800100c603b400f85e9263100c62118001004600c41538003020600040318b4701da009c070845d0ff21f6c41b80050486344a018c023153e0bfa003c0010062008c0689441003a00dc5ab834d0066138c076800100060fe440f83012706019c106825f07fa134c94b8006806f0004018802301a2510400e834d052607cc271403180320004031831501da038400994410012002c00e93b5071a0a9c00187d3004e1d940bb8111005e165c2e1909b0c2e14cc79e873321cd00be9fa8028803300dc01780130016002438094410002018c00c8d45005231040188599072a12cc25a91c48033510400e80ed09ba234ca20803b00322a1401c403b80020c541ca809b05020c3c20c8c6c807300040318003168e012c15380ed01c2009c075834d04de07ec689811500ed006600080af015a510400c88ab0072042c4b5820c807303b44c19262806f00bc009800b00121c040009441003a000c07682a70372018c070843701a63b2c22b87f90fb600c405680af08624a5c917948501b622145a386f30c264e0c1b38179004e20dc689403180020c546a2814900521f04a608d42805f004c0058009288200742cb802f1d96034c0768423037251b40009441003a000c153806301c2138c4dc803102f2009c84d91c509d6065c5a384d309a23cf40e2823521cd00c66fa81f305260ea2017c597089a1c0400080f318d206ac1ca818f072e34646a58cdf0299002e0048701001600bc037844d0b2e2d84a208b691d962d8c3228a4b0962000418a84e30c3a105c638817f07a202ac6fa402fa8822da4525870100020c5407684dd16ca049c30e84b30b325464438885f26a2) (ReplayFast.packedGroup 6 0x3200dc33b0abe1c140d580c301823442002c019014e12d42558005005600740d6870509ba006c5788a7515ee157c01192e3006e2ada011c7630ebe204442f88170fe2132442c8ab3066200fc55b401b805600141ca8a1d14de2bac2af8645008d006605880a701020064002802b15fa007450e845115ea4bc45734019816202fc05380ab0052270c00d8019004a02dc1ca8599252a000c3a1401b816202fc4e180730162029c011400b896a270c25580a70162541c94a800b017e006c52b80730047009c01b8b86801702c405380810496002c0198a4300c22c440168b190cf200c435f861d10b62c1463887b326c6114402a400b814e02ac014800b00822964073804a801702ac01480230016012e02793c88083029c03981b1008203440678645025a1bfc9ff4041836201cc05880a70cf2157c68e8151278a001c35f8b4a80430204008c021011600a405689cf00224a12010c08b0042029c033805900910086010804b0abe02ac01480a700ce467c4e18f54802300440459295000648a40f380150a0600dc11d4011813e0964a9e80790166096c025866101160ef401b8041002208ec3788051067a4d12028c08b077a071c02586610052031c06e80ad00a2029c033404b9386022c058805b014e019c02580be80b7029c0248067011602c405f805980b2270c027405981120142027c0ab0052000c0274051815600a49e4404f800e0e444a5404b815600a47aa86a8808f1c1430e84711e19010e05384bb063100ee12e81da805301e4014808b00860cf453282a7008e018c7358037009600ec21180a700420124033931906fe013c2288d24809701e40458043067a18fc73583f8808701e4045804b00860d2a025c04b00f2022c1dd808104ba097c1a08301060607240d48037013a05ac14a8318809b0b9404680068097011c0458081020200dc12f825d008301041de83bb0089011e04581bb138601b402c926f0a0202040458e65008e025412e825f03520844032813911261012014c4310051011617e8087000d00a644e808b0102097c12e8079077a0284a3689b700d1007600e8028806f0404000c1c30102026c0479285008a270c05380b1086248bc000898309ad0006040808f086248bc04e804509ba4a1425a8469252a10d421189c3006e26fc0ec824505e613340038db900e200040c5403781ca049c01b822700690116040808f008a10c49174045815a4a14025809b07da54a405380c9138608241dd83bd046601144b3805c808b01141b182628097270c053934b015a017403380490042012c054839508a22dba025c027252a018c3a2404584b20202020c2c705da001a01fc3cd000d00de0478127014e02c494284ab14a2137494a8315007e1afc04089c3008237844a8934f086248bc05281ab01ca01cc0a78753102e114401b8c8d259e3252020c0e101220454795403f816200be0538319009900ae0728005014e033406d83950056035c34b8d6d02b2034c0ba80b10eca037c439888c8057007426e8028803b108c047400f814e0c62002c02b007e003c01780051ada0072015c02b00b500fe053804a80570074017800502b201fc053804b015e1c041ca889f08c200ac6f08044805f1374047402d8162029c01f4007805e014405880a7000e00b201fc31900ad00c632284ad285500be1d7808a805b048406c400d93860032003c007007e1c6c058802f00a1001e00380a700f9001e01f871b00ee03540168007097601ac049812109ba00c404c85971d9641242578074805b00fc38d80b100a201ac07b802c807f00fc053807d0cc202da01fc0a708a6198401f811f00dd00fe01f84dd010a029c0208a9d00f6291c54d8cb9154501061ef8b4119ce03dc671403f89ba02140289285095604840538661017601046758b43022a00fa020c0a70082339c68e8bd68083198401f9407022a01045a040bb814e198454e8a4715462874a0c803e810b029c2288661010a53fc6708de100a22cfca338a98810b029c76580490242045c01f402f875e114c05380bb19ba01bc0428ef50fa61d9401740bb89ba038c0da8451014e02ec551807b148e2a6454e92eb1d961a5c3e98a9b0f9605b205dc4dd01c61c241d78451014e02ec6708b4919d63b2c08a815919e602f410a89208177137405d40e388a6029c54a8ccb1676012426e80f719a102ee22880bb01ee2cfc59d8ecb168204b425788a3160502ee5a18ef5071a02ea06cc0e3007e0362058d29500870d0c03180a702421fa49428de5022e03ac02180b10c460122058d53d01623cb479586b90bd2036201bc0e5006e114464740238046166400540e794b2166406d40af8096166403f406780921664010404995aa012407395070093022c3a480af00ce02bc04580491386009c66b8b79071e3202024c02106860c7402481b100420d0c19e8c0b1b1234342af93c481cf0d546054079a52a022a02ec07900b9000603c8000804301e401040ad80f202b2019c0790065039603c80f081c701e454f403b80f200ea070c07912f9026603c809880ff01e403f40df80f22be201cc0790071008e03c802281b701e452a401980f20062009c0790025036603c8cee81af01e457940d380f22b0a068c0791725033e03c8b9a819b01e457d40cb80f234ba062d2850115020603c8080811701e404540b9a792)) (q (ReplayFast.packedGroup 4 0x1c140d894212789006e466801a803300044e1802705920ac478f40018002002c009c0ab0052270c0e7816e800302044e180790002001c04583bb077a002c00c801d0026486c0d2825f1935004e00382c905e600ec009401d8002001c0058019059201e417d8121002500664e1801e8027270c0e780188003073c03c806301020a9c16a82d301160ebc1dd83bd067a002c009825d04be0004022401b8036082c029401b9386320a00cc01904323222009c9c3039e24bc0ee877b0f8e207c009839906a24e6c1b7400b8116006c040800b2509006e0108ba880333f1c7eb820b1e55004e05c881e8023002c040400d85e62e8a005c08b096a270c053800b252a040401b80e50022023c04e8127086213742348035245e3ca40ec8451001a0e0462f4011806e4a5425d80a70632260c659833d1d46270c04d83f9114a343a006c1eb00bd002e0088005800a022a004c3bd020d001600584b5138600640028009072a00342cc839527f61d9c9fa400d8dfe06ac01981150c3a0cec01385c900e600e2004c005014e270c0048033002601cc013837d006e032a004c0050356006405880a70102092c25a84ab001200b461482a7022a04b435f832517c6025c3a992e90f6620341be80fc80131c140d5855f0676045400d80c10012044c0398007067a) (q (ReplayFast.packedGroup 3 0xa9c1fe8005005d00061fe8003000e0a9c52880a70976010c0008056801305ec0048167016a0b3458382131e3d0026013821316e243a2000c001103e00340ef80a304260b347db400780060a9c1fe8a5109da022c00380090f4205ec4708301068223940058029054e09740d4922901ca049c00a80170abe0514544815f19510026341800e800f07bc12e825f0011000e00389c301160d0c00180110042004a008c0110189004e00080e101223d02000c08f0002073c045801302020132009c08b0846270c080800b0032001c1a1833d002600749d3801a8033000400c8219056d007607280e1007a31fc0488a7d18a6) (ReplayFast.packedGroup 1 0x3c80631386029c00080210116000c0248091006e009c1bd8c5a8003270c0008e1b0016022c00182a714a2001c00480050682499404140058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32060 : (runProg 6 (evenMask 217) (s32060,get4 s32060 0) p32060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h42 h70 h76 h78 h84 h86 h88 h94 h98 h104 h106 h110 h112 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u46 := (R u110 Z2348 110)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s32060 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3697,(R Z7108 u98 98),(R u1 Z3 1)⟩,⟨(R Z965 u84 84),(R Z4781 u84 84),(R Z7816 u116 116),(R Z965 u84 84)⟩,⟨Z1873,(R (R Z5268 u36 36) u84 84),Z1873,Z1873⟩,⟨(R u49 Z2932 49),Z6138,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3886,(R Z7227 u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨Z1242,(R (R Z4944 u76 76) u86 86),Z1242,Z1242⟩,⟨(R u42 Z2152 42),(R (R Z5381 u36 36) u86 86),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3110,Z6430,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z437 65),(R Z4236 u84 84),(R Z7389 u116 116),(R u65 Z437 65)⟩,⟨Z1375,(R (R Z5058 u78 78) u84 84),Z1375,Z1375⟩,⟨(R u113 Z2525 113),Z5607,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),Z6671,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4536,(R Z7650 u98 98),(R u15 Z730 15)⟩,⟨Z1510,(R Z5162 u78 78),Z1510,Z1510⟩,⟨(R u113 Z2732 113),(R Z5781 u36 36),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3498,(R Z6831 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,(R Z7128 u98 98),(R u65 Z26 65)⟩,⟨Z1025,Z4821,Z1025,Z1025⟩,⟨Z1923,(R Z5291 u84 84),Z1923,Z1923⟩,⟨(R u42 Z2981 42),(R Z6194 u98 98),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4052 u76 76) u78 78),(R Z7251 u98 98),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1285,(R Z4977 u76 76),Z1285,Z1285⟩,⟨(R Z2236 u111 111),(R Z5410 u86 86),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3152 127),(R Z6498 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z4306 u86 86),(R Z7442 u94 94),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1401,(R (R Z5076 u78 78) u86 86),Z1401,Z1401⟩,⟨Z2541,Z5662,Z2541,Z2541⟩,⟨Z3318,Z6736,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z749 79),(R Z4584 u36 36),(R Z7686 u116 116),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5194 u84 84) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2775,Z5837,Z2775,Z2775⟩,⟨Z3539,Z6861,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,(R Z7160 u116 116),(R u65 Z63 65)⟩,⟨Z1083,Z4903,Z1083,Z1083⟩,⟨Z2022,(R Z5328 u86 86),Z2022,Z2022⟩,⟨Z3018,Z6242,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4122 u78 78) u84 84),Z7292,(R u15 Z309 15)⟩,⟨Z1301,(R Z5007 u76 76),Z1301,Z1301⟩,⟨Z2313,(R Z5532 u36 36),Z2313,Z2313⟩,⟨(R Z3202 u46 46),(R (R Z6558 u98 98) u116 116),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨Z579,Z4374,(R Z7487 u116 116),Z579⟩,⟨Z1427,(R Z5109 u78 78),Z1427,Z1427⟩,⟨(R u49 Z2595 49),Z5717,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3392,(R Z6761 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4690,(R Z7721 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5219 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2806,Z5951,Z2806,Z2806⟩,⟨Z3594,(R Z7043 u98 98),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,Z7183,(R u65 Z127 65)⟩,⟨Z1167,(R (R Z4924 u76 76) u84 84),Z1167,Z1167⟩,⟨(R u42 Z2084 42),(R Z5358 u86 86),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3071,(R Z6311 u98 98),Z3071,Z3071⟩⟩,⟨⟨Z353,(R Z4160 u78 78),(R Z7344 u94 94),Z353⟩,⟨Z1330,(R Z5028 u76 76),Z1330,Z1330⟩,⟨(R u112 (R u110 Z2388 110) 112),Z5565,(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,⟨(R u63 Z3241 63),Z6607,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4470,Z7604,(R u79 Z656 79)⟩,⟨Z1492,(R Z5140 u78 78),Z1492,Z1492⟩,⟨(R Z2668 u36 36),(R Z5753 u36 36),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3452,(R Z6790 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z4745 u76 76),(R Z7754 u98 98),(R (R Z911 u84 84) u86 86)⟩,⟨Z1799,(R Z5245 u84 84),Z1799,Z1799⟩,⟨Z2859,(R Z6019 u116 116),Z2859,Z2859⟩,⟨Z3639,(R Z7071 u94 94),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3708,Z7113,(R u1 Z7 1)⟩,⟨Z972,(R (R Z4789 u36 36) u86 86),(R Z7841 u116 116),Z972⟩,⟨Z1893,(R (R Z5275 u36 36) u84 84),Z1893,Z1893⟩,⟨(R u113 Z2947 113),Z6151,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z3984 u84 84),Z7233,(R (R Z192 u76 76) u84 84)⟩,⟨Z1254,(R (R Z4950 u76 76) u86 86),Z1254,Z1254⟩,⟨Z2204,(R Z5388 u86 86),Z2204,Z2204⟩,⟨(R Z3119 u116 116),Z6446,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4258 u86 86),Z7397,(R u65 Z447 65)⟩,⟨Z1383,(R (R Z5062 u78 78) u84 84),Z1383,Z1383⟩,⟨(R u113 Z2529 113),(R Z5614 u36 36),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),Z6685,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4550,Z7658,(R u15 Z734 15)⟩,⟨Z1514,(R Z5167 u78 78),Z1514,Z1514⟩,⟨(R u113 Z2743 113),(R Z5788 u36 36),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3506,(R Z6837 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3773,(R (R Z7134 u98 98) u116 116),(R u65 Z30 65)⟩,⟨Z1043,(R Z4839 u36 36),Z1043,Z1043⟩,⟨Z1930,(R Z5302 u84 84),Z1930,Z1930⟩,⟨Z2995,Z6202,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z238 65),(R Z4076 u76 76),(R Z7256 u98 98),(R u65 Z238 65)⟩,⟨Z1289,(R (R Z4981 u36 36) u76 76),Z1289,Z1289⟩,⟨(R Z2241 u111 111),(R Z5417 u86 86),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3163 127),(R Z6526 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z512,(R Z4311 u86 86),(R (R Z7450 u98 98) u116 116),Z512⟩,⟨Z1405,(R (R Z5080 u78 78) u86 86),Z1405,Z1405⟩,⟨(R u49 Z2545 49),(R Z5671 u36 36),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3326,Z6742,Z3326,Z3326⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4600,(R (R Z7692 u94 94) u98 98),(R (R u79 Z757 79) u111 111)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5198 u36 36) u84 84) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2779,Z5860,Z2779,Z2779⟩,⟨Z3555,Z6872,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,Z7165,(R u65 Z69 65)⟩,⟨(R (R Z1102 u6 6) u24 24),(R (R Z4908 u76 76) u78 78),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5337 u86 86),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u63 Z3036 63),(R Z6255 u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4132 u78 78),(R Z7304 u116 116),(R u15 Z320 15)⟩,⟨Z1305,(R (R Z5012 u36 36) u76 76),Z1305,Z1305⟩,⟨Z2321,Z5541,Z2321,Z2321⟩,⟨(R u110 Z3211 110),(R Z6566 u98 98),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z587,Z4418,Z7577,Z587⟩,⟨(R Z1443 u76 76),(R Z5114 u78 78),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u49 Z2609 49),Z5726,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3397,Z6767,Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4706,(R (R Z7730 u94 94) u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5224 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2820 63),Z5978,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3603,Z7051,Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z139,Z3868,(R Z7191 u94 94),Z139⟩,⟨(R u88 Z1217 88),(R (R Z4928 u76 76) u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2131 u106 106),(R Z5365 u86 86),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3086,Z6330,Z3086,Z3086⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z4172 u78 78),(R Z7352 u94 94),(R u88 (R u70 Z382 70) 88)⟩,⟨(R Z1337 u94 94),(R Z5035 u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5579,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),(R Z6619 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4492,(R (R Z7633 u94 94) u98 98),(R u79 Z660 79)⟩,⟨(R Z1496 u94 94),(R Z5146 u78 78),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2672 u36 36),(R Z5759 u36 36),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3460,(R Z6808 u98 98),Z3460,Z3460⟩⟩,⟨⟨Z917,(R (R Z4751 u78 78) u84 84),(R (R Z7760 u98 98) u116 116),Z917⟩,⟨Z1812,(R Z5249 u84 84),Z1812,Z1812⟩,⟨(R u40 Z2871 40),Z6102,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3645,Z7080,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R (R Z7118 u94 94) u98 98),(R u1 Z18 1)⟩,⟨Z979,(R Z4796 u86 86),(R Z7852 u116 116),Z979⟩,⟨Z1899,(R Z5280 u84 84),Z1899,Z1899⟩,⟨(R u113 Z2956 113),Z6163,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4010 u36 36),(R (R Z7238 u94 94) u98 98),(R u1 Z207 1)⟩,⟨Z1260,(R Z4966 u76 76),Z1260,Z1260⟩,⟨Z2217,(R Z5394 u86 86),Z2217,Z2217⟩,⟨(R Z3123 u116 116),Z6462,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z459,(R Z4270 u86 86),(R Z7424 u98 98),Z459⟩,⟨Z1392,(R (R Z5067 u78 78) u84 84),Z1392,Z1392⟩,⟨(R u113 Z2533 113),Z5642,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3294 127),(R Z6706 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4558 u36 36),Z7673,(R u15 Z739 15)⟩,⟨Z1518,(R Z5178 u78 78),Z1518,Z1518⟩,⟨Z2753,Z5802,Z2753,Z2753⟩,⟨Z3517,(R Z6842 u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3795,(R Z7142 u116 116),Z35⟩,⟨Z1048,(R Z4865 u36 36),Z1048,Z1048⟩,⟨(R u110 (R u70 Z1959 70) 110),(R Z5310 u84 84),(R u110 (R u70 Z1959 70) 110),(R u110 (R u70 Z1959 70) 110)⟩,⟨Z3006,Z6214,Z3006,Z3006⟩⟩,⟨⟨(R (R (R u70 Z294 70) u78 78) u86 86),(R Z4088 u76 76),Z7271,(R (R (R u70 Z294 70) u78 78) u86 86)⟩,⟨Z1293,(R Z4989 u76 76),Z1293,Z1293⟩,⟨Z2252,Z5429,Z2252,Z2252⟩,⟨Z3175,(R Z6534 u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z550 79),Z4326,Z7459,(R u79 Z550 79)⟩,⟨Z1409,(R (R Z5086 u78 78) u86 86),Z1409,Z1409⟩,⟨(R u49 Z2549 49),Z5707,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,Z6748,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z763 15),Z4628,(R Z7697 u94 94),(R u15 Z763 15)⟩,⟨(R Z1627 u24 24),(R (R Z5203 u84 84) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2791,Z5903,Z2791,Z2791⟩,⟨Z3561,(R Z6881 u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,Z7172,(R u1 Z91 1)⟩,⟨(R Z1151 u24 24),(R (R Z4913 u76 76) u78 78),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 Z2040 40),(R Z5341 u86 86),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3050 127),(R Z6282 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4142 u78 78),(R Z7322 u98 98),(R u79 Z334 79)⟩,⟨Z1316,(R (R Z5018 u36 36) u76 76),Z1316,Z1316⟩,⟨(R u110 Z2329 110),(R Z5546 u36 36),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u110 Z3220 110),Z6578,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨Z591,(R Z4432 u36 36),(R Z7587 u94 94),Z591⟩,⟨Z1447,(R (R Z5128 u36 36) u78 78),Z1447,Z1447⟩,⟨(R u113 Z2634 113),Z5738,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3418,Z6774,Z3418,Z3418⟩⟩,⟨⟨Z875,Z4728,(R (R Z7738 u98 98) u116 116),Z875⟩,⟨Z1765,(R Z5230 u84 84),Z1765,Z1765⟩,⟨(R u127 Z2840 127),(R Z5991 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3616,(R Z7057 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z149,Z3876,Z7197,Z149⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z4934 u76 76) u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u42 Z2138 42),(R Z5371 u86 86),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3094,Z6347,Z3094,Z3094⟩⟩,⟨⟨(R u88 Z396 88),(R Z4188 u78 78),(R Z7360 u98 98),(R u88 Z396 88)⟩,⟨Z1343,(R Z5046 u76 76),Z1343,Z1343⟩,⟨(R u49 Z2509 49),Z5586,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),Z6627,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z693 u6 6) u46 46),Z4512,(R (R Z7640 u94 94) u116 116),(R (R Z693 u6 6) u46 46)⟩,⟨Z1502,(R (R Z5151 u36 36) u78 78),Z1502,Z1502⟩,⟨(R u49 Z2705 49),(R Z5765 u36 36),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3465,Z6820,Z3465,Z3465⟩⟩,⟨⟨Z934,(R Z4759 u78 78),(R (R Z7767 u98 98) u116 116),Z934⟩,⟨Z1817,(R Z5256 u84 84),Z1817,Z1817⟩,⟨(R u88 Z2889 88),Z6111,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3663,(R Z7097 u98 98),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R Z7123 u94 94),(R u65 Z22 65)⟩,⟨Z986,(R Z4816 u36 36),Z986,Z986⟩,⟨Z1918,(R Z5286 u84 84),Z1918,Z1918⟩,⟨(R u42 Z2968 42),Z6174,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R Z218 u6 6),Z4044,(R (R Z7245 u94 94) u116 116),(R Z218 u6 6)⟩,⟨Z1268,(R Z4971 u76 76),Z1268,Z1268⟩,⟨Z2224,(R Z5405 u86 86),Z2224,Z2224⟩,⟨(R u63 Z3128 63),Z6486,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4280 u86 86),(R (R Z7434 u94 94) u98 98),(R u42 Z478 42)⟩,⟨Z1397,(R (R Z5072 u78 78) u84 84),Z1397,Z1397⟩,⟨(R u113 Z2537 113),Z5655,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z6731,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4572 u36 36),(R Z7679 u116 116),(R u79 Z744 79)⟩,⟨Z1522,(R Z5185 u78 78),Z1522,Z1522⟩,⟨Z2768,Z5823,Z2768,Z2768⟩,⟨Z3528,(R Z6847 u98 98),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3810,(R Z7149 u116 116),(R u1 Z43 1)⟩,⟨(R Z1072 u86 86),Z4892,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z1978 40),(R (R Z5317 u36 36) u86 86),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z3014 u106 106),Z6226,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R (R u70 Z298 70) u78 78) u86 86),(R Z4100 u76 76),(R Z7284 u116 116),(R (R (R u70 Z298 70) u78 78) u86 86)⟩,⟨Z1297,(R (R Z5002 u36 36) u76 76),Z1297,Z1297⟩,⟨Z2276,Z5509,Z2276,Z2276⟩,⟨Z3195,(R Z6546 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z557 79),Z4358,Z7478,(R u79 Z557 79)⟩,⟨Z1413,(R Z5104 u78 78),Z1413,Z1413⟩,⟨(R u113 Z2574 113),(R Z5712 u36 36),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3363,(R Z6754 u98 98),Z3363,Z3363⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4648,(R (R Z7709 u94 94) u116 116),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1631 u24 24),(R Z5208 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2802 u86 86),Z5919,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3578,Z7038,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R Z7178 u98 98),(R u65 Z116 65)⟩,⟨(R u88 Z1158 88),(R (R Z4920 u76 76) u78 78),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z5352 u86 86),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R u127 Z3061 127),Z6298,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4152 u36 36) u78 78),Z7338,(R u79 Z343 79)⟩,⟨Z1323,(R Z5023 u76 76),Z1323,Z1323⟩,⟨Z2340,Z5553,Z2340,Z2340⟩,⟨(R u63 Z3235 63),Z6594,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4452,(R Z7592 u98 98),(R u15 Z622 15)⟩,⟨Z1470,(R Z5136 u78 78),Z1470,Z1470⟩,⟨Z2652,Z5746,Z2652,Z2652⟩,⟨Z3436,Z6781,Z3436,Z3436⟩⟩,⟨⟨Z887,(R Z4737 u76 76),(R Z7743 u98 98),Z887⟩,⟨(R Z1789 u36 36),(R Z5236 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2849 127),Z6007,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3632,Z7066,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3881,(R Z7216 u94 94),(R Z164 u36 36)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z4939 u76 76) u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u42 Z2145 42),(R (R Z5376 u36 36) u86 86),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3100,(R Z6411 u98 98),Z3100,Z3100⟩⟩,⟨⟨(R u1 Z420 1),(R Z4206 u84 84),Z7375,(R u1 Z420 1)⟩,⟨Z1366,(R Z5054 u76 76),Z1366,Z1366⟩,⟨(R u49 Z2516 49),Z5597,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3259 127),Z6666,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z697 u6 6) u46 46),Z4522,(R Z7644 u98 98),(R (R Z697 u6 6) u46 46)⟩,⟨Z1506,(R (R Z5156 u36 36) u78 78),Z1506,Z1506⟩,⟨(R u49 Z2719 49),(R Z5776 u36 36),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3491,Z6827,Z3491,Z3491⟩⟩,⟨⟨Z941,(R Z4766 u78 78),Z7796,Z941⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z5260 u84 84),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u49 Z2920 49),(R Z6130 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3690,(R Z7104 u116 116),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3699,Z7109,(R u1 Z4 1)⟩,⟨(R Z966 u84 84),(R Z4782 u84 84),Z7817,(R Z966 u84 84)⟩,⟨Z1874,(R (R Z5269 u36 36) u84 84),Z1874,Z1874⟩,⟨(R u113 Z2940 113),Z6139,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3915,(R Z7228 u98 98),(R Z189 u76 76)⟩,⟨Z1247,(R (R Z4946 u76 76) u86 86),Z1247,Z1247⟩,⟨(R u42 Z2156 42),(R Z5382 u86 86),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3113,(R Z6438 u116 116),Z3113,Z3113⟩⟩,⟨⟨(R u65 Z440 65),(R Z4242 u84 84),Z7391,(R u65 Z440 65)⟩,⟨Z1376,(R (R Z5059 u78 78) u84 84),Z1376,Z1376⟩,⟨(R u113 Z2526 113),(R Z5608 u36 36),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),(R Z6679 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4542,(R Z7651 u98 98),(R u15 Z731 15)⟩,⟨Z1511,(R Z5163 u78 78),Z1511,Z1511⟩,⟨(R u113 Z2733 113),(R Z5782 u36 36),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3500,(R Z6833 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3765,(R Z7129 u98 98),(R u65 Z27 65)⟩,⟨Z1027,Z4823,Z1027,Z1027⟩,⟨Z1924,(R Z5298 u84 84),Z1924,Z1924⟩,⟨(R u42 Z2984 42),(R Z6195 u98 98),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4058 u76 76) u86 86),(R Z7252 u98 98),(R u65 Z232 65)⟩,⟨Z1286,(R Z4978 u76 76),Z1286,Z1286⟩,⟨(R Z2237 u111 111),(R Z5411 u86 86),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3153 127),(R Z6510 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4308 u86 86),(R Z7445 u98 98),(R (R Z509 u76 76) u106 106)⟩,⟨Z1402,(R (R Z5077 u78 78) u86 86),Z1402,Z1402⟩,⟨(R u49 Z2542 49),(R Z5663 u36 36),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,(R Z6737 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z751 79),(R Z4586 u36 36),(R (R Z7688 u94 94) u98 98),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5195 u84 84) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2776,Z5854,Z2776,Z2776⟩,⟨Z3540,Z6862,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,Z7161,(R u65 Z64 65)⟩,⟨Z1085,(R (R (R Z4904 u76 76) u78 78) u84 84),Z1085,Z1085⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5329 u86 86),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u63 Z3023 63),Z6246,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4124 u78 78) u84 84),Z7295,(R u15 Z314 15)⟩,⟨Z1302,(R Z5009 u76 76),Z1302,Z1302⟩,⟨(R Z2316 u46 46),Z5533,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3203 u46 46),(R (R Z6559 u98 98) u116 116),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨Z580,(R Z4383 u36 36),Z7488,Z580⟩,⟨Z1433,(R Z5110 u78 78),Z1433,Z1433⟩,⟨(R u49 Z2596 49),Z5719,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3393,Z6762,Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4692,(R Z7722 u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5220 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2808 63),Z5958,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3595,Z7045,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3863,(R Z7185 u116 116),(R u65 Z128 65)⟩,⟨Z1171,(R (R Z4925 u76 76) u84 84),Z1171,Z1171⟩,⟨Z2109,(R Z5362 u86 86),Z2109,Z2109⟩,⟨Z3073,Z6314,Z3073,Z3073⟩⟩,⟨⟨(R u40 Z360 40),(R Z4166 u78 78),(R Z7345 u94 94),(R u40 Z360 40)⟩,⟨Z1334,(R Z5030 u76 76),Z1334,Z1334⟩,⟨(R u110 (R (R Z2399 u78 78) u106 106) 110),Z5572,(R u110 (R (R Z2399 u78 78) u106 106) 110),(R u110 (R (R Z2399 u78 78) u106 106) 110)⟩,⟨(R u63 Z3242 63),Z6610,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4472,Z7611,(R u79 Z657 79)⟩,⟨Z1493,(R Z5142 u78 78),Z1493,Z1493⟩,⟨Z2669,(R Z5755 u36 36),Z2669,Z2669⟩,⟨Z3454,Z6791,Z3454,Z3454⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z4746 u76 76),(R (R Z7756 u98 98) u116 116),(R (R Z913 u84 84) u86 86)⟩,⟨Z1800,(R Z5246 u84 84),Z1800,Z1800⟩,⟨Z2860,Z6022,Z2860,Z2860⟩,⟨Z3641,(R Z7072 u98 98),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3710,(R Z7115 u116 116),(R u1 Z8 1)⟩,⟨Z973,(R Z4790 u86 86),Z7842,Z973⟩,⟨Z1894,(R (R Z5276 u36 36) u84 84),Z1894,Z1894⟩,⟨(R u113 Z2952 113),(R Z6158 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3990,(R Z7235 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨Z1256,(R (R Z4951 u76 76) u86 86),Z1256,Z1256⟩,⟨Z2211,(R Z5389 u86 86),Z2211,Z2211⟩,⟨Z3120,(R Z6450 u94 94),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z449 65),(R Z4262 u86 86),(R Z7413 u98 98),(R u65 Z449 65)⟩,⟨Z1388,(R (R (R Z5063 u36 36) u78 78) u84 84),Z1388,Z1388⟩,⟨(R u113 Z2530 113),(R Z5615 u36 36),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),Z6687,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4552,Z7662,(R u15 Z735 15)⟩,⟨Z1515,(R Z5169 u78 78),Z1515,Z1515⟩,⟨(R u113 Z2744 113),Z5791,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3508,(R Z6838 u94 94),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3774,(R Z7135 u98 98),(R u65 Z31 65)⟩,⟨Z1044,(R Z4859 u36 36),Z1044,Z1044⟩,⟨(R u40 Z1936 40),(R Z5304 u84 84),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2998,Z6203,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z239 65),(R Z4080 u76 76),Z7263,(R u65 Z239 65)⟩,⟨Z1290,(R Z4982 u76 76),Z1290,Z1290⟩,⟨Z2242,Z5418,Z2242,Z2242⟩,⟨(R u127 Z3164 127),(R Z6527 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4314,(R Z7451 u98 98),(R u15 Z518 15)⟩,⟨Z1406,(R (R Z5082 u78 78) u86 86),Z1406,Z1406⟩,⟨(R u49 Z2546 49),Z5686,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,(R Z6745 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z759 15),Z4604,(R (R (R Z7694 u94 94) u98 98) u116 116),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5199 u84 84) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2781,Z5861,Z2781,Z2781⟩,⟨Z3557,Z6873,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z7166,Z88⟩,⟨Z1129,(R (R Z4910 u76 76) u78 78),Z1129,Z1129⟩,⟨(R Z2029 u111 111),(R Z5338 u86 86),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z3037 63),Z6262,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z323,(R Z4136 u78 78),Z7305,Z323⟩,⟨Z1306,(R (R Z5013 u36 36) u76 76),Z1306,Z1306⟩,⟨(R u110 Z2326 110),(R Z5542 u36 36),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3214,(R Z6567 u98 98),Z3214,Z3214⟩⟩,⟨⟨Z588,Z4422,(R (R Z7578 u94 94) u98 98),Z588⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5121 u78 78),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2610 49),Z5727,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,(R Z6768 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4708,(R (R Z7731 u94 94) u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5225 u36 36) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2826 63),Z5982,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3613,Z7052,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3873,(R Z7192 u98 98),Z141⟩,⟨(R u88 Z1218 88),(R (R Z4929 u76 76) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2133 u106 106),(R Z5367 u86 86),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3091,(R Z6338 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u70 Z390 70),(R Z4178 u78 78),(R Z7354 u98 98),(R u70 Z390 70)⟩,⟨(R Z1339 u94 94),(R Z5042 u76 76),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u112 (R u110 Z2492 110) 112),Z5580,(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨(R u127 Z3249 127),Z6622,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z669 u78 78),Z4494,(R Z7634 u94 94),(R Z669 u78 78)⟩,⟨(R Z1497 u94 94),(R Z5147 u78 78),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2673 u36 36),(R Z5760 u36 36),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3462,Z6817,Z3462,Z3462⟩⟩,⟨⟨Z922,(R (R Z4752 u78 78) u86 86),(R Z7761 u98 98),Z922⟩,⟨Z1813,(R Z5250 u84 84),Z1813,Z1813⟩,⟨(R u40 Z2873 40),Z6103,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3649,Z7081,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R Z7119 u94 94),(R u65 Z19 65)⟩,⟨Z980,(R Z4797 u86 86),Z980,Z980⟩,⟨Z1901,(R Z5282 u84 84),Z1901,Z1901⟩,⟨(R u113 Z2958 113),Z6166,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4012 u36 36),(R Z7239 u94 94),(R u1 Z211 1)⟩,⟨Z1262,(R Z4968 u76 76),Z1262,Z1262⟩,⟨Z2218,(R Z5395 u86 86),Z2218,Z2218⟩,⟨Z3124,Z6470,Z3124,Z3124⟩⟩,⟨⟨Z471,(R Z4272 u86 86),Z7426,Z471⟩,⟨Z1393,(R (R Z5068 u78 78) u84 84),Z1393,Z1393⟩,⟨(R u113 Z2534 113),Z5652,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),(R Z6707 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4560 u36 36),(R Z7675 u116 116),(R u15 Z741 15)⟩,⟨Z1519,(R Z5180 u78 78),Z1519,Z1519⟩,⟨Z2756,Z5805,Z2756,Z2756⟩,⟨Z3521,(R Z6843 u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,Z7143,(R u1 Z37 1)⟩,⟨Z1049,(R Z4867 u36 36),Z1049,Z1049⟩,⟨(R u70 Z1960 70),(R Z5311 u84 84),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z3009,Z6215,Z3009,Z3009⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),(R Z4090 u76 76),(R Z7280 u116 116),(R (R u70 Z295 70) u78 78)⟩,⟨Z1294,(R Z4990 u76 76),Z1294,Z1294⟩,⟨(R u42 Z2258 42),Z5432,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3177,(R Z6535 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z551 79),Z4328,Z7460,(R u79 Z551 79)⟩,⟨Z1410,(R (R Z5087 u78 78) u86 86),Z1410,Z1410⟩,⟨(R u49 Z2550 49),(R Z5708 u36 36),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3353,Z6749,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z764 15),Z4632,(R (R Z7702 u94 94) u116 116),(R u15 Z764 15)⟩,⟨(R Z1628 u24 24),(R (R Z5205 u84 84) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2796,Z5907,Z2796,Z2796⟩,⟨Z3572,(R Z6882 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3845,Z7173,(R u1 Z92 1)⟩,⟨(R Z1153 u24 24),(R (R Z4915 u76 76) u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2046 40),(R (R Z5342 u36 36) u86 86),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3051 127),(R Z6283 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4146 u78 78),Z7331,(R u79 Z335 79)⟩,⟨Z1317,(R (R Z5019 u36 36) u76 76),Z1317,Z1317⟩,⟨(R u110 Z2330 110),(R Z5548 u36 36),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R Z3225 u94 94),Z6579,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z618,Z4440,(R Z7588 u98 98),Z618⟩,⟨Z1452,(R Z5129 u78 78),Z1452,Z1452⟩,⟨(R u113 Z2635 113),Z5740,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3432,(R Z6776 u116 116),Z3432,Z3432⟩⟩,⟨⟨Z876,Z4732,(R Z7739 u98 98),Z876⟩,⟨(R Z1786 u36 36),(R Z5232 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2841 127),Z5994,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3618,(R Z7058 u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z158,Z3878,(R Z7199 u116 116),Z158⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4935 u76 76) u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u42 Z2139 42),(R Z5372 u86 86),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3095,Z6402,Z3095,Z3095⟩⟩,⟨⟨Z406,(R (R Z4190 u84 84) u86 86),(R Z7361 u98 98),Z406⟩,⟨Z1355,(R Z5048 u76 76),Z1355,Z1355⟩,⟨(R u49 Z2510 49),Z5587,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),Z6655,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z694 u46 46),(R Z4514 u36 36),(R Z7641 u94 94),(R Z694 u46 46)⟩,⟨Z1503,(R (R Z5152 u36 36) u78 78),Z1503,Z1503⟩,⟨(R u49 Z2706 49),(R Z5766 u36 36),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3467,Z6821,Z3467,Z3467⟩⟩,⟨⟨Z935,(R Z4760 u78 78),(R Z7768 u98 98),Z935⟩,⟨Z1853,(R Z5257 u84 84),Z1853,Z1853⟩,⟨(R u88 Z2900 88),Z6118,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3665,Z7098,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R (R Z7125 u94 94) u116 116),(R u65 Z23 65)⟩,⟨Z990,Z4817,Z990,Z990⟩,⟨Z1919,(R Z5287 u84 84),Z1919,Z1919⟩,⟨Z2969,Z6182,Z2969,Z2969⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4046,(R Z7246 u94 94),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1273,(R Z4973 u76 76),Z1273,Z1273⟩,⟨Z2225,(R Z5406 u86 86),Z2225,Z2225⟩,⟨(R u63 Z3139 63),Z6490,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z480,(R Z4290 u86 86),(R Z7435 u94 94),Z480⟩,⟨Z1398,(R (R Z5073 u78 78) u86 86),Z1398,Z1398⟩,⟨(R u113 Z2538 113),Z5657,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3299 127),Z6732,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4578 u36 36),Z7680,(R u79 Z745 79)⟩,⟨Z1525,(R Z5191 u78 78),Z1525,Z1525⟩,⟨Z2769,Z5826,Z2769,Z2769⟩,⟨Z3534,Z6851,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3811,Z7150,(R u1 Z44 1)⟩,⟨(R Z1074 u86 86),Z4893,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2015,(R Z5321 u86 86),Z2015,Z2015⟩,⟨(R Z3015 u106 106),Z6230,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R (R u70 Z299 70) u78 78) u86 86),(R Z4104 u76 76),Z7285,(R (R (R u70 Z299 70) u78 78) u86 86)⟩,⟨Z1298,(R Z5003 u76 76),Z1298,Z1298⟩,⟨(R u112 Z2285 112),Z5510,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3198 u46 46),(R Z6547 u98 98),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R Z562 u76 76),Z4362,Z7481,(R Z562 u76 76)⟩,⟨Z1414,(R (R Z5105 u36 36) u78 78),Z1414,Z1414⟩,⟨(R u113 Z2576 113),(R Z5714 u36 36),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3366,Z6756,Z3366,Z3366⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z4674,(R Z7710 u94 94),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u88 Z1649 88),(R (R Z5212 u36 36) u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2803 u86 86),Z5931,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3579,Z7040,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,Z7179,(R u65 Z117 65)⟩,⟨(R u88 Z1159 88),(R (R (R Z4921 u76 76) u84 84) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R Z5353 u36 36) u86 86),(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,⟨(R u127 Z3062 127),Z6302,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4154 u78 78),(R Z7340 u116 116),(R u79 Z344 79)⟩,⟨Z1324,(R Z5024 u76 76),Z1324,Z1324⟩,⟨(R Z2347 u111 111),Z5557,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3237 63),Z6595,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4458,(R (R Z7594 u98 98) u116 116),(R u15 Z630 15)⟩,⟨Z1471,(R Z5137 u78 78),Z1471,Z1471⟩,⟨Z2656,Z5750,Z2656,Z2656⟩,⟨Z3437,(R Z6782 u94 94),Z3437,Z3437⟩⟩,⟨⟨Z888,(R Z4740 u76 76),(R (R Z7745 u98 98) u116 116),Z888⟩,⟨Z1796,(R (R Z5237 u36 36) u84 84),Z1796,Z1796⟩,⟨(R u127 Z2850 127),Z6010,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3633,Z7067,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3882,(R Z7217 u98 98),(R Z165 u36 36)⟩,⟨Z1235,(R (R Z4941 u76 76) u86 86),Z1235,Z1235⟩,⟨(R u42 Z2146 42),(R (R Z5377 u36 36) u86 86),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3101,Z6414,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z423 1),(R Z4210 u84 84),Z7376,(R u1 Z423 1)⟩,⟨Z1369,(R Z5055 u76 76),Z1369,Z1369⟩,⟨(R u49 Z2518 49),(R Z5598 u36 36),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),Z6667,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4524,(R Z7646 u98 98),(R u15 Z726 15)⟩,⟨Z1507,(R Z5157 u78 78),Z1507,Z1507⟩,⟨Z2724,(R Z5777 u36 36),Z2724,Z2724⟩,⟨Z3493,Z6828,Z3493,Z3493⟩⟩,⟨⟨Z960,(R Z4767 u78 78),Z7807,Z960⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5265 u84 84),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u49 Z2921 49),(R Z6131 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3691,Z7105,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3703,Z7110,(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R Z4785 u86 86),Z7836,(R Z967 u84 84)⟩,⟨Z1887,(R (R Z5272 u36 36) u84 84),Z1887,Z1887⟩,⟨(R u113 Z2943 113),Z6146,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z190 u84 84),(R Z3978 u78 78),Z7229,(R Z190 u84 84)⟩,⟨Z1248,(R (R Z4947 u76 76) u86 86),Z1248,Z1248⟩,⟨(R (R u42 Z2159 42) u46 46),(R Z5384 u86 86),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨Z3116,Z6442,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z441 65),(R Z4250 u84 84),(R Z7395 u116 116),(R u65 Z441 65)⟩,⟨Z1377,(R (R Z5060 u78 78) u84 84),Z1377,Z1377⟩,⟨(R u113 Z2527 113),(R Z5609 u36 36),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),Z6682,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4544,Z7655,(R u15 Z732 15)⟩,⟨Z1512,(R Z5164 u78 78),Z1512,Z1512⟩,⟨(R u113 Z2738 113),(R Z5786 u36 36),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3503,(R Z6834 u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3767,(R Z7131 u98 98),(R u65 Z28 65)⟩,⟨Z1031,Z4824,Z1031,Z1031⟩,⟨(R u40 Z1925 40),(R Z5300 u84 84),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2987,Z6198,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4060 u76 76) u86 86),(R (R Z7254 u98 98) u116 116),(R u65 Z233 65)⟩,⟨Z1287,(R Z4979 u76 76),Z1287,Z1287⟩,⟨(R Z2238 u111 111),(R Z5415 u86 86),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3154 127),(R Z6514 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4309 u86 86),(R Z7447 u98 98),(R (R Z510 u78 78) u106 106)⟩,⟨Z1403,(R (R (R Z5078 u36 36) u78 78) u86 86),Z1403,Z1403⟩,⟨(R u49 Z2543 49),(R Z5664 u36 36),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R Z6738 u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z752 79),(R Z4588 u36 36),(R (R Z7689 u94 94) u98 98),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5196 u84 84) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2777,Z5855,Z2777,Z2777⟩,⟨Z3543,Z6869,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3826,Z7162,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1094,(R (R (R Z4905 u76 76) u78 78) u86 86),Z1094,Z1094⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z5330 u36 36) u86 86),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u63 Z3024 63),(R Z6250 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4126 u78 78) u86 86),(R Z7296 u94 94),(R u15 Z315 15)⟩,⟨Z1303,(R Z5010 u76 76),Z1303,Z1303⟩,⟨(R Z2318 u46 46),Z5534,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3208,(R Z6562 u98 98),Z3208,Z3208⟩⟩,⟨⟨Z585,(R Z4384 u36 36),(R Z7567 u94 94),Z585⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5112 u78 78),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2597 49),Z5723,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3394,Z6763,Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4698,(R Z7725 u94 94),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5221 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2814 63),Z5962,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3598,Z7047,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3864,Z7186,(R u65 Z129 65)⟩,⟨Z1181,(R (R Z4926 u76 76) u84 84),Z1181,Z1181⟩,⟨Z2121,(R (R Z5363 u36 36) u86 86),Z2121,Z2121⟩,⟨Z3082,Z6318,Z3082,Z3082⟩⟩,⟨⟨(R u40 Z371 40),(R Z4168 u78 78),(R (R Z7350 u94 94) u116 116),(R u40 Z371 40)⟩,⟨(R Z1335 u94 94),(R Z5031 u76 76),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5575,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3244 63),Z6611,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4476 u36 36),(R Z7631 u116 116),(R u79 Z658 79)⟩,⟨(R Z1494 u94 94),(R Z5143 u78 78),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2670 u36 36),(R Z5756 u36 36),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3456,Z6792,Z3456,Z3456⟩⟩,⟨⟨(R Z914 u84 84),(R Z4748 u76 76),(R Z7757 u98 98),(R Z914 u84 84)⟩,⟨Z1808,(R Z5247 u84 84),Z1808,Z1808⟩,⟨(R u40 Z2862 40),Z6026,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3642,Z7074,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,Z7116,(R u1 Z12 1)⟩,⟨Z974,(R Z4793 u86 86),(R Z7847 u116 116),Z974⟩,⟨Z1896,(R Z5277 u84 84),Z1896,Z1896⟩,⟨(R u113 Z2953 113),(R Z6159 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z194,Z4006,Z7236,Z194⟩,⟨Z1257,(R Z4955 u76 76),Z1257,Z1257⟩,⟨Z2212,(R Z5391 u86 86),Z2212,Z2212⟩,⟨(R Z3121 u116 116),(R Z6454 u98 98),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4266 u86 86),Z7422,(R u65 Z450 65)⟩,⟨Z1389,(R (R Z5064 u78 78) u84 84),Z1389,Z1389⟩,⟨(R u113 Z2531 113),(R Z5616 u36 36),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),(R Z6702 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4554 u36 36),(R Z7664 u116 116),(R u15 Z737 15)⟩,⟨Z1516,(R Z5170 u78 78),Z1516,Z1516⟩,⟨(R u113 Z2745 113),Z5794,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3510,(R Z6839 u98 98),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,(R Z7136 u98 98),(R u65 Z32 65)⟩,⟨Z1045,(R Z4860 u36 36),Z1045,Z1045⟩,⟨(R (R Z1949 u6 6) u46 46),(R Z5305 u84 84),(R (R Z1949 u6 6) u46 46),(R (R Z1949 u6 6) u46 46)⟩,⟨Z3002,Z6210,Z3002,Z3002⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z4084 u36 36) u76 76),(R Z7269 u116 116),(R u70 Z277 70)⟩,⟨Z1291,(R Z4983 u76 76),Z1291,Z1291⟩,⟨(R u42 Z2245 42),Z5419,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u127 Z3165 127),(R Z6530 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4318,(R Z7452 u98 98),(R u15 Z519 15)⟩,⟨Z1407,(R (R Z5083 u78 78) u86 86),Z1407,Z1407⟩,⟨(R u49 Z2547 49),Z5697,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,Z6746,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z760 15),Z4616,(R (R Z7695 u94 94) u98 98),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5200 u84 84) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2782,Z5862,Z2782,Z2782⟩,⟨Z3559,(R Z6875 u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3831,(R Z7170 u116 116),(R u1 Z89 1)⟩,⟨Z1141,(R (R (R Z4911 u36 36) u76 76) u78 78),Z1141,Z1141⟩,⟨(R u40 Z2033 40),(R Z5339 u86 86),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z3045 127),Z6270,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4138 u78 78),Z7306,(R u79 Z328 79)⟩,⟨Z1307,(R (R Z5015 u36 36) u76 76),Z1307,Z1307⟩,⟨(R u110 Z2327 110),(R Z5543 u36 36),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u110 Z3215 110),Z6570,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z589,Z4426,(R (R Z7585 u94 94) u116 116),Z589⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5125 u78 78),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2632 113),Z5730,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3413,(R Z6769 u98 98),Z3413,Z3413⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4724,(R Z7732 u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5226 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2834 127),(R Z5986 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3614,Z7055,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z146,Z3874,Z7193,Z146⟩,⟨(R u88 Z1228 88),(R (R Z4931 u76 76) u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2134 u106 106),(R Z5368 u86 86),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3092,Z6342,Z3092,Z3092⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R Z4184 u78 78),(R Z7356 u98 98),(R u88 (R u70 Z391 70) 88)⟩,⟨(R Z1340 u94 94),(R Z5044 u76 76),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u112 (R u110 Z2493 110) 112),Z5584,(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨(R u127 Z3250 127),Z6623,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z683,Z4502,(R Z7635 u94 94),Z683⟩,⟨Z1499,(R (R Z5148 u36 36) u78 78),Z1499,Z1499⟩,⟨Z2700,(R Z5762 u36 36),Z2700,Z2700⟩,⟨Z3463,(R Z6818 u94 94),Z3463,Z3463⟩⟩,⟨⟨Z925,(R Z4754 u78 78),(R Z7762 u98 98),Z925⟩,⟨Z1814,(R Z5252 u84 84),Z1814,Z1814⟩,⟨(R u40 Z2876 40),Z6106,(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3651,Z7095,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3724,(R Z7120 u94 94),(R u65 Z20 65)⟩,⟨Z984,(R Z4798 u86 86),Z984,Z984⟩,⟨Z1911,(R Z5283 u84 84),Z1911,Z1911⟩,⟨Z2961,Z6167,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z212 1),Z4016,(R Z7240 u94 94),(R u1 Z212 1)⟩,⟨Z1264,(R (R Z4969 u36 36) u76 76),Z1264,Z1264⟩,⟨Z2219,(R Z5396 u86 86),Z2219,Z2219⟩,⟨(R u63 Z3126 63),Z6474,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4274 u36 36) u86 86),Z7429,(R u42 Z472 42)⟩,⟨Z1394,(R (R Z5070 u78 78) u84 84),Z1394,Z1394⟩,⟨(R u113 Z2535 113),(R Z5653 u36 36),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z6710,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4568 u36 36),Z7676,(R u79 Z742 79)⟩,⟨Z1520,(R Z5181 u78 78),Z1520,Z1520⟩,⟨Z2757,Z5806,Z2757,Z2757⟩,⟨Z3524,(R (R Z6845 u98 98) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,Z7144,(R u1 Z38 1)⟩,⟨(R Z1070 u86 86),Z4889,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u110 (R u70 Z1970 70) 110),(R Z5312 u84 84),(R u110 (R u70 Z1970 70) 110),(R u110 (R u70 Z1970 70) 110)⟩,⟨(R Z3012 u106 106),(R Z6222 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R Z4092 u76 76),Z7281,(R (R u70 Z296 70) u86 86)⟩,⟨Z1295,(R Z4993 u76 76),Z1295,Z1295⟩,⟨(R u112 Z2273 112),(R Z5464 u36 36),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3186,(R Z6538 u98 98),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z555 79),(R Z4332 u36 36),Z7467,(R u79 Z555 79)⟩,⟨Z1411,(R Z5093 u78 78),Z1411,Z1411⟩,⟨(R u49 Z2551 49),(R Z5709 u36 36),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3357,Z6752,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z766 15),Z4644,(R Z7703 u94 94),(R u15 Z766 15)⟩,⟨Z1629,(R (R Z5206 u84 84) u86 86),Z1629,Z1629⟩,⟨Z2800,(R Z5911 u94 94),Z2800,Z2800⟩,⟨Z3575,Z6883,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,Z7176,(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),(R (R Z4918 u76 76) u78 78),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u40 (R Z2051 u36 36) 40) u48 48),(R Z5346 u86 86),(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R u40 (R Z2051 u36 36) 40) u48 48)⟩,⟨(R u127 Z3056 127),Z6286,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4148 u78 78),(R Z7332 u94 94),(R u79 Z340 79)⟩,⟨Z1318,(R (R Z5020 u36 36) u76 76),Z1318,Z1318⟩,⟨(R u110 Z2331 110),(R Z5549 u36 36),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u63 Z3232 63),Z6583,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4448,(R Z7589 u98 98),(R u15 Z620 15)⟩,⟨Z1453,(R Z5132 u78 78),Z1453,Z1453⟩,⟨(R u113 Z2636 113),Z5741,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3433,Z6777,Z3433,Z3433⟩⟩,⟨⟨Z877,(R (R Z4733 u76 76) u78 78),(R Z7740 u98 98),Z877⟩,⟨(R Z1787 u36 36),(R Z5233 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2846 127),Z5998,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3619,Z7062,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z162,Z3879,Z7200,Z162⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z4936 u76 76) u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u42 Z2140 42),(R (R Z5373 u36 36) u86 86),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3096,(R Z6406 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z414 1),(R Z4194 u84 84),(R Z7367 u116 116),(R u1 Z414 1)⟩,⟨Z1356,(R Z5049 u76 76),Z1356,Z1356⟩,⟨(R u49 Z2514 49),Z5589,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3256 127),(R Z6662 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z695 u6 6) u46 46),(R Z4516 u36 36),(R Z7642 u94 94),(R (R Z695 u6 6) u46 46)⟩,⟨Z1504,(R (R Z5154 u36 36) u78 78),Z1504,Z1504⟩,⟨(R u49 Z2707 49),(R Z5767 u36 36),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3488,Z6824,Z3488,Z3488⟩⟩,⟨⟨Z938,(R Z4762 u78 78),Z7786,Z938⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R Z5258 u36 36) u84 84),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6122,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3677,Z7099,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R Z7126 u94 94),(R u65 Z24 65)⟩,⟨(R Z992 u24 24),Z4818,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1920,(R Z5289 u84 84),Z1920,Z1920⟩,⟨(R u42 Z2977 42),Z6186,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4048,(R Z7247 u94 94),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1282,(R Z4974 u76 76),Z1282,Z1282⟩,⟨Z2229,(R Z5407 u86 86),Z2229,Z2229⟩,⟨(R u63 Z3140 63),(R (R Z6494 u94 94) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4294 u86 86),(R Z7439 u94 94),(R (R Z506 u76 76) u78 78)⟩,⟨Z1399,(R (R Z5074 u78 78) u86 86),Z1399,Z1399⟩,⟨(R u113 Z2539 113),Z5660,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z6733,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4580 u36 36),Z7681,(R u79 Z747 79)⟩,⟨Z1553,(R Z5192 u78 78),Z1553,Z1553⟩,⟨Z2773,Z5827,Z2773,Z2773⟩,⟨Z3536,Z6855,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,Z7151,(R u1 Z45 1)⟩,⟨Z1075,Z4901,Z1075,Z1075⟩,⟨Z2016,(R Z5325 u86 86),Z2016,Z2016⟩,⟨(R Z3016 u106 106),Z6231,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z300,(R Z4116 u76 76),(R Z7290 u116 116),Z300⟩,⟨Z1299,(R Z5004 u76 76),Z1299,Z1299⟩,⟨(R (R Z2292 u76 76) u106 106),Z5519,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3200 u46 46),(R Z6551 u98 98),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z567,Z4366,Z7482,Z567⟩,⟨Z1421,(R Z5106 u78 78),Z1421,Z1421⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z5715 u36 36),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3370,Z6758,Z3370,Z3370⟩⟩,⟨⟨Z811,Z4676,(R Z7711 u94 94),Z811⟩,⟨(R u88 Z1650 88),(R Z5213 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2804 u86 86),(R Z5943 u116 116),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3589,Z7041,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,Z7180,(R u65 Z118 65)⟩,⟨(R u88 Z1161 88),(R (R Z4922 u76 76) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R u40 (R Z2056 u36 36) 40) u48 48),(R Z5354 u86 86),(R (R u40 (R Z2056 u36 36) 40) u48 48),(R (R u40 (R Z2056 u36 36) 40) u48 48)⟩,⟨(R u127 Z3063 127),(R Z6306 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4156 u78 78),Z7341,(R u79 Z346 79)⟩,⟨Z1328,(R Z5026 u76 76),Z1328,Z1328⟩,⟨(R u112 (R u110 Z2376 110) 112),Z5558,(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,⟨(R u63 Z3238 63),Z6598,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4466,(R Z7595 u98 98),(R u15 Z634 15)⟩,⟨Z1490,(R (R Z5138 u36 36) u78 78),Z1490,Z1490⟩,⟨Z2658,Z5751,Z2658,Z2658⟩,⟨Z3446,(R Z6783 u98 98),Z3446,Z3446⟩⟩,⟨⟨Z889,(R (R Z4741 u36 36) u76 76),(R Z7746 u98 98),Z889⟩,⟨Z1797,(R Z5239 u84 84),Z1797,Z1797⟩,⟨(R u127 Z2852 127),Z6011,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3635,Z7069,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3883,(R Z7224 u116 116),(R Z166 u36 36)⟩,⟨Z1236,(R (R (R Z4942 u36 36) u76 76) u86 86),Z1236,Z1236⟩,⟨(R u42 Z2150 42),(R (R Z5379 u36 36) u86 86),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3107,Z6418,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4216 u36 36) u84 84),(R Z7385 u116 116),(R u1 Z426 1)⟩,⟨Z1370,(R Z5056 u76 76),Z1370,Z1370⟩,⟨(R u49 Z2519 49),Z5603,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6669,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4532,(R Z7647 u98 98),(R u15 Z727 15)⟩,⟨Z1508,(R Z5159 u78 78),Z1508,Z1508⟩,⟨(R u113 Z2727 113),(R Z5778 u36 36),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3495,(R (R Z6829 u94 94) u98 98),Z3495,Z3495⟩⟩,⟨⟨Z961,(R (R Z4768 u84 84) u86 86),Z7811,Z961⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),(R Z5266 u84 84),(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R u49 Z2927 49),Z6134,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3694,Z7106,Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3706,Z7112,(R u1 Z6 1)⟩,⟨Z969,(R Z4786 u86 86),(R Z7840 u116 116),Z969⟩,⟨Z1892,(R (R Z5274 u36 36) u84 84),Z1892,Z1892⟩,⟨(R u113 Z2946 113),Z6147,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z3980 u78 78),Z7230,(R (R Z191 u76 76) u84 84)⟩,⟨Z1251,(R (R Z4949 u76 76) u86 86),Z1251,Z1251⟩,⟨Z2189,(R Z5387 u86 86),Z2189,Z2189⟩,⟨(R Z3118 u116 116),Z6443,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4254 u86 86),(R Z7396 u116 116),(R u65 Z446 65)⟩,⟨Z1381,(R (R Z5061 u78 78) u84 84),Z1381,Z1381⟩,⟨(R u113 Z2528 113),(R Z5612 u36 36),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),Z6683,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z733 15),Z4548,(R Z7657 u116 116),(R u15 Z733 15)⟩,⟨Z1513,(R Z5166 u78 78),Z1513,Z1513⟩,⟨(R u113 Z2739 113),(R Z5787 u36 36),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3505,(R (R Z6836 u94 94) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3771,(R Z7132 u98 98),(R u65 Z29 65)⟩,⟨Z1032,Z4825,Z1032,Z1032⟩,⟨(R u40 Z1927 40),(R Z5301 u84 84),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2992,Z6199,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z237 65),(R Z4062 u76 76),(R Z7255 u98 98),(R u65 Z237 65)⟩,⟨Z1288,(R Z4980 u76 76),Z1288,Z1288⟩,⟨(R Z2240 u111 111),(R Z5416 u86 86),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3162 127),(R (R Z6522 u94 94) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4310 u86 86),(R Z7448 u98 98),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1404,(R (R Z5079 u78 78) u86 86),Z1404,Z1404⟩,⟨(R u49 Z2544 49),(R Z5669 u36 36),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,Z6740,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z754 79),Z4592,(R (R Z7691 u94 94) u98 98),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5197 u84 84) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2778,Z5856,Z2778,Z2778⟩,⟨Z3553,(R Z6871 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3827,(R Z7164 u116 116),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z1100 u6 6) u24 24),(R (R Z4907 u76 76) u78 78),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5334 u86 86),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u63 Z3025 63),(R Z6254 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4130 u78 78),(R Z7297 u98 98),(R u15 Z318 15)⟩,⟨Z1304,(R Z5011 u76 76),Z1304,Z1304⟩,⟨(R Z2319 u46 46),Z5540,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u110 Z3209 110),(R Z6563 u98 98),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z586,Z4400,Z7573,Z586⟩,⟨(R Z1442 u84 84),(R Z5113 u78 78),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2598 49),Z5724,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3395,Z6764,Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4704,(R Z7726 u94 94),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5223 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2815 63),Z5970,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3602,(R Z7050 u116 116),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,Z7187,(R u65 Z130 65)⟩,⟨(R u88 Z1216 88),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2130 u106 106),(R Z5364 u86 86),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3085,Z6326,Z3085,Z3085⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4170 u78 78),(R Z7351 u94 94),(R (R Z374 u6 6) u24 24)⟩,⟨(R Z1336 u94 94),(R Z5034 u76 76),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5576,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),(R Z6618 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4480,Z7632,(R u79 Z659 79)⟩,⟨(R Z1495 u94 94),(R Z5145 u78 78),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2671 u36 36),(R Z5758 u36 36),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3458,(R Z6807 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R Z915 u86 86),(R Z4750 u76 76),(R Z7758 u98 98),(R Z915 u86 86)⟩,⟨Z1809,(R (R Z5248 u36 36) u84 84),Z1809,Z1809⟩,⟨Z2870,Z6027,Z2870,Z2870⟩,⟨Z3644,(R Z7079 u116 116),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3718,Z7117,(R u1 Z14 1)⟩,⟨Z978,(R Z4794 u86 86),Z7848,Z978⟩,⟨Z1897,(R Z5279 u84 84),Z1897,Z1897⟩,⟨(R u113 Z2955 113),Z6162,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4008,Z7237,(R u1 Z206 1)⟩,⟨Z1259,(R Z4957 u76 76),Z1259,Z1259⟩,⟨Z2214,(R Z5392 u86 86),Z2214,Z2214⟩,⟨(R Z3122 u116 116),Z6458,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4267 u86 86),(R Z7423 u94 94),(R u65 Z452 65)⟩,⟨Z1390,(R (R Z5065 u78 78) u84 84),Z1390,Z1390⟩,⟨(R u113 Z2532 113),Z5638,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z6703 u116 116),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4556 u36 36),Z7665,(R u15 Z738 15)⟩,⟨Z1517,(R Z5171 u78 78),Z1517,Z1517⟩,⟨Z2750,Z5795,Z2750,Z2750⟩,⟨Z3515,(R Z6840 u98 98),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,Z7139,(R u65 Z34 65)⟩,⟨Z1046,(R Z4863 u36 36),Z1046,Z1046⟩,⟨(R u110 Z1958 110),(R Z5306 u84 84),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨Z3004,Z6211,Z3004,Z3004⟩⟩,⟨⟨(R u70 Z286 70),(R Z4086 u76 76),Z7270,(R u70 Z286 70)⟩,⟨Z1292,(R Z4986 u76 76),Z1292,Z1292⟩,⟨(R u42 Z2246 42),(R Z5421 u36 36),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3166 127),(R Z6531 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4322,(R Z7458 u116 116),(R u15 Z531 15)⟩,⟨Z1408,(R (R Z5085 u78 78) u86 86),Z1408,Z1408⟩,⟨(R u49 Z2548 49),Z5706,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3351,Z6747,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z761 15),Z4620,(R (R Z7696 u94 94) u98 98),(R u15 Z761 15)⟩,⟨Z1606,(R (R Z5202 u84 84) u86 86),Z1606,Z1606⟩,⟨Z2790,Z5883,Z2790,Z2790⟩,⟨Z3560,Z6877,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3832,(R Z7171 u116 116),(R u1 Z90 1)⟩,⟨Z1142,(R (R Z4912 u76 76) u78 78),Z1142,Z1142⟩,⟨(R u40 Z2034 40),(R Z5340 u86 86),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z3049 127),Z6274,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4140 u78 78),(R Z7321 u94 94),(R u79 Z331 79)⟩,⟨Z1308,(R (R Z5016 u36 36) u76 76),Z1308,Z1308⟩,⟨(R u110 Z2328 110),(R Z5545 u36 36),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u110 Z3217 110),Z6571,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z590,Z4428,(R Z7586 u94 94),Z590⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5127 u78 78),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2633 113),Z5731,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3415,Z6771,Z3415,Z3415⟩⟩,⟨⟨Z864,Z4726,(R Z7733 u98 98),Z864⟩,⟨(R Z1735 u36 36),(R Z5227 u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u127 Z2837 127),(R Z5990 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3615,Z7056,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z147,Z3875,Z7194,Z147⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z4932 u76 76) u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2135,(R Z5370 u86 86),Z2135,Z2135⟩,⟨Z3093,Z6346,Z3093,Z3093⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z4186 u78 78),(R (R Z7359 u98 98) u116 116),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1341,(R Z5045 u76 76),Z1341,Z1341⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z5585,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u127 Z3252 127),Z6626,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z692 u6 6),Z4510,(R Z7638 u94 94),(R Z692 u6 6)⟩,⟨Z1501,(R (R Z5149 u36 36) u78 78),Z1501,Z1501⟩,⟨(R u49 Z2701 49),(R Z5763 u36 36),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3464,(R Z6819 u98 98),Z3464,Z3464⟩⟩,⟨⟨Z926,(R (R Z4758 u36 36) u78 78),(R (R Z7766 u98 98) u116 116),Z926⟩,⟨Z1815,(R Z5255 u84 84),Z1815,Z1815⟩,⟨(R Z2881 u24 24),Z6110,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3661,(R Z7096 u94 94),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R Z7122 u94 94),(R u65 Z21 65)⟩,⟨Z985,Z4815,Z985,Z985⟩,⟨Z1912,(R Z5284 u84 84),Z1912,Z1912⟩,⟨Z2965,Z6170,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z213 1),Z4040,(R Z7243 u94 94),(R u1 Z213 1)⟩,⟨Z1265,(R Z4970 u76 76),Z1265,Z1265⟩,⟨Z2223,(R Z5403 u86 86),Z2223,Z2223⟩,⟨(R u63 Z3127 63),(R Z6482 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z4276 u36 36) u86 86),(R Z7431 u116 116),(R u42 Z475 42)⟩,⟨Z1395,(R (R Z5071 u78 78) u84 84),Z1395,Z1395⟩,⟨(R u113 Z2536 113),Z5654,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3297 127),Z6711,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4570 u36 36),Z7677,(R u79 Z743 79)⟩,⟨Z1521,(R Z5182 u78 78),Z1521,Z1521⟩,⟨Z2767,Z5816,Z2767,Z2767⟩,⟨Z3525,(R Z6846 u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3809,Z7146,(R u1 Z39 1)⟩,⟨(R Z1071 u86 86),Z4891,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1977,(R Z5315 u86 86),Z1977,Z1977⟩,⟨Z3013,(R Z6223 u116 116),Z3013,Z3013⟩⟩,⟨⟨(R (R (R u70 Z297 70) u78 78) u86 86),(R Z4098 u76 76),Z7282,(R (R (R u70 Z297 70) u78 78) u86 86)⟩,⟨Z1296,(R Z5001 u76 76),Z1296,Z1296⟩,⟨(R u112 Z2274 112),(R Z5465 u36 36),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3192,(R Z6539 u98 98),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z556 79),Z4336,Z7477,(R u79 Z556 79)⟩,⟨Z1412,(R Z5103 u78 78),Z1412,Z1412⟩,⟨(R u113 Z2572 113),(R Z5711 u36 36),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3359,(R Z6753 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z792 79),Z4646,(R Z7704 u94 94),(R u79 Z792 79)⟩,⟨(R Z1630 u24 24),(R (R Z5207 u84 84) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2801 u86 86),(R Z5915 u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3577,Z7037,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,(R Z7177 u94 94),(R u65 Z115 65)⟩,⟨(R u88 Z1156 88),(R (R Z4919 u76 76) u78 78),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R u40 (R Z2052 u36 36) 40) u48 48),(R Z5349 u86 86),(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R u40 (R Z2052 u36 36) 40) u48 48)⟩,⟨(R u127 Z3057 127),Z6290,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4150 u36 36) u78 78),Z7334,(R u79 Z341 79)⟩,⟨Z1322,(R Z5021 u76 76),Z1322,Z1322⟩,⟨Z2338,(R Z5550 u36 36),Z2338,Z2338⟩,⟨(R u63 Z3233 63),(R Z6590 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4450,(R Z7591 u98 98),(R u15 Z621 15)⟩,⟨Z1454,(R Z5135 u78 78),Z1454,Z1454⟩,⟨(R Z2645 u116 116),Z5742,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3434,Z6778,Z3434,Z3434⟩⟩,⟨⟨Z886,(R (R Z4735 u76 76) u86 86),(R Z7742 u98 98),Z886⟩,⟨(R Z1788 u36 36),(R Z5234 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2847 127),Z6006,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3620,(R Z7065 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3880,Z7215,(R Z163 u36 36)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4938 u76 76) u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u42 Z2144 42),(R (R Z5374 u36 36) u86 86),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3097,(R Z6410 u98 98),Z3097,Z3097⟩⟩,⟨⟨(R u1 Z415 1),(R Z4202 u84 84),(R Z7374 u116 116),(R u1 Z415 1)⟩,⟨Z1364,(R Z5050 u76 76),Z1364,Z1364⟩,⟨(R u49 Z2515 49),Z5596,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),(R Z6663 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z696 u6 6) u46 46),Z4520,(R Z7643 u98 98),(R (R Z696 u6 6) u46 46)⟩,⟨Z1505,(R (R Z5155 u36 36) u78 78),Z1505,Z1505⟩,⟨(R u49 Z2718 49),(R Z5774 u36 36),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3489,(R Z6826 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z940,(R Z4765 u78 78),(R Z7795 u116 116),Z940⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5259 u84 84),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2912,(R Z6126 u94 94),Z2912,Z2912⟩,⟨Z3689,Z7102,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R Z7127 u94 94),(R u65 Z25 65)⟩,⟨Z1023,Z4820,Z1023,Z1023⟩,⟨Z1922,(R Z5290 u84 84),Z1922,Z1922⟩,⟨Z2978,(R Z6190 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4050 u76 76) u78 78),(R Z7249 u98 98),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1283,(R Z4976 u76 76),Z1283,Z1283⟩,⟨Z2235,(R Z5409 u86 86),Z2235,Z2235⟩,⟨(R u127 Z3151 127),(R (R Z6495 u94 94) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4302 u86 86),(R (R Z7441 u94 94) u116 116),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1400,(R (R Z5075 u78 78) u86 86),Z1400,Z1400⟩,⟨(R u113 Z2540 113),Z5661,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,Z6735,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z748 79),(R Z4582 u36 36),(R Z7685 u116 116),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5193 u84 84) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2774,Z5831,Z2774,Z2774⟩,⟨Z3538,(R Z6860 u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3814,Z7158,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1081,Z4902,Z1081,Z1081⟩,⟨Z2019,(R Z5327 u86 86),Z2019,Z2019⟩,⟨(R Z3017 u106 106),Z6234,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4120 u76 76),(R Z7291 u116 116),(R u15 Z308 15)⟩,⟨Z1300,(R Z5006 u76 76),Z1300,Z1300⟩,⟨Z2295,Z5521,Z2295,Z2295⟩,⟨(R Z3201 u46 46),(R (R Z6557 u98 98) u116 116),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z576,Z4368,(R Z7486 u116 116),Z576⟩,⟨Z1424,(R Z5107 u78 78),Z1424,Z1424⟩,⟨Z2594,(R Z5716 u36 36),Z2594,Z2594⟩,⟨Z3385,Z6759,Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4688,(R (R Z7720 u94 94) u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1655 u94 94),(R Z5214 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2805 u86 86),Z5947,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3591,(R Z7042 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,Z7182,(R u65 Z126 65)⟩,⟨(R u88 Z1162 88),(R (R Z4923 u76 76) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2083,(R Z5355 u86 86),Z2083,Z2083⟩,⟨Z3068,(R Z6310 u98 98),Z3068,Z3068⟩⟩,⟨⟨Z349,(R Z4158 u78 78),(R (R Z7343 u94 94) u98 98),Z349⟩,⟨Z1329,(R Z5027 u76 76),Z1329,Z1329⟩,⟨(R u112 (R u110 Z2377 110) 112),Z5563,(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,⟨(R u63 Z3239 63),Z6599,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z643,Z4468,(R Z7596 u98 98),Z643⟩,⟨Z1491,(R Z5139 u78 78),Z1491,Z1491⟩,⟨Z2665,Z5752,Z2665,Z2665⟩,⟨Z3451,Z6785,Z3451,Z3451⟩⟩,⟨⟨Z910,(R Z4742 u76 76),(R Z7747 u98 98),Z910⟩,⟨Z1798,(R Z5244 u84 84),Z1798,Z1798⟩,⟨Z2855,(R Z6018 u116 116),Z2855,Z2855⟩,⟨Z3637,Z7070,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3885,Z7226,(R Z167 u36 36)⟩,⟨Z1239,(R (R Z4943 u76 76) u86 86),Z1239,Z1239⟩,⟨(R u42 Z2151 42),(R (R Z5380 u36 36) u86 86),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3109,Z6426,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z434 65),(R Z4234 u84 84),Z7387,(R u65 Z434 65)⟩,⟨Z1371,(R (R (R Z5057 u78 78) u84 84) u86 86),Z1371,Z1371⟩,⟨(R u49 Z2524 49),Z5606,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),Z6670,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4534,(R (R Z7649 u98 98) u116 116),(R u15 Z728 15)⟩,⟨Z1509,(R Z5160 u78 78),Z1509,Z1509⟩,⟨(R u113 Z2731 113),(R Z5780 u36 36),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3496,(R Z6830 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4774 u36 36) u84 84),(R Z7815 u116 116),(R Z964 u84 84)⟩,⟨Z1871,(R Z5267 u84 84),Z1871,Z1871⟩,⟨(R u49 Z2930 49),Z6135,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3696,(R Z7107 u94 94),Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32060 ok32060)
