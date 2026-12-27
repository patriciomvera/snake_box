import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s31999 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 8560226090190170095654) (lf 57349)) (node (lf 4362346521) (lf 1134986279256588304) (lf 4362346521) (lf 4362346521)) (node (lf 8657575993) (lf 117655261069358) (lf 8657575993) (lf 8657575993)) (node (lf 16040911015) (lf 630578717038575624) (lf 16040911015) (lf 16040911015))) (node (node (lf 92918464454789) (lf 3506553) (lf 114361557975096) (lf 92918464454789)) (node (lf 102815948431499) (lf 136347495432216) (lf 102815948431499) (lf 102815948431499)) (node (lf 981897982089117834) (lf 1135020364117164108) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584161873) (lf 1044912086343516172) (lf 7584161873) (lf 7584161873))) (node (node (lf 79724190736521) (lf 107213658914856) (lf 1062963869054238800) (lf 79724190736521)) (node (lf 102816619585683) (lf 1008892085954936860) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410953392339) (lf 9127583752) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298289549712696230074) (lf 7231889370199221420052) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361555) (lf 1117009268907638868) (lf 10537361555) (lf 10537361555)) (node (lf 8120705081) (lf 9150404810258172526636) (lf 8120705081) (lf 8120705081)) (node (lf 778331) (lf 860288695843356722) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 891810587452260388) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3195219) (lf 107763548586026) (lf 1597579)) (node (lf 3020234789) (lf 8043744265628499492880) (lf 3020234789) (lf 3020234789)) (node (lf 11953940565910645915652) (lf 8265105215404137693238) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712016041) (lf 846751500763168776) (lf 16712016041) (lf 16712016041))) (node (node (lf 13624270987) (lf 774708755769425936) (lf 114361826410556) (lf 13624270987)) (node (lf 3020201997) (lf 1117015860944044056) (lf 3020201997) (lf 3020201997)) (node (lf 1695823) (lf 138546787516492) (lf 1695823) (lf 1695823)) (node (lf 8121131093) (lf 7453313345080875483148) (lf 8121131093) (lf 8121131093))) (node (node (lf 10134659219) (lf 10939662382) (lf 10134659219) (lf 10134659219)) (node (lf 3422855189) (lf 1008898681950552104) (lf 3422855189) (lf 3422855189)) (node (lf 64327135158341) (lf 14966423564) (lf 64327135158341) (lf 64327135158341)) (node (lf 1056891) (lf 101165002326036) (lf 1056891) (lf 1056891))) (node (node (lf 10478020865789331144716) (lf 79167924404240) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 32439015923739) (lf 954857684640301100) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564843680) (lf 909830485197799484) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3490077) (lf 12616957988) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 846774594265645106) (lf 10000343173)) (node (lf 22542605918217) (lf 774711497837576216) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023109831) (lf 113254932774976) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023324234301610) (lf 8560117987306438590472) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000834017453136398098436) (lf 10939269144) (lf 936856482417868868) (lf 81000834017453136398098436)) (node (lf 129754989961356) (lf 963856087935991836) (lf 129754989961356) (lf 129754989961356)) (node (lf 8191291231262545068174) (lf 9150593980134220103758) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577781975) (lf 8707773006888699510796) (lf 16577781975) (lf 16577781975))) (node (node (lf 85771907383428) (lf 13086851136) (lf 85771907383428) (lf 85771907383428)) (node (lf 11363716799950965997588) (lf 1008898681950699560) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 118211661586583) (lf 14966489108) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023663) (lf 8707754996888236507156) (lf 2023663) (lf 2023663))) (node (node (lf 12684861581) (lf 756683907336044560) (lf 12684861581) (lf 12684861581)) (node (lf 35738222026781) (lf 100063074762798) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 909835982755938374) (lf 1892515) (lf 1892515)) (node (lf 3162411) (lf 13959299108) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 1062947376379822130) (lf 11208351879)) (node (lf 7046766601) (lf 5100650520) (lf 7046766601) (lf 7046766601)) (node (lf 127557309071496) (lf 116555749425216) (lf 127557309071496) (lf 127557309071496)) (node (lf 138554371817700) (lf 666609713080860684) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5301985295) (lf 954870333855924252) (lf 8707908146763358076998) (lf 5301985295)) (node (lf 4362444841) (lf 981870486714056732) (lf 4362444841) (lf 4362444841)) (node (lf 12396644407632502292496) (lf 1135024762163953750) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140754200477880) (lf 882786895388770324) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14429905047) (lf 138551552344128) (lf 14429905047) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 1008898683024703528) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980386011) (lf 1564708) (lf 16980386011) (lf 16980386011)) (node (lf 8657838145) (lf 846767993437601828) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269911) (lf 1116971880478523408) (lf 1269911) (lf 1269911)) (node (lf 103916399599773) (lf 119852807847982) (lf 103916399599773) (lf 103916399599773)) (node (lf 7852564517) (lf 14093639762) (lf 7852564517) (lf 7852564517)) (node (lf 3408193) (lf 7231970444888118886438) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 129753513033766) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 1116971880478769168) (lf 6510092321) (lf 6510092321)) (node (lf 581699) (lf 1117015860944044078) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 8707493781512778776584) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 756683911430455428) (lf 3375485) (lf 115461069619256) (lf 756683911430455428)) (node (lf 1053944578930204834) (lf 123151745384472) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 44535388921925) (lf 1117009263874179148) (lf 44535388921925) (lf 44535388921925)) (node (lf 7852679219) (lf 8560036924712169029644) (lf 7852679219) (lf 7852679219))) (node (node (lf 114908697043081) (lf 94562295316515) (lf 15570206824) (lf 114908697043081)) (node (lf 837769598262853778) (lf 774711499179786280) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 120410819158163) (lf 860268902083624972) (lf 120410819158163) (lf 120410819158163)) (node (lf 114852675792889672658419772) (lf 765693308298412052) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550627475) (lf 117660831318102) (lf 12550627475) (lf 12550627475)) (node (lf 35737953443865) (lf 9150422824656682041388) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827035) (lf 909832140035276850) (lf 1827035) (lf 1827035)) (node (lf 3244301) (lf 1062947375842476068) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3391829) (lf 8707773023381373927466) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 9298122862643030704144) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026937276495052932) (lf 927843783054721082) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742795) (lf 1062924286098178056) (lf 7315742795) (lf 7315742795))) (node (node (lf 7453250302387237781643) (lf 837759150552727568) (lf 129754989428796) (lf 7453250302387237781643)) (node (lf 7315234829) (lf 756690503600504860) (lf 7315234829) (lf 7315234829)) (node (lf 100949364644900102929432590) (lf 8265096221399022469198) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023543) (lf 828739305035202572) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 100066497396790) (lf 12013723795) (lf 12013723795)) (node (lf 4094107669) (lf 819747495453573160) (lf 4094107669) (lf 4094107669)) (node (lf 1531287650685304852) (lf 105013292859412) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1007711) (lf 7674692292762348781588) (lf 1007711) (lf 1007711))) (node (node (lf 10537361557) (lf 1008885487810838544) (lf 10537361557) (lf 10537361557)) (node (lf 103916399648923) (lf 7822347323339725979692) (lf 103916399648923) (lf 103916399648923)) (node (lf 942183) (lf 14966816828) (lf 942183) (lf 942183)) (node (lf 3440927) (lf 936856480001851428) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 882803391284674610) (lf 13221666949)) (node (lf 7046766631) (lf 927833887449874456) (lf 7046766631) (lf 7046766631)) (node (lf 13356277897) (lf 123151745384512) (lf 13356277897) (lf 13356277897)) (node (lf 68727060930637) (lf 8560136001704948105224) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 86321394720901) (lf 116561319460888) (lf 13154287684) (lf 86321394720901)) (node (lf 7449468967) (lf 1134992876326207516) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 8265105231896812109908) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 8707800028486463782924) (lf 2039929) (lf 2039929))) (node (node (lf 954848892909928580) (lf 117660831105088) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 65424633258023) (lf 927833887450169384) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553853078) (lf 105015306240036) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1958079) (lf 114359142055956) (lf 1958079) (lf 1958079))) (node (node (lf 778273) (lf 774698305040252944) (lf 778273) (lf 778273)) (node (lf 68723570860077) (lf 5100797998) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990851) (lf 1044943972181205062) (lf 1990851) (lf 1990851)) (node (lf 3244337) (lf 14093533220) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13356032135) (lf 3342701) (lf 846777892800528440) (lf 13356032135)) (node (lf 128104447402121) (lf 136347495284760) (lf 128104447402121) (lf 128104447402121)) (node (lf 50032947060747) (lf 117655261069376) (lf 50032947060747) (lf 50032947060747)) (node (lf 1135037413930598572) (lf 7453151215494289850380) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13892706443) (lf 1116999920441557020) (lf 115462277578826) (lf 13892706443)) (node (lf 7583670289) (lf 1134992876326354972) (lf 7583670289) (lf 7583670289)) (node (lf 15101206735) (lf 666607518017028104) (lf 15101206735) (lf 15101206735)) (node (lf 8389615707) (lf 9932406804) (lf 8389615707) (lf 8389615707))) (node (node (lf 31337759285257) (lf 123158389325900) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 837764092583591980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980336797) (lf 127550328922148) (lf 16980336797) (lf 16980336797)) (node (lf 141304157634784) (lf 11140382756) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1237135) (lf 819734304535265296) (lf 1237135) (lf 1237135)) (node (lf 103916332482716) (lf 138546787221550) (lf 103916332482716) (lf 103916332482716)) (node (lf 15906676933) (lf 1062964968028889170) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 7453367402570055188518) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 97867943788586) (lf 1335429)) (node (lf 123156108116112) (lf 8265069165716397735952) (lf 123156108116112) (lf 123156108116112)) (node (lf 1630403) (lf 100060658925622) (lf 1630403) (lf 1630403)) (node (lf 13282196222757368004648) (lf 6789068426640514777096) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 2885787659) (lf 3506557) (lf 8707908139066776682552) (lf 2885787659)) (node (lf 1417261) (lf 981897974504865816) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 117655261069388) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880243) (lf 8707628891700623392780) (lf 16577880243) (lf 16577880243))) (node (node (lf 7674566190327676371080) (lf 107213927055404) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8929061901273685835922) (lf 8264916056523206393896) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605092909203) (lf 860280996711710732) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980599021) (lf 7305712375291212873748) (lf 16980599021) (lf 16980599021))) (node (node (lf 14698373275) (lf 123156241973344) (lf 14698373275) (lf 14698373275)) (node (lf 136901614297257) (lf 954857684640202796) (lf 136901614297257) (lf 136901614297257)) (node (lf 1585337444088922192) (lf 1062954527366152242) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3375385) (lf 936849882931986468) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 11409457194) (lf 4630585349)) (node (lf 819747502366670982) (lf 9150593946049359642640) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12027664488512300269574) (lf 1116994970222854202) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846266603) (lf 8560036922513145774088) (lf 16846266603) (lf 16846266603))) (node (node (lf 24740957921293) (lf 107212048007184) (lf 108864805060676) (lf 24740957921293)) (node (lf 103915460059277) (lf 774704902110019612) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300559) (lf 8265105228598277226574) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121147447) (lf 7674728317161321299980) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161436819) (lf 102265520652346) (lf 14161436819) (lf 14161436819)) (node (lf 7852204053) (lf 9297978760649094119464) (lf 7852204053) (lf 7852204053)) (node (lf 117112149942421) (lf 882786897200971796) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105595) (lf 7453367392674450538516) (lf 2105595) (lf 2105595))) (node (node (lf 88521223348365) (lf 702640711002193936) (lf 88521223348365) (lf 88521223348365)) (node (lf 7010609527555859234970) (lf 954857686519414828) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892581) (lf 13154902084) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 107759924707364) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543577607) (lf 3195235) (lf 114361155321906) (lf 1543577607)) (node (lf 3825541157) (lf 1134999473395925016) (lf 3825541157) (lf 3825541157)) (node (lf 15638077637) (lf 954876376337989696) (lf 15638077637) (lf 15638077637)) (node (lf 110016824881924623630630988) (lf 111059801817096) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 6346382602072256233604) (lf 136352529055768) (lf 7674755370644922777670) (lf 6346382602072256233604)) (node (lf 3154485265) (lf 7822257242551085383708) (lf 3154485265) (lf 3154485265)) (node (lf 62128917192783) (lf 1117009263874408532) (lf 62128917192783) (lf 62128917192783)) (node (lf 13872528070710259515448) (lf 129751768203276) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1677910023) (lf 123158389325888) (lf 1677910023) (lf 1677910023)) (node (lf 101717107957927) (lf 1134999473396219944) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696389844702937114) (lf 108864469516324) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8658067569) (lf 115458653700116) (lf 8658067569) (lf 8658067569))) (node (node (lf 188431) (lf 837748699420803088) (lf 188431) (lf 188431)) (node (lf 35738221912093) (lf 119852807749678) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315726437) (lf 13556768842) (lf 7315726437) (lf 7315726437)) (node (lf 3506487) (lf 1062977062656868388) (lf 3506487) (lf 3506487)))) (node (node (node (lf 22541666230281) (lf 3277173) (lf 8560172056890246201400) (lf 22541666230281)) (node (lf 127554691580040) (lf 1116992771199516696) (lf 127554691580040) (lf 127554691580040)) (node (lf 99740291179273090748661770) (lf 1135030259721961536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210991) (lf 747674506507878412) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973581) (lf 819747502097350696) (lf 8707908148962381332554) (lf 1140973581)) (node (lf 7583834129) (lf 1008892084881031196) (lf 7583834129) (lf 7583834129)) (node (lf 123159329751184) (lf 860285394489851912) (lf 123159329751184) (lf 123159329751184)) (node (lf 16980599019) (lf 6936723450620822208532) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428896601853558792) (lf 1008919577168183374) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825655833) (lf 963864884029014060) (lf 3825655833) (lf 3825655833)) (node (lf 16980287645) (lf 12819152934) (lf 16980287645) (lf 16980287645)) (node (lf 3219847) (lf 882798990016725028) (lf 3219847) (lf 3219847))) (node (node (lf 1826959) (lf 79169937997840) (lf 1826959) (lf 1826959)) (node (lf 138551150084252) (lf 113257214492718) (lf 138551150084252) (lf 138551150084252)) (node (lf 7047274535) (lf 15839256684) (lf 7047274535) (lf 7047274535)) (node (lf 3260741) (lf 8707745999584586399782) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 8707709972986590625834) (lf 1335431)) (node (lf 417827) (lf 7896161305839299887120) (lf 417827) (lf 417827)) (node (lf 46734412128261) (lf 1135007169977516086) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257833) (lf 666607519426314248) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403029131) (lf 3441023) (lf 107764756545596) (lf 10403029131)) (node (lf 7315234859) (lf 116555749425176) (lf 7315234859) (lf 7315234859)) (node (lf 59928820162573) (lf 119854284357708) (lf 59928820162573) (lf 59928820162573)) (node (lf 1126035163082014898) (lf 8707664920497642422284) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 936836693155217544) (lf 102265520603182) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 7852204083) (lf 92363272077352) (lf 7852204083) (lf 7852204083)) (node (lf 8929188018558074372242) (lf 909832137485139980) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141304224653501) (lf 8707664924895688933396) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85835946946058649289785356) (lf 138551552344176) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 136351858475176) (lf 94565516705836) (lf 136351858475176) (lf 136351858475176)) (node (lf 12987084341976450596896) (lf 12819300408) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3522841) (lf 101162854842404) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 101167015591986) (lf 2483200005)) (node (lf 1035927981061849222) (lf 85764994203672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503843527) (lf 1135009369000869946) (lf 15503843527) (lf 15503843527)) (node (lf 16040943787) (lf 6936804508817045258248) (lf 16040943787) (lf 16040943787))) (node (node (lf 81000833945388945089052676) (lf 89619862257680) (lf 8707773037675025088580) (lf 81000833945388945089052676)) (node (lf 103365704237196) (lf 9150359765465805717532) (lf 103365704237196) (lf 103365704237196)) (node (lf 131405532717255) (lf 981897975981359182) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130775) (lf 882782500563746828) (lf 16712130775) (lf 16712130775))) (node (node (lf 5704458261) (lf 1116999922454822970) (lf 5704458261) (lf 5704458261)) (node (lf 7852040213) (lf 927833887450071080) (lf 7852040213) (lf 7852040213)) (node (lf 12617996332616565440534) (lf 909808494965243924) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2105535) (lf 8707745989688981749780) (lf 2105535) (lf 2105535))) (node (node (lf 12684894365) (lf 9297861653864642740240) (lf 12684894365) (lf 12684894365)) (node (lf 9224227823600260169882) (lf 1008900882047959084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 1044942878508122180) (lf 1876131) (lf 1876131)) (node (lf 3211559) (lf 13556596772) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 127555295051826) (lf 9597689991)) (node (lf 57728185999397) (lf 94565516541976) (lf 57728185999397) (lf 57728185999397)) (node (lf 127557309087940) (lf 1117005965339246656) (lf 127557309087940) (lf 127557309087940)) (node (lf 110016824868412175078228012) (lf 129751499767816) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 774704907278172292) (lf 837759151358033948) (lf 8707800060372300988486) (lf 774704907278172292)) (node (lf 7583686697) (lf 85767007764508) (lf 7583686697) (lf 7583686697)) (node (lf 53331750395921) (lf 1008923971792142422) (lf 53331750395921) (lf 53331750395921)) (node (lf 136905775456441) (lf 765693303332306964) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282159251) (lf 13087146048) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 8043744278822639026216) (lf 135802102669479) (lf 135802102669479)) (node (lf 16846119115) (lf 114362027737124) (lf 16846119115) (lf 16846119115)) (node (lf 8658034785) (lf 8707908119275567382548) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 963849490866225168) (lf 1319063) (lf 1319063)) (node (lf 8389107757) (lf 138546787123246) (lf 8389107757) (lf 8389107757)) (node (lf 7852630117) (lf 1062960569982378058) (lf 7852630117) (lf 7852630117)) (node (lf 3506491) (lf 7231952430489609371686) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740061028098951421956) (lf 3408249) (lf 7674755362948341383224) (lf 9740061028098951421956)) (node (lf 32438747504683) (lf 116553870213144) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416439435) (lf 981897974504865868) (lf 120410416439435) (lf 120410416439435)) (node (lf 131407344877774) (lf 882782497342259212) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 5435957261) (lf 92369916100648) (lf 129756331606096) (lf 5435957261)) (node (lf 1466419) (lf 8265069172313467502620) (lf 1466419) (lf 1466419)) (node (lf 63228026216531) (lf 909801897895477256) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315707) (lf 8707610881700160389140) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946378259) (lf 963886881576763476) (lf 1946378259) (lf 1946378259)) (node (lf 31339772715033) (lf 1135001672419229740) (lf 31339772715033) (lf 31339772715033)) (node (lf 138553096568988) (lf 860288695306485802) (lf 138553096568988) (lf 138553096568988)) (node (lf 3318163) (lf 93466273333284) (lf 3318163) (lf 3318163))) (node (node (lf 2214830097) (lf 981863889644290064) (lf 2214830097) (lf 2214830097)) (node (lf 516143) (lf 1008922871206674478) (lf 516143) (lf 516143)) (node (lf 16577798375) (lf 1826932) (lf 16577798375) (lf 16577798375)) (node (lf 3211591) (lf 7674755353052736733222) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 8707800042780114944038) (lf 90117)) (node (lf 6509830169) (lf 927820693310636048) (lf 6509830169) (lf 6509830169)) (node (lf 96718788228421268288241696) (lf 1008926169741606958) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781959) (lf 6789032397843495747592) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731907717) (lf 3539321) (lf 8560226100085774745656) (lf 9731907717)) (node (lf 129205167038635) (lf 138546787123224) (lf 129205167038635) (lf 129205167038635)) (node (lf 1053955576127045770) (lf 963886874261880908) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 111225898279995991999184976) (lf 1062926485121433612) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 114908697059469) (lf 1134999476013858856) (lf 129756465823826) (lf 114908697059469)) (node (lf 133603213631667) (lf 1116978477548830748) (lf 133603213631667) (lf 133603213631667)) (node (lf 133605092925651) (lf 14966390792) (lf 133605092925651) (lf 133605092925651)) (node (lf 2072701) (lf 7453250299084138692628) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 981902379597906006) (lf 10537361547) (lf 10537361547)) (node (lf 3825541145) (lf 837764092986343468) (lf 3825541145) (lf 3825541145)) (node (lf 778327) (lf 860290894866645042) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 909824986230177828) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3277139) (lf 8560172049193664806954) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 8265105194513416765456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943859833552900) (lf 8265123229802647207990) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1117020816129425576) (lf 936823494652755976) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476885643) (lf 89619861717008) (lf 936852084371357756) (lf 11476885643)) (node (lf 7315234853) (lf 136347495825432) (lf 7315234853) (lf 7315234853)) (node (lf 44535523139655) (lf 1135043453861691468) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727329300565) (lf 7674674273965792755724) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10403094675) (lf 13087146030) (lf 10403094675) (lf 10403094675)) (node (lf 7852154917) (lf 92366493302824) (lf 7852154917) (lf 7852154917)) (node (lf 46734814781461) (lf 1044912086343999500) (lf 46734814781461) (lf 46734814781461)) (node (lf 1056887) (lf 8707691946493453205524) (lf 1056887) (lf 1056887))) (node (node (lf 10478020867438799912972) (lf 819734300642705424) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 94905178124558541550665754) (lf 963864884029259820) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 936852082962071612) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 1044938474622779428) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 7674728338052042227762) (lf 13221568645)) (node (lf 57727112241189) (lf 92362064068632) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466157489704943750) (lf 116553870311488) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 8707691939896383438856) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720907) (lf 13086752792) (lf 115461874925636) (lf 86321394720907)) (node (lf 3154468903) (lf 1008892084880785436) (lf 3154468903) (lf 3154468903)) (node (lf 8781650092566125297806) (lf 9298167932724164952142) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577781943) (lf 909804098328018956) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 113262784528448) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1499191) (lf 92366493450280) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 1062930883168428052) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023647) (lf 891794097865015316) (lf 2023647) (lf 2023647))) (node (node (lf 6936696433977169445004) (lf 8264898028930557345808) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4094124061) (lf 1116992771199516718) (lf 4094124061) (lf 4094124061)) (node (lf 1990891) (lf 945864779774967878) (lf 1990891) (lf 1990891)) (node (lf 3195179) (lf 1044949469739221028) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355835527) (lf 3195245) (lf 7674692312553558081592) (lf 13355835527)) (node (lf 57728185999369) (lf 116553870065688) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 1117009263874179136) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598572) (lf 6567707499954620760076) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9731956875) (lf 963877533110681628) (lf 114362765934666) (lf 9731956875)) (node (lf 7583670313) (lf 1008892084880932892) (lf 7583670313) (lf 7583670313)) (node (lf 12396716465226540220432) (lf 9298276023513268551766) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 136905708339384) (lf 891794094777729044) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 963870385950048390) (lf 116561319460940) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925158) (lf 1116985074618597416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101288605) (lf 778276) (lf 15101288605) (lf 15101288605)) (node (lf 17249050873) (lf 882796790993436708) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269903) (lf 1134986279256440848) (lf 1269903) (lf 1269903)) (node (lf 139100906021037) (lf 123151745384494) (lf 139100906021037) (lf 139100906021037)) (node (lf 6778560549) (lf 14966997074) (lf 6778560549) (lf 6778560549)) (node (lf 3440961) (lf 103365233573926) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 11141021734) (lf 1106053)) (node (lf 10805813393) (lf 1134986279256686608) (lf 10805813393) (lf 10805813393)) (node (lf 614467) (lf 136347495825454) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 630578722407284744) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 3391869) (lf 127555697705016) (lf 1138699)) (node (lf 1053936882281627786) (lf 7516815384) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59928820162635) (lf 1135023662652096588) (lf 59928820162635) (lf 59928820162635)) (node (lf 7986896947) (lf 6936741460621285212172) (lf 7986896947) (lf 7986896947))) (node (node (lf 114909770817677) (lf 94568939257900) (lf 15838642284) (lf 114909770817677)) (node (lf 1089973376620322978) (lf 7600833269868454576168) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 133604958691475) (lf 666609717040283660) (lf 133604958691475) (lf 133604958691475)) (node (lf 14020102025499227619388) (lf 6789203541226405904404) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14698111123) (lf 1135024766928781398) (lf 14698111123) (lf 14698111123)) (node (lf 66524816023593) (lf 9297996777246626889772) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827031) (lf 12819251250) (lf 1827031) (lf 1827031)) (node (lf 3293453) (lf 97864319909924) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3424597) (lf 114360618450986) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 8265123208911926280208) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 954865381221597242) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 74774575611912) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 89619861864464) (lf 12617416764) (lf 1155085)) (node (lf 33538124849165) (lf 8264898035527627112476) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644899552838074382) (lf 954876378217087054) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121147507) (lf 7231970430594467725324) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161207443) (lf 107214598045750) (lf 14161207443) (lf 14161207443)) (node (lf 7852236857) (lf 7600878305864728363048) (lf 7852236857) (lf 7852236857)) (node (lf 1531287650685190164) (lf 81370236092436) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 974959) (lf 103364025614356) (lf 974959) (lf 974959))) (node (node (lf 103914386186381) (lf 79172353589264) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001394393267) (lf 8265069181109560524844) (lf 138001394393267) (lf 138001394393267)) (node (lf 942187) (lf 891820484734795844) (lf 942187) (lf 942187)) (node (lf 3490079) (lf 13153894436) (lf 3490079) (lf 3490079)))) (node (node (node (lf 882786900221427845) (lf 3514795) (lf 108863597101106) (lf 882786900221427845)) (node (lf 31338833174537) (lf 1008898681950502936) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638077639) (lf 7516815424) (lf 15638077639) (lf 15638077639)) (node (lf 68727060930605) (lf 7453367386077380771848) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95117487743109) (lf 117658683621400) (lf 8707908145663846449220) (lf 95117487743109)) (node (lf 91277957943849737030778894) (lf 837755296893321244) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750412365) (lf 963886876006727764) (lf 53331750412365) (lf 53331750412365)) (node (lf 66528306077753) (lf 936825696092291084) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 116558702747780) (lf 119857706909760) (lf 116558702747780) (lf 116558702747780)) (node (lf 93694038668630720082395158) (lf 1008898681950797864) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798001593970114710) (lf 105015977410596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445859000902036996286) (lf 8560226080294565445652) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221207) (lf 8264916043329066860560) (lf 221207) (lf 221207)) (node (lf 68723570860061) (lf 113254932676654) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 1062958370959122502) (lf 1990819) (lf 1990819)) (node (lf 3424565) (lf 15570108452) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7453367412465659838520) (lf 7305658333200028598407)) (node (lf 128105521160329) (lf 100059853537304) (lf 128105521160329) (lf 128105521160329)) (node (lf 58829979639883) (lf 119854284357696) (lf 58829979639883) (lf 58829979639883)) (node (lf 138554371768492) (lf 81373255860236) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 13892706439) (lf 774711505823563816) (lf 127556905664586) (lf 13892706439)) (node (lf 4362412049) (lf 927827290380402716) (lf 4362412049) (lf 4362412049)) (node (lf 14027448465) (lf 105012487553032) (lf 14027448465) (lf 14027448465)) (node (lf 8389615675) (lf 1044916484390027284) (lf 8389615675) (lf 8389615675))) (node (node (lf 84626873552489231146975240) (lf 13087146060) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1515577) (lf 94562295332908) (lf 1515577) (lf 1515577)) (node (lf 16980386005) (lf 129755190755364) (lf 16980386005) (lf 16980386005)) (node (lf 3162371) (lf 1044926379994693668) (lf 3162371) (lf 3162371))) (node (node (lf 1564823) (lf 9150404794865009737744) (lf 1564823) (lf 1564823)) (node (lf 138551150198956) (lf 954876376337989678) (lf 138551150198956) (lf 138551150198956)) (node (lf 129757943210180) (lf 15570821224) (lf 129757943210180) (lf 129757943210180)) (node (lf 3178821) (lf 7674728331454972461094) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 801734199945347114) (lf 1597573)) (node (lf 303139) (lf 927820695592353808) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 954863182198341686) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860028456) (lf 6936642379230459625480) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5033271307) (lf 3539325) (lf 1062950674914705464) (lf 5033271307)) (node (lf 3020251173) (lf 1008919572671741976) (lf 3020251173) (lf 3020251173)) (node (lf 59928551710733) (lf 1117010363385823308) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846315731) (lf 6789203536828359393292) (lf 16846315731) (lf 16846315731))) (node (node (lf 936828446616682632) (lf 927836092177694764) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4094107699) (lf 774711502401011752) (lf 4094107699) (lf 4094107699)) (node (lf 133605361344659) (lf 860285394758287372) (lf 133605361344659) (lf 133605361344659)) (node (lf 139105067180221) (lf 7674647256766074994708) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8043618171440365453450) (lf 123158389456992) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416630952) (lf 963864884029161516) (lf 12416630952) (lf 12416630952)) (node (lf 1585320401457250336) (lf 846777891391242296) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3408153) (lf 12348489764) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409392645) (lf 3490135) (lf 8707908131370195288106) (lf 1409392645)) (node (lf 1035927981128999074) (lf 1116971880479064080) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12027736546106338197510) (lf 1135009369000771642) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726091) (lf 97865662087176) (lf 15906726091) (lf 15906726091))) (node (node (lf 42333143965709) (lf 954852740864573456) (lf 7674755369545411149892) (lf 42333143965709)) (node (lf 130304812884139) (lf 7600833263271384809500) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405666967751) (lf 9150548944137946316878) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986667575) (lf 107761535320076) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 107214866481210) (lf 1220629) (lf 1220629)) (node (lf 4093943829) (lf 837761893963087912) (lf 4093943829) (lf 4093943829)) (node (lf 14295802005) (lf 891794096455729172) (lf 14295802005) (lf 14295802005)) (node (lf 2105591) (lf 7674728321559367811092) (lf 2105591) (lf 2105591))) (node (node (lf 103914654638229) (lf 7822122127965194256400) (lf 103914654638229) (lf 103914654638229)) (node (lf 9224227824150620029098) (lf 963864885774172204) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925349) (lf 13154115652) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 13288128548) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 8707800049377184710706) (lf 2617319431)) (node (lf 2751766537) (lf 94561087356952) (lf 2751766537) (lf 2751766537)) (node (lf 14027366537) (lf 981897974504865856) (lf 14027366537) (lf 14027366537)) (node (lf 110016824881924623630630956) (lf 8707773004689676255240) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 702640716170477700) (lf 756694358065217564) (lf 111063962566726) (lf 702640716170477700)) (node (lf 7583686701) (lf 837755300114546716) (lf 7583686701) (lf 7583686701)) (node (lf 53331750412305) (lf 1135023662652325972) (lf 53331750412305) (lf 53331750412305)) (node (lf 13872496543863466164280) (lf 9396191244) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3691192343) (lf 7516717091) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957911) (lf 8265069178910537269288) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569931) (lf 108858027065380) (lf 14698569931) (lf 14698569931)) (node (lf 8658067553) (lf 127553281785876) (lf 8658067553) (lf 8658067553))) (node (node (lf 778263) (lf 79169132544016) (lf 778263) (lf 778263)) (node (lf 68723839311917) (lf 123151745286190) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852597349) (lf 14966931530) (lf 7852597349) (lf 7852597349)) (node (lf 3522871) (lf 127551134302244) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740061023700435124228) (lf 3309941) (lf 8707746009480191049784) (lf 9740061023700435124228)) (node (lf 1044936279962468488) (lf 102258876825624) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 99740291233316286277107722) (lf 136347495825472) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449731119) (lf 765688905285795852) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973577) (lf 837761900606865448) (lf 1062960570519355466) (lf 1140973577)) (node (lf 11215908652483279650832) (lf 85769423781916) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1728595) (lf 891817738707189768) (lf 1728595) (lf 1728595)) (node (lf 16980599003) (lf 7231871355800711905300) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428900450345598984) (lf 1008919579315667022) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8120639543) (lf 1008900880973807660) (lf 8120639543) (lf 8120639543)) (node (lf 138553499271380) (lf 11140849702) (lf 138553499271380) (lf 138553499271380)) (node (lf 3252619) (lf 936842186350477348) (lf 3252619) (lf 3252619))) (node (node (lf 8191210140627507527822) (lf 927820693310537744) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 532543) (lf 1117005965339246638) (lf 532543) (lf 532543)) (node (lf 7986798631) (lf 15838576735) (lf 7986798631) (lf 7986798631)) (node (lf 3293509) (lf 7453376409769309945894) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597575) (lf 3244369) (lf 846770196219133994) (lf 1597575)) (node (lf 1368227) (lf 954842293356625936) (lf 1368227) (lf 1368227)) (node (lf 11953940565911115702338) (lf 1116992771199696950) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16712016101) (lf 747672307484622856) (lf 16712016101) (lf 16712016101))) (node (node (lf 11476770955) (lf 3506559) (lf 882808888842813500) (lf 11476770955)) (node (lf 24741897609229) (lf 1117009263874179096) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551661581) (lf 123152819290188) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727597867093) (lf 6936804511016068513804) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1204243) (lf 10939269166) (lf 1204243) (lf 1204243)) (node (lf 4094058533) (lf 92364077383720) (lf 4094058533) (lf 4094058533)) (node (lf 8929206032956583854226) (lf 909804096918732812) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 17249050813) (lf 801722105317441556) (lf 17249050813) (lf 17249050813))) (node (node (lf 10477894764999764770828) (lf 1135043458626453624) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16644513960) (lf 1116987273641459756) (lf 16644513960) (lf 16644513960)) (node (lf 17248821457) (lf 12348809272) (lf 17248821457) (lf 17248821457)) (node (lf 3375389) (lf 882808885621522468) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3473755) (lf 828760195756130354) (lf 4630683653)) (node (lf 1384489) (lf 85766202163224) (lf 1384489) (lf 1384489)) (node (lf 13893165191) (lf 8265069188806141919290) (lf 13893165191) (lf 13893165191)) (node (lf 16846250187) (lf 7231952413996934955016) (lf 16846250187) (lf 16846250187))) (node (node (lf 81000834017446539126980612) (lf 107212048302096) (lf 114362363281476) (lf 81000834017446539126980612)) (node (lf 129754989961386) (lf 85766202310684) (lf 129754989961386) (lf 129754989961386)) (node (lf 113813078204559) (lf 9150566958536455831630) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130743) (lf 891789699818504204) (lf 16712130743) (lf 16712130743))) (node (node (lf 5704491029) (lf 5100797987) (lf 5704491029) (lf 5704491029)) (node (lf 11363716799950966112292) (lf 954855485616947240) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 12618104422856248672278) (lf 945837291984273428) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056439) (lf 882786898610257940) (lf 2056439) (lf 2056439))) (node (node (lf 103914386137229) (lf 756683905322778640) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548349) (lf 1116987273641852972) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 1044942872669577284) (lf 1925351) (lf 1925351)) (node (lf 3227943) (lf 1044946171204288548) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10134560903) (lf 3228009) (lf 129754318340146) (lf 10134560903)) (node (lf 57727112224777) (lf 1116987273641295896) (lf 57727112224777) (lf 57727112224777)) (node (lf 114362498449544) (lf 1135020364117164096) (lf 114362498449544) (lf 114362498449544)) (node (lf 110016824881924623227781164) (lf 9127755784) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 774704907479523460) (lf 89620667170844) (lf 127556637229126) (lf 774704907479523460)) (node (lf 4362461201) (lf 927827290380304412) (lf 4362461201) (lf 4362461201)) (node (lf 62127843418129) (lf 9150593984532266614870) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303956185273) (lf 801722100888141844) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429642899) (lf 136350381572160) (lf 14429642899) (lf 14429642899)) (node (lf 100617327796375) (lf 8265105207707556298792) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698504347) (lf 114355585286180) (lf 14698504347) (lf 14698504347)) (node (lf 8658034753) (lf 1044916485195890708) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319055) (lf 981863889644142608) (lf 1319055) (lf 1319055)) (node (lf 8389107741) (lf 113254932774958) (lf 8389107741) (lf 8389107741)) (node (lf 7315693637) (lf 13960208464) (lf 7315693637) (lf 7315693637)) (node (lf 3244349) (lf 7674674288259443916838) (lf 3244349) (lf 3244349)))) (node (node (node (lf 92918464454791) (lf 3424633) (lf 111063023042616) (lf 92918464454791)) (node (lf 90068884532267570048622626) (lf 119852807749656) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 129206509461643) (lf 1008919572671742028) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129722695761) (lf 909804095509135372) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2214731785) (lf 954870334661230632) (lf 13959594064) (lf 2214731785)) (node (lf 3959873587) (lf 7896161312436369653788) (lf 3959873587) (lf 3959873587)) (node (lf 102158438020456222141603906) (lf 945860934235734024) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846250203) (lf 6567806583544469602324) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 1008922875703066708) (lf 3959660571) (lf 3959660571)) (node (lf 66524279136281) (lf 819749694476828716) (lf 66524279136281) (lf 66524279136281)) (node (lf 138553499222172) (lf 860290894329774122) (lf 138553499222172) (lf 138553499222172)) (node (lf 3350935) (lf 828760191729549348) (lf 3350935) (lf 3350935))) (node (node (lf 4362346525) (lf 1008885487811166224) (lf 4362346525) (lf 4362346525)) (node (lf 1564859) (lf 116555749425198) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 1062977062656868447) (lf 15638257863) (lf 15638257863)) (node (lf 3227975) (lf 8560199068592405823526) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 936839989743452198) (lf 286725)) (node (lf 4362346513) (lf 1008885487811264528) (lf 4362346513) (lf 4362346513)) (node (lf 1597507) (lf 119854284357678) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 7231754255613330292744) (lf 16577781927) (lf 16577781927))) (node (node (lf 11342520453) (lf 3187075) (lf 8707800052675719594040) (lf 11342520453)) (node (lf 129204227498123) (lf 113254932774936) (lf 129204227498123) (lf 129204227498123)) (node (lf 1053962173196812426) (lf 1008922871206674508) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1990771) (lf 76973598867468) (lf 1990771) (lf 1990771))) (node (node (lf 114908697059465) (lf 94568939110444) (lf 14093811794) (lf 114908697059465)) (node (lf 133602945163411) (lf 1134992876326748188) (lf 133602945163411) (lf 133602945163411)) (node (lf 118211795902611) (lf 1044909887320743944) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727329366077) (lf 93468420816916) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550643867) (lf 1008923975214694486) (lf 12550643867) (lf 12550643867)) (node (lf 8120639529) (lf 7600896322462261133356) (lf 8120639529) (lf 8120639529)) (node (lf 778319) (lf 882810542271004722) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 936846584397053988) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3293523) (lf 7453376411968333201450) (lf 1597587)) (node (lf 1368103) (lf 963849492611383312) (lf 1368103) (lf 1368103)) (node (lf 15369674949) (lf 1116992771199991862) (lf 15369674949) (lf 15369674949)) (node (lf 1925227) (lf 9127100424) (lf 1925227) (lf 1925227))) (node (node (lf 13624369291) (lf 107212047761424) (lf 115461338054716) (lf 13624369291)) (node (lf 4094009357) (lf 138546787516440) (lf 4094009357) (lf 4094009357)) (node (lf 43435743043599) (lf 7896161339924160348238) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389566549) (lf 101164465455116) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013707411) (lf 136352529055790) (lf 12013707411) (lf 12013707411)) (node (lf 7852154901) (lf 1116985074618056744) (lf 7852154901) (lf 7852154901)) (node (lf 64327135158293) (lf 1062954524816015372) (lf 64327135158293) (lf 64327135158293)) (node (lf 1056863) (lf 828743703081713684) (lf 1056863) (lf 1056863))) (node (node (lf 86322065875085) (lf 79169132363792) (lf 86322065875085) (lf 86322065875085)) (node (lf 94905178124558541550600218) (lf 1008900880974053420) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876645) (lf 945859282216828988) (lf 876645) (lf 876645)) (node (lf 3359007) (lf 103361878130724) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 107764085456946) (lf 10000375941)) (node (lf 3825541159) (lf 92363272028184) (lf 3825541159) (lf 3825541159)) (node (lf 14027382981) (lf 117653516156992) (lf 14027382981) (lf 14027382981)) (node (lf 62129722712141) (lf 828737106011947016) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 95117487743115) (lf 10939367448) (lf 127556503011396) (lf 95117487743115)) (node (lf 3154468879) (lf 85769423536156) (lf 3154468879) (lf 3154468879)) (node (lf 8781650092566125265038) (lf 1117005965339525198) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577650871) (lf 114358605185036) (lf 16577650871) (lf 16577650871))) (node (node (lf 116558702747794) (lf 116561319460928) (lf 116558702747794) (lf 116558702747794)) (node (lf 31339772698647) (lf 1116985074618204200) (lf 31339772698647) (lf 31339772698647)) (node (lf 999917328870719638) (lf 1062972117538930708) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023615) (lf 111060607123476) (lf 2023615) (lf 2023615))) (node (node (lf 270363) (lf 756683909751963664) (lf 270363) (lf 270363)) (node (lf 8389107771) (lf 102258876825646) (lf 8389107771) (lf 8389107771)) (node (lf 1925315) (lf 13289119814) (lf 1925315) (lf 1925315)) (node (lf 3309867) (lf 1062963868517138468) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208417415) (lf 3244397) (lf 103366441533496) (lf 11208417415)) (node (lf 101716168335497) (lf 123151745138712) (lf 101716168335497) (lf 101716168335497)) (node (lf 50033081294923) (lf 1135023662652096576) (lf 50033081294923) (lf 50033081294923)) (node (lf 130307833233580) (lf 6789068428839538032652) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9731956871) (lf 89620667564060) (lf 8560226109981379395658) (lf 9731956871)) (node (lf 4362444817) (lf 85769423683612) (lf 4362444817) (lf 4362444817)) (node (lf 12396716473473078771728) (lf 1008926170815397978) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1153058410315186360) (lf 909808493555646484) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 13745439023113) (lf 117660831105100) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 1134999473396514856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980336853) (lf 1826852) (lf 16980336853) (lf 16980336853)) (node (lf 17249050849) (lf 909818389160312868) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564827) (lf 819734301314039824) (lf 1564827) (lf 1564827)) (node (lf 139100906021021) (lf 7516815406) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906709733) (lf 1044950569250971730) (lf 15906709733) (lf 15906709733)) (node (lf 3506497) (lf 8707709970787567370278) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3539277) (lf 8707908129171172032550) (lf 1138821)) (node (lf 15100813469) (lf 7822347307946563190800) (lf 15100813469) (lf 15100813469)) (node (lf 680003) (lf 138546787516462) (lf 680003) (lf 680003)) (node (lf 108807751488355205487820840) (lf 666607514057605128) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1006739467) (lf 3416479) (lf 129754720993336) (lf 1006739467)) (node (lf 8633913990596238000266) (lf 136347495530520) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388921869) (lf 981902372551442508) (lf 44535388921869) (lf 44535388921869)) (node (lf 7718199347) (lf 7231889365801174908940) (lf 7718199347) (lf 7718199347))) (node (node (lf 114909770817673) (lf 94562496806956) (lf 1062977063193772136) (lf 114909770817673)) (node (lf 1089971177395601554) (lf 7895981175048344272936) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 133605361377491) (lf 105012755988492) (lf 133605361377491) (lf 133605361377491)) (node (lf 14020102025499227553852) (lf 6936777493816350752788) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 12550627467) (lf 119859854573658) (lf 12550627467) (lf 12550627467)) (node (lf 66524816023577) (lf 94563100786732) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827023) (lf 14966734898) (lf 1827023) (lf 1827023)) (node (lf 3326221) (lf 846777889042399268) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 8707800044979138199594) (lf 1409359877)) (node (lf 100616656707719) (lf 981863891120898064) (lf 100616656707719) (lf 100616656707719)) (node (lf 47834057990151) (lf 981886979388473402) (lf 47834057990151) (lf 47834057990151)) (node (lf 7181262891) (lf 6789149491433807593480) (lf 7181262891) (lf 7181262891))) (node (node (lf 42332338626571) (lf 79169334018064) (lf 8707908141265799938108) (lf 42332338626571)) (node (lf 59927477723173) (lf 756690506821730332) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912858300615) (lf 9150539936938691559502) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121147495) (lf 103363488743436) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 954870335600754742) (lf 12013756563) (lf 12013756563)) (node (lf 3825508373) (lf 819747498674798632) (lf 3825508373) (lf 3825508373)) (node (lf 14295916741) (lf 1004393986301149204) (lf 14295916741) (lf 14295916741)) (node (lf 974943) (lf 8560136008302017871892) (lf 974943) (lf 974943))) (node (node (lf 10537361549) (lf 1116971880478343184) (lf 10537361549) (lf 10537361549)) (node (lf 103916399583387) (lf 927836088755142700) (lf 103916399583387) (lf 103916399583387)) (node (lf 942147) (lf 909834883244310596) (lf 942147) (lf 942147)) (node (lf 3178789) (lf 1044942872669356068) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3539297) (lf 891810590539431986) (lf 1105927)) (node (lf 57728185999399) (lf 92366493253656) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027382921) (lf 136347495530560) (lf 14027382921) (lf 14027382921)) (node (lf 62129722466349) (lf 107761266884616) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 95118293082253) (lf 117660831105048) (lf 1044942873474957380) (lf 95118293082253)) (node (lf 3154485289) (lf 837755297698627612) (lf 3154485289) (lf 3154485289)) (node (lf 62127843434573) (lf 9298122900026426048596) (lf 62127843434573) (lf 62127843434573)) (node (lf 13872528070710259515496) (lf 115458116829196) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1237015) (lf 119859854393408) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 92366493548584) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 107764957872164) (lf 1794139) (lf 1794139)) (node (lf 2105473) (lf 8707800032884510294036) (lf 2105473) (lf 2105473))) (node (node (lf 516123) (lf 774698308261478416) (lf 516123) (lf 516123)) (node (lf 4362575901) (lf 116553870213166) (lf 4362575901) (lf 4362575901)) (node (lf 8929278100447367282850) (lf 108864469893190) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 15838576676) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3457393) (lf 7674728341350577111096) (lf 1122313)) (node (lf 101166412513416) (lf 954863182198259736) (lf 101166412513416) (lf 101166412513416)) (node (lf 99740291233317385855918146) (lf 123152819290176) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1957999) (lf 8707529812508821061644) (lf 1957999) (lf 1957999))) (node (node (lf 927820697673220230) (lf 92369915854888) (lf 129755928952906) (lf 927820697673220230)) (node (lf 7583834153) (lf 954848888547278876) (lf 7583834153) (lf 7583834153)) (node (lf 123709085573265) (lf 74773166325768) (lf 123709085573265) (lf 123709085573265)) (node (lf 8255135803) (lf 1062930883167944724) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330320810210796666888) (lf 136352529055820) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4362543159) (lf 94563100639276) (lf 4362543159) (lf 4362543159)) (node (lf 15101239453) (lf 129749620613156) (lf 15101239453) (lf 15101239453)) (node (lf 3187075) (lf 801734195516096548) (lf 3187075) (lf 3187075))) (node (node (lf 1826967) (lf 837748699823554576) (lf 1826967) (lf 1826967)) (node (lf 138551150198940) (lf 981897974504865838) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892455) (lf 15570108511) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 107763280150566) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 101166478721066) (lf 1138823)) (node (lf 319523) (lf 9150512881256066826256) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 100063074844726) (lf 1728707) (lf 1728707)) (node (lf 16712016103) (lf 81372987424776) (lf 16712016103) (lf 16712016103))) (node (node (lf 5033517067) (lf 3359103) (lf 7453367414664683094076) (lf 5033517067)) (node (lf 4094009387) (lf 113257214492696) (lf 4094009387) (lf 4094009387)) (node (lf 59928820162629) (lf 1135024762163740748) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846315699) (lf 7674647252368028483596) (lf 16846315699) (lf 16846315699))) (node (node (lf 936836693155233932) (lf 981879287706239020) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 3825623077) (lf 9150359772062875484200) (lf 3825623077) (lf 3825623077)) (node (lf 8929206034056162730178) (lf 846753702135431180) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980598973) (lf 97866467393556) (lf 16980598973) (lf 16980598973))) (node (node (lf 1286173) (lf 1117015865977405536) (lf 1286173) (lf 1286173)) (node (lf 136351858475176) (lf 981879282807078956) (lf 136351858475176) (lf 136351858475176)) (node (lf 1585337444088922144) (lf 882806688410271800) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3424537) (lf 1044936275599491108) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3539287) (lf 6936804531906789441586) (lf 2483134469)) (node (lf 1035920284480454790) (lf 1134986279256981520) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12027736550504384708614) (lf 954865381221695546) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726059) (lf 8707664918298619166728) (lf 15906726059) (lf 15906726059))) (node (node (lf 42334217805837) (lf 954870333050617872) (lf 111063828348996) (lf 42334217805837)) (node (lf 130303739125901) (lf 7822194192156302082076) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912858267791) (lf 9298122896727891165262) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712130803) (lf 8560172032700990390284) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946361877) (lf 102265521045562) (lf 1946361877) (lf 1946361877)) (node (lf 7852236837) (lf 837761897184313384) (lf 7852236837) (lf 7852236837)) (node (lf 117112082825364) (lf 1004411578487455764) (lf 117112082825364) (lf 117112082825364)) (node (lf 2105583) (lf 107762072190996) (lf 2105583) (lf 2105583))) (node (node (lf 103914654638221) (lf 702640714223419408) (lf 103914654638221) (lf 103914654638221)) (node (lf 9224227824150620029082) (lf 8265123224305089069100) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990885) (lf 14966882372) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 108859436351524) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 936846586813218866) (lf 4764803079)) (node (lf 7046766629) (lf 94562295316504) (lf 7046766629) (lf 7046766629)) (node (lf 15637979273) (lf 1008919572671742016) (lf 15637979273) (lf 15637979273)) (node (lf 110016382146554406048989228) (lf 114358336749576) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 774698310208405636) (lf 774708756574732316) (lf 8707773038774536716358) (lf 774698310208405636)) (node (lf 4362461225) (lf 9150422815860589019164) (lf 4362461225) (lf 4362461225)) (node (lf 62127843434513) (lf 8265123247394833252438) (lf 62127843434513) (lf 62127843434513)) (node (lf 13872528070710259417144) (lf 8707908114877520871436) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5838675991) (lf 10939662400) (lf 5838675991) (lf 5838675991)) (node (lf 135802102669491) (lf 927833889731887144) (lf 135802102669491) (lf 135802102669491)) (node (lf 16846119123) (lf 111063492804644) (lf 16846119123) (lf 16846119123)) (node (lf 8658067521) (lf 129752305074196) (lf 8658067521) (lf 8658067521))) (node (node (lf 86441664369572614215221262) (lf 79169937850384) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723839311901) (lf 7516717102) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258181) (lf 1044946171204460618) (lf 7047258181) (lf 7047258181)) (node (lf 3359035) (lf 129750157590564) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740061028098481635332) (lf 3252619) (lf 7674737348549831868472) (lf 9740061028098481635332)) (node (lf 127555698237576) (lf 5100797976) (lf 127555698237576) (lf 127555698237576)) (node (lf 99740291233317385788735498) (lf 138546787516480) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 801717702841630732) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140957193) (lf 92369916002344) (lf 115462680232016) (lf 1140957193)) (node (lf 11216124825265393434640) (lf 1134992876326453276) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 50033618231379) (lf 891787499385962504) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980598971) (lf 7453232284685629177876) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330428900450345582600) (lf 113262784806990) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35737953558553) (lf 94565516558380) (lf 35737953558553) (lf 35737953558553)) (node (lf 123159933780124) (lf 14966636582) (lf 123159933780124) (lf 123159933780124)) (node (lf 3285391) (lf 11408850980) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 954842291477413904) (lf 1318945) (lf 1318945)) (node (lf 516155) (lf 1135020364117164078) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 1564788) (lf 6912794663) (lf 6912794663)) (node (lf 3342661) (lf 108862791794726) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204363) (lf 3293521) (lf 7453367404769078444074) (lf 1204363)) (node (lf 1400995) (lf 9150539902853831098384) (lf 1400995) (lf 1400995)) (node (lf 11953868503918561476612) (lf 8043708257722201391158) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 136904835899561) (lf 801715503818375176) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624254603) (lf 734172510832263184) (lf 108864268189756) (lf 13624254603)) (node (lf 59926403964965) (lf 1008923970718318616) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124497688531386380) (lf 1117015860944044108) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389599349) (lf 7231952416195958210572) (lf 8389599349) (lf 8389599349))) (node (node (lf 5570207763) (lf 13086752814) (lf 5570207763) (lf 5570207763)) (node (lf 4094058517) (lf 954855485616799784) (lf 4094058517) (lf 4094058517)) (node (lf 8929206034056095482002) (lf 945832893937762316) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980484285) (lf 6936804515414115024916) (lf 16980484285) (lf 16980484285))) (node (node (lf 10478020867438799962132) (lf 702640708586242064) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1531963) (lf 1135001672419377196) (lf 1531963) (lf 1531963)) (node (lf 15101206689) (lf 14966784056) (lf 15101206689) (lf 15101206689)) (node (lf 3391773) (lf 909830483788398628) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 7674692309255023198258) (lf 4630814725)) (node (lf 2751782949) (lf 1008892084880637976) (lf 2751782949) (lf 2751782949)) (node (lf 15503909063) (lf 8265105217603160948794) (lf 15503909063) (lf 15503909063)) (node (lf 16846250155) (lf 7674674271766769500168) (lf 16846250155) (lf 16846250155))) (node (node (lf 81000834017453136398098442) (lf 1116999919636250640) (lf 8560226106682844512324) (lf 81000834017453136398098442)) (node (lf 129753983303820) (lf 85767007617052) (lf 129753983303820) (lf 129753983303820)) (node (lf 131405532684431) (lf 9298140911126400680014) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880279) (lf 7674755338759085572108) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670547) (lf 10939367488) (lf 117108525670547) (lf 117108525670547)) (node (lf 11363716799950966112276) (lf 963862685005905960) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 12618104422856248573974) (lf 12819005460) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056431) (lf 7453376399873705295892) (lf 2056431) (lf 2056431))) (node (node (lf 10537312397) (lf 6715371526736136437776) (lf 10537312397) (lf 10537312397)) (node (lf 4362575931) (lf 1135001672419770412) (lf 4362575931) (lf 4362575931)) (node (lf 1990887) (lf 1062957271447494724) (lf 1990887) (lf 1990887)) (node (lf 3309863) (lf 1062960569982205988) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 11946328114) (lf 11208302727)) (node (lf 3825541129) (lf 100059182383128) (lf 3825541129) (lf 3825541129)) (node (lf 127556637982856) (lf 963886874261880896) (lf 127556637982856) (lf 127556637982856)) (node (lf 139104127639725) (lf 8707908112678497615880) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171471) (lf 107212853215260) (lf 129755660517446) (lf 1171471)) (node (lf 7583834159) (lf 954848888547180572) (lf 7583834159) (lf 7583834159)) (node (lf 62128917192721) (lf 9298167937122211463254) (lf 62128917192721) (lf 62128917192721)) (node (lf 140754200477928) (lf 828743699055018004) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 12282159239) (lf 136352529055808) (lf 12282159239) (lf 12282159239)) (node (lf 135801968418983) (lf 963862686750916648) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 115461539381284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969249) (lf 1062930883705405460) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564833) (lf 1008885487811018768) (lf 1564833) (lf 1564833)) (node (lf 68723570745373) (lf 116553870311470) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693605) (lf 13959422032) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 101166210285606) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9731907719) (lf 3449251) (lf 8707773031077955321912) (lf 9731907719)) (node (lf 90068884478223274941366282) (lf 123151745286168) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314768011) (lf 113257214492748) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584194665) (lf 936825693676011532) (lf 7584194665) (lf 7584194665))) (node (node (lf 5435957257) (lf 981877088682983464) (lf 8707908152260916215888) (lf 5435957257)) (node (lf 7717969971) (lf 954848890426392604) (lf 7717969971) (lf 7717969971)) (node (lf 102158438002440724053245970) (lf 945830694914506760) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846250171) (lf 6789167512429386874900) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107144219) (lf 116559172206676) (lf 6107144219) (lf 6107144219)) (node (lf 4362543145) (lf 8264961094718503436332) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 11409285162) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 846774590507466788) (lf 3178761) (lf 3178761))) (node (node (lf 6509830173) (lf 79172353916944) (lf 6509830173) (lf 6509830173)) (node (lf 1564855) (lf 1135023662652096558) (lf 1564855) (lf 1564855)) (node (lf 15638257831) (lf 127556167565416) (lf 15638257831) (lf 15638257831)) (node (lf 3260743) (lf 8707773021182350671910) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90119) (lf 3244363) (lf 127554489745446) (lf 90119)) (node (lf 6509830161) (lf 79172354015248) (lf 6509830161) (lf 6509830161)) (node (lf 565315) (lf 123152819290158) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 76974940848136) (lf 15503777959) (lf 15503777959))) (node (node (lf 11342585993) (lf 3219847) (lf 936849885348102200) (lf 11342585993)) (node (lf 837764100167843978) (lf 116553870311448) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8634058124478159274122) (lf 116555749425228) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 7231871351402665394188) (lf 7852679251) (lf 7852679251))) (node (node (lf 88520417976457) (lf 837764099630121004) (lf 129757942218856) (lf 88520417976457)) (node (lf 133603213598867) (lf 774711497971826728) (lf 133603213598867) (lf 133603213598867)) (node (lf 133605361361107) (lf 1062924286098661384) (lf 133605361361107) (lf 133605361361107)) (node (lf 14020102025499227619436) (lf 8707628896098669903892) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14698127515) (lf 1008923977362178134) (lf 14698127515) (lf 14698127515)) (node (lf 8120639513) (lf 837764096207568940) (lf 8120639513) (lf 8120639513)) (node (lf 1843423) (lf 891817741525762098) (lf 1843423) (lf 1843423)) (node (lf 3195149) (lf 11945787428) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3342675) (lf 7674755355251759988778) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 9150548910053085855760) (lf 30239724216359) (lf 30239724216359)) (node (lf 14295801989) (lf 102259682181178) (lf 14295801989) (lf 14295801989)) (node (lf 8255283307) (lf 1044909887320260616) (lf 8255283307) (lf 8255283307))) (node (node (lf 13624500363) (lf 819744752043212816) (lf 127555966140476) (lf 13624500363)) (node (lf 7315365933) (lf 756690502392545308) (lf 7315365933) (lf 7315365933)) (node (lf 100949364644900102929465358) (lf 8043735292514105196622) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434676557187077582389332) (lf 8707691942095406694412) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161191059) (lf 138549404860462) (lf 14161191059) (lf 14161191059)) (node (lf 4094107685) (lf 1134999473395974184) (lf 4094107685) (lf 4094107685)) (node (lf 64327135043605) (lf 1062926485121916940) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007735) (lf 7231970434992514236436) (lf 1007735) (lf 1007735))) (node (node (lf 103914386186389) (lf 954842291477086224) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399648939) (lf 94565516804140) (lf 103916399648939) (lf 103916399648939)) (node (lf 876647) (lf 12617244732) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 909834881834975268) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 8707746006181656166450) (lf 13221601413)) (node (lf 2751782921) (lf 92364077334552) (lf 2751782921) (lf 2751782921)) (node (lf 15637995717) (lf 119852807848000) (lf 15637995717) (lf 15637995717)) (node (lf 62129722662989) (lf 7231970428395444469768) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 95118293049483) (lf 13086851096) (lf 129755526299716) (lf 95118293049483)) (node (lf 3154436111) (lf 1116978477548290076) (lf 3154436111) (lf 3154436111)) (node (lf 8781650092016033906830) (lf 1135020364117442638) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9150697582724241866934) (lf 8560226075896518934540) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 116558232961156) (lf 117658683621440) (lf 116558232961156) (lf 116558232961156)) (node (lf 65424767508519) (lf 1134999473396121640) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553951382) (lf 105014769303588) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1958111) (lf 8707773011286746021908) (lf 1958111) (lf 1958111))) (node (node (lf 270359) (lf 774698303832293392) (lf 270359) (lf 270359)) (node (lf 33539064438813) (lf 102262098051118) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925283) (lf 13288333382) (lf 1925283) (lf 1925283)) (node (lf 3359023) (lf 114356994572324) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3309933) (lf 8560136028093227171896) (lf 13355901063)) (node (lf 128105521160359) (lf 7516569624) (lf 128105521160359) (lf 128105521160359)) (node (lf 58829979623499) (lf 981902372551442496) (lf 58829979623499) (lf 58829979623499)) (node (lf 138554371817644) (lf 7231790286609372577804) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 13892722831) (lf 107212853608476) (lf 8707800062571324244042) (lf 13892722831)) (node (lf 7583834157) (lf 1116978477548437532) (lf 7583834157) (lf 7583834157)) (node (lf 12396716473473078755344) (lf 1117015860944175200) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 140754200363192) (lf 936830091722522644) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 31337759301641) (lf 119859854393420) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 819749693805674540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698586269) (lf 127556167467044) (lf 14698586269) (lf 14698586269)) (node (lf 17249018081) (lf 936839987327189028) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826971) (lf 7896026197850478526480) (lf 1826971) (lf 1826971)) (node (lf 139100905906333) (lf 136347495530542) (lf 139100905906333) (lf 139100905906333)) (node (lf 15638241477) (lf 1062964973599031378) (lf 15638241477) (lf 15638241477)) (node (lf 3522881) (lf 846767997195878438) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 6936777505910978658346) (lf 1204357)) (node (lf 15100813457) (lf 8043708236831480463376) (lf 15100813457) (lf 15100813457)) (node (lf 1614019) (lf 837769591349788726) (lf 1614019) (lf 1614019)) (node (lf 13282160193960349040680) (lf 6567707497755597504520) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1812045835) (lf 3441021) (lf 12348981304) (lf 1812045835)) (node (lf 1053944578863022218) (lf 138546787221528) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551710789) (lf 1008923970718318668) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577880275) (lf 93467883945996) (lf 16577880275) (lf 16577880275))) (node (node (lf 720655664502898824) (lf 94568939356204) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1089973376418857106) (lf 8043555127638289121320) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 120410953375891) (lf 76972189581324) (lf 120410953375891) (lf 120410953375891)) (node (lf 14020102025498824900668) (lf 7231925398996240449556) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 14698111115) (lf 1117012567442522202) (lf 14698111115) (lf 14698111115)) (node (lf 66524279021593) (lf 927836086473326636) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843297) (lf 1044940128856637490) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 882806686598234148) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3408215) (lf 129753781469226) (lf 2483101701)) (node (lf 127005875314855) (lf 1008885488885170192) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736550504854511682) (lf 102262098100282) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040960235) (lf 91268592222216) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143932939) (lf 107212047908880) (lf 1062952873937961020) (lf 42333143932939)) (node (lf 59926403915789) (lf 774704900902060060) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967755) (lf 8043744299713359953998) (lf 131405666967755) (lf 131405666967755)) (node (lf 8121147479) (lf 7453367388276404027404) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 100066497790006) (lf 14161240211) (lf 14161240211)) (node (lf 7852204069) (lf 9150404808059149271080) (lf 7852204069) (lf 7852204069)) (node (lf 14295916693) (lf 860280997248581652) (lf 14295916693) (lf 14295916693)) (node (lf 115457138689183988937637950) (lf 846758101591228436) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12684861595) (lf 702640709794234384) (lf 12684861595) (lf 12684861595)) (node (lf 138001394393259) (lf 8265096202707324796972) (lf 138001394393259) (lf 138001394393259)) (node (lf 106994141370981130044981282) (lf 945863680263340100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 1062957271447273508) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3162467) (lf 111062620389426) (lf 1006706695)) (node (lf 57727112241161) (lf 1116985074618007576) (lf 57727112241161) (lf 57727112241161)) (node (lf 15637995657) (lf 138546787221568) (lf 15637995657) (lf 15637995657)) (node (lf 68726792233005) (lf 8707745983091911983112) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95118293049477) (lf 13087146008) (lf 1062957271984472132) (lf 95118293049477)) (node (lf 4362461229) (lf 7600896313666168111132) (lf 4362461229) (lf 4362461229)) (node (lf 44535523155985) (lf 1008922872280514644) (lf 44535523155985) (lf 44535523155985)) (node (lf 113643749955258445950943288) (lf 127552744914956) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1677910035) (lf 123156241842240) (lf 1677910035) (lf 1677910035)) (node (lf 93696104730989123407757334) (lf 1116985074618302504) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696389844703002650) (lf 107758515421220) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8658067577) (lf 936830094138802196) (lf 8658067577) (lf 8658067577))) (node (node (lf 778267) (lf 819734300642885648) (lf 778267) (lf 778267)) (node (lf 8389140541) (lf 117653516058670) (lf 8389140541) (lf 8389140541)) (node (lf 1876069) (lf 945866978798223434) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 950308) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13745036271621) (lf 3482023) (lf 107764488110136) (lf 13745036271621)) (node (lf 127555698237606) (lf 100063074762776) (lf 127555698237606) (lf 127555698237606)) (node (lf 99739700883462732043010058) (lf 1117015860944044096) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211023) (lf 666609718449569804) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187857) (lf 107213658374184) (lf 13556940874) (lf 1187857)) (node (lf 7583637521) (lf 963856087936237596) (lf 7583637521) (lf 7583637521)) (node (lf 15101206673) (lf 860280996443275272) (lf 15101206673) (lf 15101206673)) (node (lf 16980599027) (lf 81371645378580) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345598996) (lf 138551552344140) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3825655849) (lf 954857684640055340) (lf 3825655849) (lf 3825655849)) (node (lf 16980385949) (lf 12818743332) (lf 16980385949) (lf 16980385949)) (node (lf 3195139) (lf 846770192460890148) (lf 3195139) (lf 3195139))) (node (node (lf 1564815) (lf 837748703044780048) (lf 1564815) (lf 1564815)) (node (lf 1135011022429847708) (lf 1008919572671741998) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7047274567) (lf 15571083368) (lf 7047274567) (lf 7047274567)) (node (lf 3227973) (lf 8560172046994641551398) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 103365502009386) (lf 1204359)) (node (lf 352291) (lf 9298086833846011674640) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 1116992771199598646) (lf 1613893) (lf 1613893)) (node (lf 136904835915945) (lf 8707529810309797806088) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9597722763) (lf 3383707) (lf 7674728343549600366652) (lf 9597722763)) (node (lf 3020251149) (lf 963886874261880856) (lf 3020251149) (lf 3020251149)) (node (lf 44535388872717) (lf 1008926169741606988) (lf 44535388872717) (lf 44535388872717)) (node (lf 16309182643) (lf 97865930522636) (lf 16309182643) (lf 16309182643))) (node (node (lf 936836693155233928) (lf 94568939651116) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3825623061) (lf 819747494782418984) (lf 3825623061) (lf 3825623061)) (node (lf 8043744303020015894674) (lf 882782499154460684) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17249050861) (lf 8560090972305744085012) (lf 17249050861) (lf 17249050861))) (node (node (lf 33537050976269) (lf 136352529055856) (lf 33537050976269) (lf 33537050976269)) (node (lf 16644513974) (lf 1008900880973955116) (lf 16644513974) (lf 16644513974)) (node (lf 12987084341976450596896) (lf 936853738202202168) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3490073) (lf 1062950674377408548) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 7674674294856513683506) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 774704900767711256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430101703) (lf 102262098198586) (lf 14430101703) (lf 14430101703)) (node (lf 16040943819) (lf 801715508247674888) (lf 16040943819) (lf 16040943819))) (node (node (lf 80999653353768227677749252) (lf 1008895936393117712) (lf 8560199085085080240196) (lf 80999653353768227677749252)) (node (lf 130304812884109) (lf 774704905331245084) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967695) (lf 8265123242996786741326) (lf 131405666967695) (lf 131405666967695)) (node (lf 16712130791) (lf 8707745985290935238668) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190542357) (lf 107214866874426) (lf 46731190542357) (lf 46731190542357)) (node (lf 7852236821) (lf 92364077531176) (lf 7852236821) (lf 7852236821)) (node (lf 1761367) (lf 909832138022010900) (lf 1761367) (lf 1761367)) (node (lf 2105567) (lf 8560172037099036901396) (lf 2105567) (lf 2105567))) (node (node (lf 10805813389) (lf 9150287701274697891856) (lf 10805813389) (lf 10805813389)) (node (lf 9224227824150619963546) (lf 981879284283686956) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876163) (lf 1044942872669356095) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 936859778536783908) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 115460666966066) (lf 4765048839)) (node (lf 31338833158153) (lf 954857684640038936) (lf 31338833158153) (lf 31338833158153)) (node (lf 15638077577) (lf 113257214492736) (lf 15638077577) (lf 15638077577)) (node (lf 110016824881924623630434348) (lf 127552476479496) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 774704907479523466) (lf 89620667023388) (lf 114362497499206) (lf 774704907479523466)) (node (lf 3154452497) (lf 9297996768450533867548) (lf 3154452497) (lf 3154452497)) (node (lf 62128917192781) (lf 981902374027870294) (lf 62128917192781) (lf 62128917192781)) (node (lf 13872528070710125199416) (lf 1062926485658894348) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5838921751) (lf 7516741696) (lf 5838921751) (lf 5838921751)) (node (lf 101717107859607) (lf 954855487496159272) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569883) (lf 111057050353700) (lf 14698569883) (lf 14698569883)) (node (lf 8658034801) (lf 9933062164) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 954842291477266448) (lf 1319067) (lf 1319067)) (node (lf 4094009373) (lf 136347495432238) (lf 4094009373) (lf 4094009373)) (node (lf 7047258149) (lf 1062960575552520266) (lf 7047258149) (lf 7047258149)) (node (lf 3440955) (lf 6936777503711955402790) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740061028098951421958) (lf 3375481) (lf 108863999754296) (lf 9740061028098951421958)) (node (lf 1400875) (lf 113254932676632) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 954876376337989708) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 828739301008506892) (lf 16040911055) (lf 16040911055))) (node (node (lf 44531361882121) (lf 107213658521640) (lf 127557308317776) (lf 44531361882121)) (node (lf 11216124835160998084624) (lf 8043708243428550230044) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 63227757764691) (lf 909832137216704520) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846315739) (lf 91269397528596) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 1117005970372755534) (lf 1269787) (lf 1269787)) (node (lf 66524816023607) (lf 1116987273641312300) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553499271324) (lf 860285396771553322) (lf 138553499271324) (lf 138553499271324)) (node (lf 3293443) (lf 1062942977795899428) (lf 3293443) (lf 3293443))) (node (node (lf 2214830105) (lf 963849490866372624) (lf 2214830105) (lf 2214830105)) (node (lf 516151) (lf 981901273039798318) (lf 516151) (lf 516151)) (node (lf 16040927463) (lf 950367) (lf 16040927463) (lf 16040927463)) (node (lf 3162439) (lf 8707755006783841157158) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335435) (lf 3162451) (lf 7674728333653995716650) (lf 1335435)) (node (lf 1466531) (lf 9298113855443775946768) (lf 1466531) (lf 1466531)) (node (lf 11953940561512599404548) (lf 8265069186607118663734) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638241449) (lf 828737101985251336) (lf 15638241449) (lf 15638241449))) (node (node (lf 11476787339) (lf 756694357259911184) (lf 111063291478076) (lf 11476787339)) (node (lf 4094009381) (lf 123152819290136) (lf 4094009381) (lf 4094009381)) (node (lf 12249124497688531337228) (lf 136347495825484) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8121131109) (lf 7305739392490930634764) (lf 8121131109) (lf 8121131109))) (node (node (lf 5570453523) (lf 119857706909742) (lf 5570453523) (lf 5570453523)) (node (lf 7852236851) (lf 963862685005758504) (lf 7852236851) (lf 7852236851)) (node (lf 1744981) (lf 9396019212) (lf 1744981) (lf 1744981)) (node (lf 1153060609606910140) (lf 7674674278363839266836) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10478020867438799962124) (lf 756683904919994384) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 33539064487979) (lf 927836086473424940) (lf 33539064487979) (lf 33539064487979)) (node (lf 17248821409) (lf 1062950674377728056) (lf 17248821409) (lf 17248821409)) (node (lf 3440925) (lf 936852081955274788) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 103366038880306) (lf 9463472261)) (node (lf 31338833174565) (lf 85769423388696) (lf 31338833174565) (lf 31338833174565)) (node (lf 14430036103) (lf 981886980865081402) (lf 14430036103) (lf 14430036103)) (node (lf 15772246187) (lf 101164197019656) (lf 15772246187) (lf 15772246187))) (node (node (lf 81000834017453136196747268) (lf 10939121688) (lf 8707800059272789360708) (lf 81000834017453136196747268)) (node (lf 1062952877763674252) (lf 954848888547033116) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8781650092566125297862) (lf 1008919573745631310) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880247) (lf 111060070252556) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108525670533) (lf 5100822592) (lf 117108525670533) (lf 117108525670533)) (node (lf 11363716797751540088852) (lf 981877083783823400) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 135804116164807) (lf 9932890132) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056415) (lf 108861583835156) (lf 2056415) (lf 2056415))) (node (node (lf 12684861589) (lf 756683906530738192) (lf 12684861589) (lf 12684861589)) (node (lf 35738222026797) (lf 100059853537326) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892547) (lf 107764958265412) (lf 1892547) (lf 1892547)) (node (lf 3326247) (lf 111058459639844) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355786375) (lf 3342697) (lf 1044932977870307378) (lf 13355786375)) (node (lf 7046897705) (lf 4295344152) (lf 7046897705) (lf 7046897705)) (node (lf 127557309087880) (lf 1008922871206674496) (lf 127557309087880) (lf 127557309087880)) (node (lf 139104127590573) (lf 1062924286635638792) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3154255887) (lf 107212853313564) (lf 13288505414) (lf 3154255887)) (node (lf 7583686673) (lf 963856087936139292) (lf 7583686673) (lf 7583686673)) (node (lf 12396716473473078771788) (lf 1117010363386036310) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1153058410315186360) (lf 846758097832935444) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429642887) (lf 138549404860480) (lf 14429642887) (lf 14429642887)) (node (lf 135801968320663) (lf 8265123222106065813544) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101288661) (lf 115455096930340) (lf 15101288661) (lf 15101288661)) (node (lf 8657969217) (lf 828753594659684388) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826977) (lf 79172353769488) (lf 1826977) (lf 1826977)) (node (lf 95509714830349899919622172) (lf 117653516156974) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7852564549) (lf 1062972121565462608) (lf 7852564549) (lf 7852564549)) (node (lf 3375425) (lf 8560118003799113007142) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11342520455) (lf 3473785) (lf 7748569360841078079544) (lf 11342520455)) (node (lf 90068884532266470469812234) (lf 7516717080) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1053962173398212802) (lf 1117005965339246668) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584194641) (lf 9395535884) (lf 7584194641) (lf 7584194641))) (node (node (lf 82209907356971112272592904) (lf 92369916395560) (lf 1044949470544724048) (lf 82209907356971112272592904)) (node (lf 7718002739) (lf 8265105201110486532124) (lf 7718002739) (lf 7718002739)) (node (lf 102158438020455122562727954) (lf 12818907144) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846119099) (lf 6936741465019331723284) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 116561319690324) (lf 6107389979) (lf 6107389979)) (node (lf 4362543129) (lf 819749697698054188) (lf 4362543129) (lf 4362543129)) (node (lf 794719) (lf 1062942977796333610) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 882803388063301668) (lf 3211529) (lf 3211529))) (node (node (lf 2214797329) (lf 1116971880478670864) (lf 2214797329) (lf 2214797329)) (node (lf 4362575929) (lf 1008923970718318638) (lf 4362575929) (lf 4362575929)) (node (lf 16040911047) (lf 5460866824533992112136) (lf 16040911047) (lf 16040911047)) (node (lf 3293511) (lf 114360350015526) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p31999 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c00e908f0b9e17a47c9908d04b618ac81d87ad0f621db43b9884f0f120aac84085ab2112103434385af0bde111483b45ab8b6e16d4296915e855700ac24c80f70175088e11182ab20de17a47c9908d22b21f0411182ab20de17a48468f9322b2423c8ad8687211216b42d5808b003a173c2db85b5084a114c28d90810a9a122c33d847322561952155d08f22b61a1c84485ad0b56088c00e85cf0b6e16d48a9907b014e02748b08553202a3a9428e9163006e14dc8c49081092e0aac20d908d0fde19ec3b988650ca9462684786872112154c2d685a90b9e16dc2d9847f094212b483b8421085e460689a87eaa2a7423c111800d23023a948a9848f0912423484081091f26462419a9064a313070415b80daa2a7088c8c08ea501364054847915b0d0e42242d685ab011600742e785b70b6a454c3f587f30eda1de440187b308e6153428d852f1e4200ec8b28f92a303105c3058491055617aa8adc22322b642342f4906f2326462480a809b014e46028c4c5cf22b642348c48f9322ca1ecc3bc87f30bd241bc2038223003a423c8cb907b2333458421051978b9e456c84691891f2645943d6876d109e464c2f4906f080e084c244862d210216bc2f7844d20ed45862db85b50a3e14848b051958e3a199a8c9d15b211a17a48378f932312088c84785cf22a61fcc3bc87b305563a9404d901522cb0954149903a8557173c84782230bd241bc8a987f30ef21ecc7c99189003a16e42da9193202a095481d82ab064641948b29038a3271fcc3bc87b31f2617a483780150b7216c48aa823b048608d47ee515ba2b63e4a8a9c4070836147c8a9515b8c86088c30585cf042645642f5915b081618a42298449210241dc245867b0bde19542d7916f90c22214427515b8c16190c2f5822322b21f0683d809d1d4a00d48ad87c10eda1eb48b7515b844641ec05390150c564564109808b04fe0e748ad519188a642028c5c40b0c5216ba111d08f0446462c7c9518f8d0e1a2484481312071463612a8f92a31716e42db833906463c8481c8041024a009a8c0cea5092241ea8bcc7b30ef21fcc203908f0b9e049c8448521084144a614590148447088c8bc90650b7216cc6cc8d9d1f2600d47529129202a0ac48c0828ca253088c7c9805d1fba090c8c4908d042a017c83b85ef009a0b0c894913ca31317a47c9803d20dd45e684783351f25088e8bc82231f25460602d8059001646041d681f2a30f107c32c91858fde460e43a8864a30306d408380d0844701747ee8215002e423c2e785b90b6a090c11183350646419481c830f074e0a4c80a51799f26013402f90770f5a1db43db805d1fba08542f78243045245e48bfc2c3202945e602f90770bde1eb43b6804d0f661de43f987f70812173c2dc85b3051645e484685e9056a41bc7528433083e1284248917da28641ea8bcc05d1fba090c2e79178a2f70c3481c51798f5e1dc442c805f20ee17bc8bbc67d0c1d45d612a903aa2e7128425690770bde015421951718aa642228b7c5e72116173c2dc85b1207608ec12d82431c7e3f7402e8234a2db3e4c1578035211e084c2e785b90b6a101c24d916b067240e47908335024a0c3c832839d074e4054048862b04fe1f043b687eb10c2108c3528658a2d73e4c8b4c323211d459e362816106c945961d3830ea2c70a6c7c95161a112457e2a9851aa2bb200c44287eaa2b716d400f801d211e3e4c191830f2071456614e82af202a026c75251578cfa19528aac037042e0a6c2f18222a2a7101c8a88f21003a003420f80371d4a06f40a151518bbe00ec2938422a29f17242da8428a29b1b140b08546a29707f40ea85950f4a225c42051498672423a8a3c1550d5e05cc36a814b8f2e212c44041458296003c0a245a18b0e16828a1c4132285196e2fe826706ae019411b46578cb6169432b5145a27e05028a1c63f014e120a8a0c6fd076544fe091812103e544f614c8822a27744940f951398b1a130a3dfc77b0f7d1ffe41f87fea26f221440151358eda1fda002c005000217c411451338fee221442b5131910a1f02411c005000618ac13e47758eea208a897c5ef086544b63b888588ff31dc43fc512b9006221443051298f8608a23dcc8870f711f0e3dc88870f85449e44287b68f1f21bc3c7466b82b6057c01346678cd616cc333512582ba0564013512380d208da60bc125061901ee03d8081004d2cbe60b838106da0df45974c17a246305c1b78b44a2470dcc1c28b2894e329c4891838706e629aa891ca71182e0dc45404a7187020db41bf8a709d230a8c15082931d2144867e682a91cfd447e340867f2121447688e907d093641aa88ec493092241ca81ec351072d40ee1098222a06f086c2de830304713e2e7c5903b20690c4e81b903d06260c9c7c2503da07a0c547cf503ba23a3e9418a90409f1740ec1958313064e3e2a88ec319065e3df288dc8a512b222bc16f891c914b229449182db117540d681a903ba0760c7c19a8f7aa0773e6418d903a93a30b7417889d0a06b3e3481a832320d142b633f8681215923461bf838111a140de81b8f910636418a452c2dd05e2229288cc06100ca07ca4f0c2dd05e2278288bc047085144560228148a227444c88a802b005e398288ad1131c1a00d46ff5113805a00cc01c8e00a223172c2e4807f010a009a887c2090805) (ReplayFast.packedGroup 6 0xfd441350b3882642ca3b9c4090ee5453e023914ea2830fec8a044c78b1a131a143c21d050d0a2e10e828a8513087414451e38826445a8f0c40f0851121e20984868903104c240447f882611fa60bc21f182d13062c684c0897f163425f44c58b1a13121b1c3fd06c50d9e1fe836686d30ff41b44515882a14521dcc3fb07710ece1fd83b287630fec1d84237843608da119c21b046508e610d8238851b08741464309843e0c22186c21f0619147620a851c8a2f105428b4231843608c22a5c58b0a9515262c585488a8f162c2a3436187fa0d821b2c3fd06c90c4610f83108617087c185430f843e0c3a147c21d051d110e20884428907104c24144858826121228dc4150a35150e2c585428a8b162c2a2455d8b1215728e7c411239d45362c5914c8f6f087c3db516787fa459a32dc21b0cb5477e01f8088a3bb05bc8edc8450f2b21f43ca51d9824e05223d3c7a703a9475e01d84209067212c41947cf90fa1f3a8eac185038521ce3f98872a3a717a421451d180ba01a422e51cf80d2181c22151cda24646f2210c4070841472e2df801b0469430e2bf87610b29280e26b8a029ea33d4429285211e693d467a885272185146620a8518a3933fb42938ef6a38f07ec1e0817b033947163ac91bd238707f4426819d0f471fa43d151c18dea0eca2ccc57f0b3146fe422887b90fa21ea8dec57f03fa16525c4c5fd0c45146634b851895ab1054207853495732e245738ad5077e2ae28ddc58b0d8210f42a44519826214628dcc45d08c212b42214c31882618fc2e64b8998622e6c1e08b88876b0fec1da51b7824e146a8dac013003602228d9c05d046d46c630286010e953b2e16f8bd698630f1c1e88c309d871bd41da4ebb882a14623dfc85d0f0320fc3c0468b9d763b0c2518eca8be7086c2fe8232869317cc34583490b5e08ac3df8854876f0fec1db51af87f61bd41db51ad8e9e1a7438551ab8416033408a51a98baa184220ec4070839469e2ea8420a34b03e407e8e0284ff085c04a827ea347176c21147f3907e1fca764c6071d91468609d819c8987161c27680e70985467e3aa8402a33b101c24a85db083d466e89887aca3331bbc3b1874aa32f10442c6858b0885464e36c86db0e95046604a827c822704640ed8112a31f0b6417689d2a317039c0885189a31217842ee90cea3133ebc2ec8fb0a17f462485f85df220146262ec85db218145ee098851c869b0fdc1a651798b521fb28b9c031083d45c60139125060a0d928b7d0bb09363b128b6c09d0901458e2c5866b004e06040f94a0389ba134450147c7912e1f1a8a9c57f0b2e066c891c84321cf22343ce46ef8de21bbc2e640db8c6e19e206bc0d7001a036a11ac21b046942ce04e84829d93086c8914ebd9d7a42fc8a990b29d7b3af4248848f1d913af6873849b1d79458631d848308fe007c37b85cca2b305f42a851538926123c7585149813a1212895c5e5225318cc33248658fca2126425884890b3011489f8026904f1bb40bf83a2900716241fd86ff0e951ede34b813106191dfe2d7916f0cb11dce2fa805708691dc6120876da0761b9e03986898f5e16a6443877e88e701140a042238446422c2f3906f0bca42348b68ea51f26423c19c833506463c848329039055b04943bd42238b9e16e42da908f044638fc2d482ad20f6102c7c9821304b611cc7ee85f100a61a2483786e70eda1edc115834306720c8c7908c1720711a262f4908d0d1217a48468f930b7216cc148829d22b244a2344c2231c7e11cc7ee80530be23e4c12d82130b520ab483d908f0b9e16e42da903b0f5a1db43db884f0456462c1a18689231e45ea239c2231c7e3e4c12d85a9055a41ec2e787710bd2423431482a320761ec43b9886508e61f0633e865288e7088c71f8f9304b616a42e787710bd24234151903b0f621dcc43287890f5a1db440182ad20f618a4847860b0b7216c4381870520ca11cc7528047038209d433e86550f82122c2bd82352102005427780d288e71c0c314840b0126124c3e08473017e15340ca85788fef13bc2d047c18a6645247904771844638fc7c9825b211e16e42da906f0ee20ce419a83231e42419481c8125061e0e9c80a91551d4a1dee0228779837605023b8c2231c7e41bc2d482ad20f6102c84785cf0f661de43f9841f0842124428f85271d4a3c8402281bd22f2050a373c7eb10ae108435086108dc7182c22e45ab8dce1ccc37145a9805e3e4a156c5ab0b6e16cc156840d0f810ab62d582231c7e423c2e785b70b6644ac83785e91f26423412d848322a63a9402382ad0f5a1ed43b6877b104e1fdc2d4917321010ab681d8291055a0ce406c906503763c822d4c67b0b6e16cc2d584850a9a423c2e785b90f5e1ec43b8877310b2219430786130b4e16a42f785f120ee3f7403480270236154c84484ff0a4a1a6c7908653037a0a4406c51538942096c157903b0f5a1ebc3b687710fee20648b990810932454a8afd1830f61456e41688970f2144ae84785ab044638fc89587eb0eda1fdc20b860b0b6e16cc241917308c1454e07b867b09c544ae2e785b70b66108429087c1a2e212122d5c2231c7e423c2e7801d013a3a9401585ab20de101c8cc82231c7e0274752802b014e40548b185cf0fe61de43d98f930b5b096c81d45ab844638fc04e8ea50056029c80a9163042e)) (q (ReplayFast.packedGroup 6 0x152242cc09b043a21628f7d1ef23c94b1e1bd92c6869f0dec0a986b1069d4b5e15482a31d014b5615482a31ced4b4e75382a11f2d4b467e882a11da9448689082a305423b42967c1610a954b363749164a597080c0b952c98d5e1b42963c153257d04ae097812b03e54b160aa92bea58343b47688491218d2a96960864d15494b0e2808542a583193c3258a8aa57f1d64916c203245930fe37586e9187d4af6005801501b14aee10083cf0eaa0dfc20152b9a57228c42658a14a57313642678cc0a56f0fec0c281f2a56b06141db5253a06e494a956d2ad19cd4a4e224844704e1055e0ab9292a5674a647c552b18c6a0a2a927c3e5249d4ab664f84cb198928269568a311466135c50452af830a3b0a956d2ad09b2137464f52ad99ce136c64e515982fa46823cec5010a8d03ce2bf815522b21662078c17b07ea07e4079819901e203d43ce879502d503ce3cf879b0f2a1ddc079816aa557014c115519ba33640ea146c63d05194aa60e5816aa54f04d40fb819ca54b1ba438652a38f2e1f42905d20b03454a863ec819ca53f204c423529d85f60e8a94dc20325294a660928308a52f05842a45295a3ca45868b0870aa2cb1d4c8b252938d660d32948c017028146e68dc8198a51f062c0f9528da40e067a3ecc7a10fb148260bd86eb2412067a945c7950f394a26280914ca50f1e343fa5285a25a1fb2941c06d044a182c139528180fa009a93fc04723a549f637e8283076d49161fd9244a4f701048a98026a4f310dc25f5277a1563cac2939098a4eb454c044527383c6045a3fbc20f0eca1fda938c43b0981476e0fe813723b646f2937c125028d49b60718114a4d7083c3b285a0a4bb0a0492e5269886e1162933c137033549960cf92638f421f92930c1db0b41497e41688410b3149761808026a4b706040c1807aa4b303248b1523584ee05ec91a525780da05ca92ac1810306009a91ac3cb2469494e1ad830ca4a320e4408524f830a46ba926c59923b7476c0ba524b8f1a21a2924c6bd0e95491e23284a78ce6129a922c6f9076a1a46348874aa48744b43d75241806e02fa91fc6fd076d48f60bd83c1033d48ee3c788470b2548e615a80d6a46f1d4c2cc52358dd60e92919c635051148c6386922f90aa1f82916c59923b605ca915c7b50fe948a637684650aa1489e04080cb0225489620191a302e5488e8928366a443021c089521f81c212a290ec6ff0ab9486e15b8112a433032c0628026a42f44941b0521582ae14f2909c04501a5483e37c920ea423039408b520f83120c1c1dc520d8f6e0ee28fbc6490ea205f437484650e1a47dc2a8520b8f3e1e540b747a7a1ce1e9a904c70d240f1e8c449520581ce045a901c28f0579480602e8234a2cb45942cc51ff8bfa08d28fec15502e547ee10685a0a3f3078c08851f78fba22428fac437098147ce21b84c523e31d042a451efa246067a8f6c8650b3147ae04e80d8a3d3067c8918598a373439c3c951b389de469e10785a0a3471e5c3f2519f8382044a2a7c4f50a9d463e2fe91b2a30f1dd43f851738dd2153a8b8c4911f514596386916190aa210a8acc7771081454e02c805b03e5452e00487a4a25f17ec887c5e50c451cbe0ea872e913710dc2a448998dd2212a44bc1310d2e0c3a44ac8550e1d223626480ab0225222e20991b8910f0ff48b848858afe452a43ec407230d0d2610a834890eb07f48a94771805e1dc22cac7590b2921c601891a68853104c21442ef85de463a1f9c3f3233d21be20391a290db101c8b941198c5a0462425c58122b120fe204912e907b104c8b044758bae459213dc21704f509f610b827c8817102c23a442f881210ba21ac40908690d3e1fb834e845708541154229842a08a2238c40b08e10d2e1fb834a85970fe416547e987e6443a201c3f30805107e203841e8837101c20d4423880e108a27ec40d09f910c620484308867102421944fb881a13ea2a8c5810aa1129e2c284a68fcf1fa43f347d38fd21f4a3ccc7e90f31075642581d48f43212c3d04815909620523eec84b10791e5e42587968f6b1f743da478d8fba1e323c1c7dd0f05002641f8008903b20fc40e478b907e1e2a412c83f104921ae437886c902721bc409482b90fa20aa3e5c87d0f9520c643e883090ab22344454839911a20e2414c88d1051202e446880a909f225c4274777912e1dda41bc897106d20b644b882c901f225c40747d5912e1f523e6c8970f99214e4358870903721d440d480790ea201a3edc8750fb51f2643a87c88f1321d43c44819910e20623d5c8850f551dae442876a903f221440f472f91361cba428c8990e5d213e44a872e8b5f21442d747ab909e16ba3d4c8550b5d1e9642985ae83ab1eac0ea479d8f5207523bbc7a503a900263bb80088edf1dbc004476b8ed600222cbc1fd0afe165c421888d0f3a05ec0ce888b0dd61c2c42088970faa0c941d151e7809214cc8f043a387ea0e8a1d2c3f50749153e2c0854e8a77160c29d45398b0614e229ec5830a7912ae2c284aa89531614254446f881611ba236c40b08d913fe20684fea3cb15fc2ca45918afe16422c9c57f0b25474e20791d2a187082486151c187f647028d9c21b2365445e2079116986308746184ec387f63b0a8dbc415236d09fe316827ea2db104c8b6517b8d2e45ea8a4c413229145462039150904f) (ReplayFast.packedGroup 6 0xb441728bd48d1b17bc307431185be0bc452f42199ae20ff418882190be609a468887ab1a4a36c4346803d006233aa346cd6f07fa17f411c8017009a002c2f9823b04d2178c19383150d1a360c678814103764c446894d259a2235841968d3c8f5734441fe85f3047609a499f8d251a92177c1978d5119d634a401881690a4e1eac8bc84209a930cbc6a64d259a2234946d84d37837a034a692c3fd0bfa08e400b8015009a002c2f9823b04ce09a469285df1a6e34bc0778d49065e03d46864d4987f60ff406981bb256534de1978cea9a5f00c4210917900e5349628f81469a330b0415c8635051d34461fe85f304ce366267fc37b071a2dea67dc5bb0cd133de1fd83fd05124cec14342198622086467b85d70baa353267bcdb90bc6359a10cc311043235c2679c5bb0cc133be0df81428c1b44b43064c0f82aa4b2441fc14b02dd1fe617882df179911d631990b2843311d410c47ab80aa01d223ac68d08ea1fe46df44759ac211d46fa45378016005c0a34475807a1a3499f8323065e36046c38d8f0a6e08ec23a87b30f5e1fcc89684210d4246a223ad03b08ea0a449198d768a6f0ff4984421984321a343fc85371ace0c8c6c745379ac21a3499f83fd064600f46c38d91107e08c411d85370f551fe66a683231b09086610c8dfd267e0fec1fe8dcd1b7e1a346a48d91007a1fe42dd883f046208ec29b903b05220a7469b4537847614da41fc7f90b7600f41fd801500ba0a3c6788d7704b614dc14e903a8ff300f41fd83fd046608e411d80150a6e40ec148829d1b111a361fd83fd0bdb0c2c18485bd086b005c11c4219843237aa17fc1c105750bf604880ba843310d46b78db11be20bf417f9341043218ac677930104ca0c546bc421985fa0bfc10c868d0bd90bfe01e82ff19ee0a8c980823b1bb517b61fe85ed047608c41199301002a16ec67d87a98aa612122f6c03d05fe0a8c6ed421985fa00f420382ff043216bc3d487f90f6a17b411d87ab854640ea2f6d33f07fa08c41199301009a00542dd8cf319ee120c250883e85fb00f420382ff0432123c31482fd0f4a1fcc20f42ffa67e0ff42f685ef0472017467942fd87f60ff417f82fd181d10d621a825b1add10d66e28d611b621eac21a886c8f5700bc2f780550f5510d601785ef00aa102421a88710f571fd43f687830f6a44b4039903b05d2183a21ac02f00aa0fec28f84351be2126c29b903b06420c6c148829d1a5e35ec9918d108a6f17bc67f44358bde102410c83fb07fa34649a08dd709223494992809b05220a3c81d86250b76170c3d68239226a1eac00b84350d1a14dc75d8de6a6830fec99ec63f014e0a3a68cc49b091e4cf404d80a71a314cf61fd82870522376e81d8cff8f5e44b48bb47fd89161952188cd710ffa0ff42d8823907f616d400b83111ac237d41918d8a983718ac3d547fd8ffa35c439c83fd0e8a33fc980845504ca1b945388d988ffb1ff46ed845118354c76981931c9a130bc416f8bc898371ce41fe87450dba0e5c39c87450dba0ff46cc933d151a342460d4ddb83ba01b40f781171bb603f495cc9f113aa0b745034d0986ea0dec62647fd9ae21ce41fe87451a124ae49a184510ffa4c143728b2f1b311ff66b892b9268a33fc68492b9268611448f393031a7a015411d83fd1bd637d42f787fd0ba6217c9a086108ffb00b411d83fd0f0601d40b483971b311dd63ba87fca68b35c46e2d33f1b894d0e99f83fd268617cc22f5343a67e0ff422f82670c4229c46cb52b99a124ae29a0c39726794c4607a82a10ed91a26344903aa573114c6ed49a3a62218421bbc9a306ee26926c4c2871aed34de1448d769a134cfc1fd874903de0ff426484c525724784005800d001e012402382390b7616f424183111a12123469b8d5506423622684cd091a260c84686400980121eca99fc3fd2673181c0348238a573132499c81eb07fa1d142968547239e4ae42f982671bea36641978d60a573132439c81dd0b424ce43a286dd08be4c04043826525724cf66cc8df50d9637aa99dc5bb002a08e299cc74903de0ff42628439087608e299bc63322914cd600a80d2a6671eb43d987b1226e1e2c8c184710176135432a53318bce479a997c4ad228510be2f7842ea65b154c8a4532b87f60ff4098869706214ca63198660a64f179c88b532587f64c4a5c0cb9b06ea2e02919c3fb2465455e2e89156a64706ec1f45321812202fa98fc01d028d1e263c487b0a63b0ff41cb531b8c420e5a98cc1bd22294c5e2f49306a62b1c741f6531381360a1a988c6c9072d4c3e2f78055086946a62f791a889fb1a3408f84fca61b049c0a3530b8e721d143705309a6060e52983c04323c14c161fe8392a6071ce43a286dca6030ff497fc05d04614bf61e783f2a5f70fd4375884ea5f31f343ef52f7807a106c915d22b20753c0601e80391e011a56288854a8d231a5434852f58dd61c32979cf1f210e0ce47c852f1816607e40cf52ef8b42076c89c52ed8c6a1982253c0e1094d4bae24d8f3498670f6c61952e98d5e055429e52e78ec61b8294ac75325294b963b386e0a5c7038c0728026a5c305ec37583a2a5bf0f8c8d7453b82aa1abc29d52dd8bc61082904c3cb24114b6e96d826104a63e5296dce4104aa387a395c845108e21ec43586d50e561a0a3e9c599069e1f4c42652d98cd6))) (q (q (ReplayFast.packedGroup 6 0x21b29cdc70527362e729d8cb13275f0b545ba53ad908e21ac34153aba7520e041bf8aa2a75331cc1c38a7ea74f31d434e8c72a74b2d0c5b1838d14994e8e1e78bbca7434e74639539fa73a31cc1678c0aa73b0b9c1698bd6a7370b741e78b7897174e6c1e783bd17154e6e5c183c51739296e5cd837f14b54e669cc8fa7092639e29ccc49b091e39ea9cbc495093239e296bc5b50b6616c496b8351086b10d4186538da71a2e1a9cacaaf05ba2ac29c9c1d703c6043a9c8c4eb0cf143ce86790f309223b5a9c7c12906194e361de8b98a71700c4943c053250e34b4039538982124e1e01f80d4a70b082c0e15383895e42ca9c0c5a722ad4dfe2f8860f10ae217489387f3000a107a6f8cdf1083d4df6105810ea5af1cf41d983b501460a2a6e2c48b1b894936101924c81e7080c07948878b92221a43ec5db10f9383e3a78e0e9ae3123c6b84deb8ba237aa929c06524a54b4696b92d0a5371d4c94d4597878a165a9b1c5f726c5344601a8d1090cf176c43347fd8ba21ff2923c0e1248d48a60bf92288b2b15fc2ca537b8bc64dea9b0c15d26c116b601785ac9af7093c6bd4d51807a354234ac6bd0d294b861e592e0a46f07f491b4871880e21c208cc21702311fa63b087e8a6f700f420f537983ae078c08a5377a6ee0b3c16a88eaa6ef23d4166890aa6eb087c10e937387d60fc40c283b8a6e3011c8f552dba5b6094412f8e26a6df03a426052978d8a4a5a9b6c5f70bf21d2a9b5c6b106994da62cc929f09514d9e00e800f021606dc0695365865a0cc471553638c5e17942e6406380c607ca9b0c22d06cd4d7e12e92da8957038433984aaa0bf417c07e80f91c0d417e72a80f51d89415682a8f1506363ba282ac333063a3e1a826c20b01ca07ca7a1c5f104513c4e789832106724152789cf4f06463c4a788cf1106460c847a14f119e220ce48264f5b9eb6417c19c8f169eb70c8c1908f5aa6bb1a44187458d8b1a039c0f9535b840205ba466c21b0822181c37748cb919623342e6533b83f60814100899ca61315fc2c18cdaa6034c0409d813514f14c0651d813915b94a3e31f80a70ad2121292fc6750b9948f63b186dc8b13162494751a383fa06728cbc1fb247937be3ac820324be14ea6efc2b501a91b8e21586e29ba720b443b4d45899a2d4a696d1270ef9306e31a82b51623026c1454b0f8f062002586c35106150b962eb825505c92c2e10b85d118351f0618683b88ee305bc3a1d1a30805108e2118d648e7f00740a44737803a0502243c0530ee1108e21193011bde45d43d7912d04aa175c21184871a5a45dc6a244878e6e37bc3a1873f0a661b7424380ab057a37bc8ba87b30f1607c412a82a1006a161c2c581df0b121634240847f011600542dd919708b2132427880ef021e021c05b8b1516222c345878b0b160e29043ac81fd02fa0fe407080f28e7f45d43d891830f661e2c15080350bae161c2c4858d090215d42b9847f011606543818625016e03bc07c84f10f82377a211cdef1a8235942eb803526b645d42118dd30e7e1cdc38f933a9ba7161c2c4930888471ecc3f98dd30a66108a9adc0351bde175c8ba87b30fe64d0c6e98422a6b304940a05175806a175c1509174a6af30bc16f8bc4a61306fc2ba52878be2014c12782288b5b175c2d64de38bae40ea6e9c52f2611108e6da8dd31bf2378c29084229a6b4a1c20f4d2d8b1616342f885ef1a5a473c69a5355854235929a9c04923a54d46092830ea69f06540a0443380ae17d4219534d84061d649a5d1e5269346fc36a534782aa080c3a99345a3ba479267dc5b119f54d0e2f491e688471244211534185ba2ff299dc5870b1215ca243c5890b1a029c31f8486a667132c2688a8a952b2a1426b8a94a6570da41cb522fa45e1c2a991c68900f14c461618228a613162c2c481270a2d45ee20a917aa60316242c692cf8c6611fa942c6ff03220eda8fcc2b701ad35c631485db1ae1457e36891bf23c9387610d826e9c1f15fc34d85951bfb46fc3684df1a50a183a6f5c26122ed379e0eb91f89bb7015c1144dd78bfa360a6e6cdcd06460c947064dcd9c1e0ce470e4dc5812618a49994dbf8eea13ea6dcc6350cc936c631984829b2318fc2424d8fa48640ea6c4c3e70581361e04984930175061e2b9857b030e15723fec6290cf61ff26c2c5ef00aa10ca6c1c351046d35ee2f892aa9adf17bc3084d6b8f721dba6b3c3510619357624d841e9ab31b149674d558886017c23047db8fb61ec26a8c035005e38123ddc22905ea1f243dd4d4d808a05246a5c01d01b1351e2a991b69a5320943684d25803a0352686cd61042a362c1908d3c90cf123c3148658904b1f9c441454d8c860aea10acd251af6085468644ff8576035210ad32b07f60ff418492990616046c00e86850b860a3c6a38d4b042a07041f642159ade35746a68d2907f61c0c10a81c107d1085614882b71ad618ac27f84070432085443387a50cb217d42f884951aa2359c2258d5889ff148c41287f309fe45442a6848f229235526a5cd6f1a520cdc6a54d81a24e08a26bdcd251af6177c6a64d7b9a4a35ba6bcc62b0ca935de007801d01a535c621191850ca934966928d3d067237d26a4c01d061134961fd83fd2531344e2e1830a9a230abc81d4cf1a2be1952675c5ef05c91eae03987bf0c1d0b96340860e85a3) (ReplayFast.packedGroup 6 0x4b5c38f8b8a85e7013c16e93c702ea021c4328b73010e187c1388275072e0dac30f80870b6616c439e83510cf2039c2758113022e2c440eb820b07722abc1f49435079a42b2027c175278e021c19d861f009e173c11d80ef05e61e0672b867d1cb10bce017932280a34a5c21b8678809f4f1c0ba80870c3e013c3c0805105e51e0633f86811cb90bce0ba93c7010e21945cb405182ea4f1c043861f04e209d4028836b0eba48b40a98b7a80a30dac04388650c3e16cc2d8873d06a22e5c33c875d01ce13ac08981171622075c10583b915622e0c1f48135078642b4926404f86764f1c0ba80870c3e09d41b5827110ca03bc11d85b30b9e16c439e802f20761ecc3d887810f9201cc179804d009e01441fc86790472039c27583510226045c5cb8b1103ea075c105857f07722ac45c1813502f64a2c0b74743840204d41e6874302e14e3609681f2912b22543f0414b829605ca88ed11d1d4e3a742478ea09ca70eec96b938c9c1350f472984911c1151061e687e8a87f0b745b9543d891e3942a1dcb7305ba2e5aa1cc48f10dd50de2439008a86b08249e683bb07820edc5b45433805e16b402a86e6a86305cc0a586d0a85f05841b34e198b6616c433c4d8190f61b32434cd810f59208e31588230ca9218601e8e189047218443491310f6a208c81d53c785a24f1a6edc5f51bb54f1e4e393c6a75f04b49ea528d83f60f541f94e3790721f8270cd22b26f51e2601a80bd0f1240ea6e6c17d251a4a920bac2cd02e92c4e09a816a960f373470c83211c6d05d60ba8b07275d071636781a1834207140d146cf8d3a1d443cf87a110f622448d6870f0e4e1b3a0e3c039207505d65838b1282e305d40e38170a85b072c0ce4e9986463a62891d2372246068a367c67d0d9d165e3a98596a857151c8e75429813a1302a13c1c107e1509612f82451ed54ea63ad922486ef4ea41c38376a75327ac1b889ac984b30941c3837314dd309661283711545447e9d482e705a6447a9d4d3a9059e0e04605511fa73a0e1c52f5083a23e421433e9082a82b2d54a0a8b60a847019411b542184c2091c7ef4f77949a2d0c1ba8b2c9ce739cc7bb5225840248927dacc4b059e2f927c0c3251db13b8e7da8ee3064a3e02a0dd41b1f5d035604e80d4a83f225c1b44fbd9f5e3a0c2488fbca83b016c2a54f5985ce0b4c7ac541b85323dc2a06cc870c96322a166c2cd05ce0b4c1718b188677503419d5419989631b42658c56a81b16cca06541783220ee2a0ac4cb16990b361668b43059e2c8aa09c0690469504670d82491c4d50368908b11281d4ff69fe8e2485a35034168540f9f9a0a647ba4f779eee0a5c741540d85a60ba417389d29ce70aa414c8e729c573734715434f8eb608041a7540b942628bc2658a069ee73f1414c8f72a8130804a03c403104a1b52a02ca7f0fd22a7aa01c6a102723d5a9eac3a9061d4a1e63682cf180d0b8610186b102a61d6494342d185a227f416789de859b0b841668bd4a50f16644228f4d8f2a1f3c43d8f4ca20300b494350ffa1fe19f48804f4da6d605bc19286d09e973d347a553d385f64daa9cdd0f70cfa43e27acc64d17913d36340867f1eb13d2e7a6867d1e95290609c86a106810cee520833b27364f4c5dd93d51f254f4e30f8b08a7372c4c5ba8bbb27a6088a5bac7350e821b82584c7350e821b9219dca4127362dd419d8b08a8031d3c34e86d086770eec5cc9401177609940368a590eb60dac3a0820108061f8c3ca87cb02e605d40a6815316fe0da417c8139026a0cec5d88ab70d3a15c45de540184d64eea9ffc0f91cfd4fde7e582491ed14ebe9d78b98a7d71d649ecc2030b314ec6275811696eb0dac520939b07762e645848b750c1618745dd8a590eb6080420187e30fca21ec42486d727b247945dc4b75a7362904584827127762e641b583bb0b6616c439e8a59207a19e45ba82db139a039c9d88113022e2c440eb820b07720fa29d8c4c909da4faa584ca4127622e62432c4ef10c929069fb93f1148218749ff8f929483290439a87410dc22c229ffd3e1070e2dda9fec2471ed14fee3c087c4a7f315ac0a253bf808a4efa3ffc153245908a63e182288f7b1ef43ff8772a7ef4fc430f861b07354fd62598678a7e702640d580d8a7e33f3433e8fcaa7df015469752f9971a2c5616e8b6c869f0d3c97c840296132c54584822290cb083c2d985b110c94fb607e8d2ea7d72ee49f4c2012799290652082ed14a92c261c6838f16114f9e8848f5327cb0c9482c53e3837e05129f0ca5505ba294a9efc13527bb47742cc4b07a7ba0b741768b06a7bb2c2416c8b6aa7b7072c0cc53d98d421a745d8856b17794f5e10493cca7ab0e1c52c53d3871e29629e8c7490e8e06ec8a253cf83d2043a432c11701ce19e23f4d0c310ca1fa29e6c761279747b43f453c98f7e01ca9e3cb99278b273416d8b7496ef2e6c16e8b76962b2e6c1768b14a7871b2c88553c18ada13c29dfc1bb02820074068520b826a27260fb920a938f271c16f82dd1391271e5b582f1138d4ef6095851ca7771cd43a086dca7374e6c7e653b9a69216629dbc38714a92ad609c8ab4a76b12bc8a1539b8e7a1cd438f8fa1054e4e6c5de87058e0a3f3a9cdc73d0e6a1c7c7d082a727363f3a9d9cb9d05ba2de2060c6b10da902f60608003017945e6018807322f2)) (q (ReplayFast.packedGroup 6 0x4d441f528383d204528dfc69d252934a61c692bb0d3a34a25c0c20328a246fc5c050ad89e61a625c0c759250501ee03d93e096ef171433c4b718c4209d203dc175290a01ea5b3c17b07864682259c1451e550d2e1018139268901ee4e38735170216f42e1867906962ddc9db8b772876080c9ca90ad28a2210c42a884510f64be403d85712766060e324945880f72ddca1d948d16ce080c0ba9395215a5144422887b138e082c3ab8b810b7a170c33c80e70b9617243a4874116de4fdc5b881610b1a060c0c0807b022e12cc2a45395a92a2dda9b5c4370a854a8e09a82fb02de4a8c9b54b8196ee4e545c08b67291a50ec4e394a18e6a46caa46d0ad05c14f1610181530eae0b8409a8681278a05ba5b3cb6705ba2dea331c62f0cc52236036888ca72b52349ca856d2876080c5bb8757272a42b42cc884510f652349db857116ee1d5c9d9869d25921b4c5b8867d2942442a9cac04f291a5294a4492f90ad64e545bb83f127661a741ed8649215d52965bb94952875528e10d821f06c552863178050a93f18e4588549da37e1b4aa4ac757272a07dc9db9495276604d4027949d07765262028c16100a1527639e8735291552561ed9494a937225c8a6549983ee479442288430f2a439ca16d42d02dd525634e900080a346ec028548da91a2ddc5b7949516e1525e20b845ca92b1d5c9db81390d424b2460788810402080c0fb8833172e4e5429d84f50ac62e525b8cb7105ba2e4aa48c5f70c454a8697083cb02f64a82a46d48d28762dbca4881450ac646dc8a65491a8062ddaa46c9c701de05d411d8b7716de42b4a46916705f25242a49c6d30e4e19f4383549184061d742cc884510f61f2c9db948f82721a8492693dd0da60cfc373c1510dcd52360ba8b6f16ee04e4350948c955f0b74557548d938e0dac11d82030eba03bc0278599249a4f74422815110f61b4c33e86e729123f52373c02f0dce16b25b7cb6f05ba2e42a45c71f291318bc3325487886e140a92fc67724bd521639a87410c421b72a41c37f0ee152067aa867d1ea539be09d80b31cdd51fe846906f09363a923b8c2010ee14f7e09c86a128ad4f460a9820306e24f7a932d2c71ab11dc609a83cd0ee13e16932840299ff10542088542970333fc5c047d382a64f443e98f85018151f60b08369229a4b1e10f84150d2e17328f8c1d923e14a0e3e992c725060302771cee3160d51ee19b8fcea8f30c947c351dd840604dc8ee91bca31b463484553f782aa37bc964852527b94bae41688770da92ad6221845c94af4bac9fb4a37956a295c09d8a36a5d7095497554639dc23b942478eeca6bf0be434c52eb847a401a36bcf5525d639aa369c6d70e461b4a96dc6af0da9140e281854296e74d7c96d49cb96e6272a7b9d4631ee551de3a98590a8eb0f64368c69d0eb21b426fec7590d4237f29e5c209079a4f2aa39c5e908c11b462c88845108621ec42a86d10e4e46b2a1ac549286a150aa38c09f0515328e3508ca2a8db3ffc161902aa4a348a49289246a8c70a8ca36540fa8c6503aa37d207033951b681682931f893d6e3a78f5b0dad51ae1498fc0a8d3132c9b4546787a60e341f953e9871a4fa21a4c34905952df605a8b7ca8cb1f3c1a6546385260a8c8175461879e1fa2a2fc255047a38c244ac74f25760f3c34e8894a8b71b2c87b53b787024eda6fecdfd0b213f0ea2d8fc2a8bb094c7e552958e9e080c800d2950e4e457a7e1cfc3047a4002a2dc25504923d9aa26c8970a694a6e130824704a63daa387c74f0d361c3a748d44d02e139ce7488e729c1f080c707869b0e4e4a6a8f6c761040247b495d54598eb21a7436887270e0d2dce5cb82db16e53d6e7ad870ea8af20fc3685453816a04d4a295455826a0f5c3a7869d28a7193c0d092070e1d448e09a9122a8a31d642cc544f803a005c076523ba47603fa9f2d1dd0b254c8e09a83870eb24c8c9ee51c382c20da20b6c13507b648dc42288430f2a439c0b691a38396468a891c3db2245440609a813915f92ad609a8ab49f0b44049ee4f13a3861662771c26104a63b8c9f28fd29c573c4c7e38ee7064a3e12587c055261e2c3c0394b07960e38aa9e9c9e913de054c9e9544d8e9e1e4c3cb885511021c2439386d08f7b1ef46ed53d182a61d5c96392cb0d024f163cb888101814eb61cd8222809f05d49d6804e854b0a7c1528e7e809f4f440278b99010e4f12a25d15b02e551261ea87e8a7a34f440ba544789a2511610182f2a88715bc333543d872e09ba4e3c2d1138d50d60ad851aa7a34f449d6d3ad05a14f464e393ad810e013a991c1cb10e94b5e0f08368a517054c9b5476f80e616a43b751b982a6394e09a8e529eb7215443c47d384061f4a788c75d0b313bae3ae85909dc73d6c7754e5d9e223b8a729c1f7237205ba027d3c70b6616c433c804f0bd21794275846096fb04d40d04a5394aa294c16e8a5886770cec16982e714bd0cee53f82cf14cd013e19d804f05420a4c1518ed10b662c448174865808a4f421a5c4ed234d0bce3ae93ad0b31013e9e38175010e013c30f827104ea0bcc043886517720dac72987e885e72e64027c04f05ba294c027833b278e05d4043861f04ea0dac138822510ca0bcc1c88e5d04021d7c20187e30f9e1e549458b7d02a60d2c190935aa5174f5c856c4d725f1397639e87350776) (q (ReplayFast.packedGroup 6 0x1774532c0550edb00bc3b6411b816a0a4407780192996116c2078741268a152408980cd0c3e1cd43a487470e7a4db48d9823b04da4cac1cb821f28ce48649f2811b0c7219d431b82bb16060eec6b592ad0fd21d6c5328cd924e62c026b5c67f05ba39647e690dd201240bc876802f0426102402a8ddb012a35aaa66cfc1065a3d22a04c75b2811532e72a90f91f8242042ee848704ce3ffa00cc7350e921d1c39e936d09d619e431c85c7160a02d43a082bd01960314081810b299a0dac53880192995533605a82910476114439a87490e8e1cf49b684eb01b619e431c82bd0216040c2e38b05299a5372a6dcf351e8a3d54a6d8ee8a9bf38947288e5929b63932a6ecf9320f6423483794db8bba5062a6cc06507b13fd602a80531fe9535e2828546a9ab48640988546a7374e6c340867f220d50de72c94371f99534e10481fd040628eaa68d009058640baa67d0c906464112a66c0c501961d243a3874104ce53341cb532b84ce4caaa65d12529960d92a66d467224a0da4a65d38d2431532663a83db15c9531e82c867d20b5531631c828ea98704d4a5054c1892a2182571cac315c552fe81e8270a97b05a47a454bb8416033408754b5803a0c3aa50c75d2931522e636820314fd4f3e0ec93cea8cf03940ae806aa8b30dfc573d4591545006600c8015001608b4892806a958f2b1c573545995020b74534545583ee394c0cc815521ce31a43f0875b295d30269eb8c0914ca2b0c3ad81351eb1339e673940526462b92a29c73d0e6a1c7aa16ca8b05ba2982532ca9f14fa0b745325419891e21829fbd361110d4b6667f92d891a323444ae838711854f9610f85cd060a486256bc3bd079a0f3c56b534583b24d129d8c5f11fe928f610081fb041228f294aca7d03ee2b8a939c1550ee1467e10e82bca2f30f34a5792630345447e2fb860104e12c0ea0c8b0318aa13346244b0389a2135c6204ac7958e0b745814ac396020b7456150af8bb645e27acc1fb079a52bc931819896ef07ec1e68f84960b16fc5bb4ac9960a0b741e683cf15912c161e683cf16090f663a4873d0e8e1cd41ec4ce799ce4f5c63946d198da1b4463a4c0999ce31bc16e8c0896fb1d243a386638132025c0f9464f8c720a2a0abc2fb02ad0f668d8823887af069406c40b580f602d419d42e98b96146a171c1d724e502d60ba83d9016a15c41ec804f0e7a1cd4a4582e307b202d403d82e9059e31cc63086a107ca52ec6178279206102d603d82e9059e0b8c05a8c73223e2b94636813507ae1d64a4c40b5816a15ac1ec40b585c6440403d82e9059e19b4639911f15ca318462583d70d4202d45be89c90f3e1e6c0e887950f9621ec3e3817114821b4c03682930c1609c411282ca87b305d4027866300f60ba416782e31eb231d4639911f274e0f649d8864f0ada4a54636464f98ea0f6463993a718c2383c6368c4b0c9e467c85753b198ea0f64639874f274e2b94a298c4aa5074af411c524fa58e14d2387c9511282132c4a1459582aa52d2174c2e31eb201ec6059283158a1c3c174856f250d0ba65ea838d0402082c2ca87e9108a0efc3ca8bc7249e061431c82e88e1f0b8c5f29283158a302c03d8c0d0c9e2f5410083d328ce1f943f0884910aa1c3c5fd939d0ada4a1a9cec74f23c94a0e1718c0b00f64a0c606939d17aa0f449d8856b250d4ec61c687e8a73b0b8c605807b17f62f543ad838d28594a0e1718c0b00f62f9405a9454a4af132c2c9520783b24a0a800c38d07e53d66168807a97af04d40fb874f0d3a51624e3c0e7010e4ec23e9c6e902fa481a20cc69d0eb24002174c7490e8e0a2c04d80e303e6043c0a6925685c7271ca50807b223e01ec16982e717a62f5c17482e31eb22f3420c87d29eb301ec16982e7297a2aec2b8939c883301ec16982e717ae2f4c101875705d20b8c3368f591792135c78882f3108a20ac43d93f7179e080c350813927ca4934295852903a210642798b0f1ab24da421b8bca8fa72efc3e98bc8a97b01ec17382d317ae2f4c3ab83d728eb04d4a4c47d389ae1f4a9cec07b273a1cd44e391b328e9467e2778087233d52ee31c8288a8eb01ec16982e717a62f6488f82d305ce2f2426b9474a97313445e554b789ae2752a16c3d1026e50b2a5ac1371391262667f8988a9670554357838727bd52c6112839704e54be63578155107f20fc36a52d58d365162969c1f725f1471696a92d28fa7080ca28884510f61d743e950ada3ba072c8e24def8e7a1d048568deea38b04dc8e24f4d82a61ac47a65349a8a21abc9a4434b8ea60d2aa42c8150fc901ee03d948502e952be0fd83cd080552b610d826ca94f4a142ba544184a638ba9d9c381288101ee9d9807b14b14ece9d9807b17754ece1c393b3294e01ec5cc94a90ade2ef2a55c5bd0b8619e2a54c2010eb64bf41e78d290fc246b639388552359529e9db807b17322adc3ad94a5826a0f34a16c1f7285a100aa4ac201079a1dc420181cb0fca1e848d043f3826e08041ea83f3285b1f8c3f287950f4250b2903c19d240e46b2a2cc1530d62515a9d9c07b14b201ec9d98bbaa87707642a353b380f62ee49d993b728b250eaa46d27f08c15166027873d0e6a52243f483bb0e3d50ee03d8b98a76701ec5dc93b700f64eca9f0c36506c6057411a53b397322ef49cac3cf237d4d160f48116a5f3) (ReplayFast.packedGroup 6 0xf8c617817b1ca651540a6914d112e4caaa36d3a720620b0c80553b9a69600644d0911b06d602ac05a861f29ea0aeca368bd527722b12a36c3bb072e00644d0836b016a1d041788abb28da0f8c5e2817b1ca605340aa932b293628baa36c2f1157604d43ab83bb072e07fc1b58bd90d3a1f4c6078f5717a228bc9448144a78b2f243248bd8a69700649a5831093f7274c4d789cf03f61ac44fd534b8032268488d809704ce0dac05580b50522187ca7a92d329a24d2c4fe89b527731d6c639534b81560dac969826b0bee08ec16e867f1362532c09a845109d235dc06d847329b54b4e4e989df135e1d7c639c1350ee2072c7ac49e198e627843578155228f3b2c4fe89b50eb61dc2765c2dd0eae26c496986d498e7274c4ef89af13b21d7c9394aa393be26bc9e289ce812f025c00c80b513422a8c4d54c69945e302e4f089d895470dac551831093bb0b744f849ab93562772551d11b0bee18bc33c85e50c86182c336874104061d645518bcf145e10dc2a4814d1802302c16d8ae512aa47743e18c609817248456287c323ba2fea600c4dd05e528be51782df05b631a25e7c7590406451c35780fd27712a8e10185f70c5e19e415a85e50c161cf4336874115462b044f084370a924a5c2a181e1258e0ee45e789fd13d226d44f786b107821e0a5e7c64305e62b8e16e8ac389ae27c2560c75904061abc9a54aa38c86277ca5b82f2935726ac1788ac2945f2f3c1788c0093bb277451749e193ee0b7451249ab98da0b6c60349a1934226ac63982db181526ae4f08eca93432b045194689954629a416f89ac812f025c00c831080eb1a2403a431193560c444d282dd13412b1e4fe94af13692b0e16f8bd293cf1b5406086af13cd26ae53f89ab05b6299a4fdc3cd0f0527764ee82dd13f52b064f089fe8f871d04a43925e897b152496181e9229213020b2d0bb21f21f0ca794097812e059425e8019266a084404b826704d617dc05a845b086e19e4a55863905760e5c0b094e916fa03b20b2c44702c9219685d90f90f87123c87144bd812e112c0b2d297072d025e13582670c3e0dac00c80b5223653d405a82bb0776006410887350e921d1c39e936d0c1608ec148816508a2111c02380d301162df404b809d029a130433c8625097a2824581933b0f061fa49d486af01fa288a25ed02b28da3ffc86b827d0f86376a0b2c019266a02d415d82110e6a1d243a3873d26da08ec148816508b6110c25c84bd29be2194a6d8ac729e253b407e867f280a27f4a5289b482cb0064a7b80b505760eec88d82110c3e1cd43a487470e7a4db430580ab04760a4426484f10cea497c25b84af10ca537ca6d8ac702ca2b04a7c924f24162b8c5618def15bd53e688082f126012b0609a89b1158226d2a7bc011003e034aa7ac3970e6a1d243a3873d26da1d0410e8639013653142e683032856078499554bd9caa52f484054f3a17643e47e085db10c153c67e08f49067243eaa77d0551e554cd60059334a9db396407e8ce6a9d70bec9504c718e9e31c200cc087003153a63a487470e820da49eac1f3271a4f523ddc0570f7551ce1cb9472a71b1d243a381292719539e10780e709da0452a72c75f0805538e1b294e184ca0da2a6ac0a32989523601e80391e6951ce1ec826e960b17042e38678910f45341cb450b8eb6100a00cc0190c5e447c33c94d50032044c05a80c5244e5384208843b110e09d4138821b207a009ca39925f0a165232443c113018a4d149138741160a09b410d83d9110e4d8a582c61f0e82099c1cb8b052655538607381130c5e130422f861f0cc2116c99b856523c1535600c862f09d6447c33c54c99d5a427ca63c491213135ae16e8bf897cf0b745f34b058cee19d40738d6b00d62c149f24f89a8560d441384ae789223ce2563cae7026a2b1a212c4250ab93bb677683251f1152d692e94b52989522e2448860a8b32b24a644b0588262c14a03c0e7098150163ac875b18d92b0616e82010f061abc5604ac38fd22b0a975c3231e3140be35792eb0a751e0e3ad9406884b14242bd411b81ca01aa00cc0b50032046c3c1873500d20f6410d841123661d0413a836b06ae0d448178113244e1184171939b019a031490c942b05760eec21291e10a16497ca6b91ce8a171cf43a0850b0d3110962128145280a4404a1bcee91eae0c8c78a542b8e7a0ac41da94c4a05f01a410d85ff08221d243a3874109d619e48e786390a8e0af4081810b025648623c1c2710237006420880b50e82187c2258113268a046c10d826700d20f6490c83651ad604c4a15411b816a0a440778019088e339c225826d06d6532c08980cd268a489c30f85ff082208ec3a0932b072e087c6b580db29be046ca6a844282370a4402680170282536c08d802d0f061fd48ce8fab067243226b5c5ff082219d421d93e499cf3f3486385e3286d30262f78dea8033006422f84eb1c3252ac22e840f09921cd48d980b50e921cf43a3827104ea086c8d8836b0b9a18e415d82bd077602ac0668103021621941cb835706a207cc0bb8c091602522c6738c6c96034fc4a408321298d046e039802f005a3ba200cc01908b6103c05a8113018a4d14913861f0e6a46cc3a0811b06d609b4538821b26c24fdc1b2921924be0494a668b030702516208dc0ef047602d4148811b04ce3e4c84690771c7e))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc5e68bd108ca1a8409c84b717953c9605a8f2387ce514a78fc9e7018e0dac2c780ab0e7a2f640c18bd50da2037c1dd83c501fe30bc03681851f124ad20c1c2df03062f2278ec0c7019e0dac39e82f105b64f3449083bb077a2f1c0c292b5076a3e2403f925c917302d45e780c7019e0dac00c831104061f0c88d8097072e339c1f388b9115627c4561912528a2210c40594530c8602ac3a48747035a06dc2b881bd0ad212740f989f513f21194350813913e612de25b8f4e91730dac673911b11723bf61de87e891730f9c06380cf0e921cf43a38f1d11723bf44f74f1d87ce031c06787490e7a1d1c16e89d111463bf60c292b528563e2492e81b722a5339e101875919ce27f450089f10d3a4e74324915f10861c9c42a870699cf4e5425e4bcf86d61f0c00c83110eb202ac5e78c7395c64d2c6738c0184064c8a571c2f105b631cc562443f95c60bc421f4bcf803202ac3e1836b0622080c3ac8bc1a5a62f043b88ac3958627f23b8c2dd158e26d43f281350ee20f343d093da9783080c3ac9451109a1f9c56389e1264626c250fc1390d4a14a24fdc76127951f0e00c89a0812f00644d0809704f70e1c18841a38eb24d2204bc1a30032268430f8097016a0c443e1827b056e18bc330856f141227964f2934b026a3c7476e83351e49279617882db158a0f3409a8f1c84f702d400c80971342068c3e1911b0c3e08ec3a089e529464d8413d80cf018e08349fb9125004e497c1b280ed271909ee18881ff1342182c05a8a0904f64d2c09a89fb145e4a5c227844b1e3d09ee0ff80ab05220bc416d875b158a0f34a5781351eb23c743f18f23039605ec15887951dfa3b740b5862b04f61774017919a93cb0c440ff89a113ca15bc2b68b7d17b21d3c34e90931ca6287c60a4b7d85e20b6ca548c0c93cb0c444d080ab13ca4d2c09a8f21141335dc23949fb8d5e05540b7879711021b5436987570d424e9c2b58c6093cb07fc17882db0eb62f0456286b102a604d47ac93df02fa2fec2af8c048f870c4488d861f0bee182c4d58bcf145e27943178679141219b40ff864318022f3c517875913f607fc4f18c150f86287e358815327be31824f2c60b062226ac5e78a2f0c3e17dc3a08a1f26c205848b389e50cf252ac31c82bb16fa06d41084b7d8e921d1c5be80ed27a9287e4fd8ce705c22b8a4fdc2f105b62f045f284d905c1068e00c89ad03452786a5789af85ba26ba0d1c0191342187c2fb860b0622068c50f89fb0c5e19e4330856f13c22b0621b929693f7287c0d180190622025c2fb860b016a0a4411d89fb18164a5c223843701b653724fdc9a1139e1abc0aa8ac113fa27ec4e94ac18d5e502469483bb28a612f250fc0970346006418889a1016a0a4411d8ac1135528268b389e58cea10dc93241a380320c444d0911b0c3e025c2fb8a091356068c317867909d219842b78d77266a53dc11c936304da113c88880e92851068e00c809713420c4450489ab0c16068c4fe89e513a61ac40a989fb9d9615bc2b689f11402287c3249092834700644d08a091356182c0d181530d62273c69484bd0ade451c4fd4a09939e182c33693c5040627f44f282e10cfe28229e2c20303463d3442291e493ff04c428d49ad935a27fc1c389a4935b0dfc1c089aca773311c27a8c4495c72b8c60a4f1f9e3e03f4708534b95ca4cae16f8abaa05f498c2854bd998ea0b7c5ec4e5385be4f12673c4dd09b2312a560c60b1f262b046059297088e112c21b906f2102280c50985e309962182582c9e50347068c4f44ae385be2efa512c75326d1287e34e86a1143d26e61e783cd137128261798ae30b2927de50493d0939f1d6c3ab89fc914f22e416e88aa887f0b6c5e041a385ba273a0b2c2dd13624c0450081f707b61b3c0d14097812e17dc05a873502ca229c8fd4165887e006405a80971342031c067836b0c160a4411d89ab0eb2081c0b28a2f0d5e1b5444088490b32279e26c84dd17ca276616d8c4a82cb17dc3a089d913c64b64223844b086e19e406d8b0302c9278e4aa82df123527662fb874105e20b6c4908be525b21364223844b086e19e406d81658c5e059221fc019087e0c422cad4b713bd12f64f182dd146910fe00c8735016a025c4d080c7019e099c13585f7052210fc4fe89f10c3e12f44d5856f0ada47ec50091e109d2192433c862f19cd12f6455826b06d6182c336874109ae2b04a2289f70c864b6422594ca887f006439a80b5012e268488d80c7019e09ac1b585f70c161d243a387410b2a47ec4d5861f1582302c25e8679160a18e431792d90cd60aec21f8547036a009c076812a897b1d0433a8437097a478422d4595816a268406380cf0bee182c264844b0b2a26ac453c4e9038219e431c862f05751656100875b0e822b04a28884510f6165494b8c0a8b2b03044f388a725b1025e04b826b06d617dc30580ab003202d439e87350e82446c4d08e530bca0adc15a862f0cf213a42d081f503ae07641db889b062253dc33093630ac215ac8a7845b0856165451786af02aa14f441a879902de05cc09980fd29e116562ca89fd14362894516875b13b116563ab859513ea27dc4fc89d989ea40ba2cac2dd13a226bc4eb89d907821652729c01906224d2c00c89a12236099c1b580ab016a1d041cb93b905be0b6c57281350c3e53d415d83bb28da) (ReplayFast.packedGroup 6 0x26ac856805113e916564d089cf05ba16542b5949513ad165616e89ab0b2a4f5a3c9c9af062204d44d681c51342273c3a083cd0f2615ac4fa86a12966302c0b085611052204443c86d30d02226c34a482993ea20a429484f322991e4e4d783cd026a07144d089cf0cda26ac02889f523b646f48ee86a12966211442181d10396302c415887b21ce499c29486d3005613cc3408b0f1ab24da421b89f280a326bc0e289cf0aca46f442288410f2a203c0b7815518162b0c34a867500a11b3e00c8311038a26844e7834f030626b434e86cf13fa26d4a2c9001026a286c3e98c0f145a4a2460546cf8d3a07144e789af026a0f6c367819d039605bca2b91ad0f2526be4d789b08f871f5491a478393a227b2344c64925e90d3e1a783bb003202d44d08311087e1a243e183e303fe054c1bd8783269604d40b787910f9a4a2c17d93568f871a2400c8311134210fc1a783bb03fe27dc3c18bd88d130064188843f13420d3c1dd80b50d120f8c0e2815306f61e0c4d892a313d91a2621f89cf03061ac41bd8d2917ae26c21a7c0190d122684188843f072e0d3c3e1831106f615ac0a289e48f87025c344801913420c4421f8397069e1f0c60689f78e9e1ac41bd8d2917ae4d2a3e1c1ff02a61ac41bd82f10eae0b7c9a593df0ff21f0c2b58bd88f870dec1ed8e9b01662f221a7c019087e054c4d0837b07ee1cf44e781c50f862b1c4fe89b513be1f8c3ef83cd0f9e0d3c6c9928b27a60b1c3bb82f902ee0ed23e1c019134210fc0e2837b0d62054c4e793df1e9a1f8c4f089b113ea2f5c2b581828f071ac41bd87830c161f0a4f5cdef13e926de5e08e190bca17a427492688f87054c1bd93a9069e01b4a58468994e200644d5801906221f0c3448019087e279c1704689803226ac00c83770d121d6418894d3087e2a8c358815305c23d343f18ac70d023b2a344c0190d1228cc51889eb136e1d744fb443f887e2c124f8c3c3078a2ba24f1c75b18e1277601f80d293ab0f6c3e94771826a45e20b2c27506ae09c207fc1552415025e04b84c901fe006439a816523f626aa267c4cf197d059600c80ff1342025c4d5831102ca1dc405589d5070e03f40ff8ae3269604d40b8879321ce15840cd817d18d5275617882df09b62f22441c6810cfe443224ec9dd13a9025e07f8019012e26ac2b78019012e0c4444180ff135612744d089e30ada31840de940293c70e1c5be449d803202d404b83111342220c0ff80ff1356446c06380cf0e820bc43ab8e5313c62f6434e849d224a15b43fc94b3221628bc5e0889b1c31220e04b801901fe26ac18889ad038226840c18883295227f2441c9a103061a744e7866d095219f48858bc11c3213a48518fc7037a21fe1998f4e89531a74369888310fe1f9c43592bb0d0619244f8409780320c4405a89a102ca1dc41c381ff015619b43a0809715c64d2c5ea813501be3c141dd83e3185e05ec8dc9455033210fc0b0879b101e4a5c44d842b0952315a782c0b5003226840b28771062202ac571934b026a025c5ea8d7708e60e1ca2982b51e0922e688f88b89e0b3c847828f2b0586415481e8ef695c70e1c3ad8ae2812f006404b80ff134205946bb8473266a0c443b889ab05e24d2c84981350eae07fc3a0856b0ff252cc5178161290218bc8dd889b0cf11dc605a8019012e26846bb8473062226b44e780ab25a61dc44fe89b1026a444415b9480a22302d400c8097134205944d680ab139e0c4496987711aee11cc18889b1026a26b4790911101a600fc138903d29dd444609a809b01324b7c4f683c31e55424e04b94729f131fe4792cf2518c1071610081f71361059600c89a102ca02ac18881c5181a1a743a78d7708e60e1c571934b1eb304d47ab41c5870e0bc45ec934b026a0712606cbd905b6303224ec097072e1272792c2db17f53c7678e89f482cb00644d080ab135a060c34e8311139e4b4c3b889fd136205940fb813507b61f4c60789f918164a245eb8b04838b0f6c0e24771a6761dc2791d0811e3f516c87d4f1d943637be16e89d6978318bc3304b8184121662368c209079e4f3234ac9d313e627c492389f8897b487c4f944b785f20bec4f6818507c20ed20c1c4bd140103fe3e18097003202d43a083112236080c07f8e1d096e0e1c34a80cf018e279ca288b81108a210c21f887b10aa4d849fb9125004e0d9c1b2822f296a0c045e7818307ce2f020c1c9e70b1e2f640c186d118e70f146174bcf85e20b6c9e683bd178d1a561c38759015631ca25bc09701fe387400c911b06221f0c05a8741096e033c06389ad19ce0f9c34a936127ee44941b38365045e52d45e0c2bb117318bc405c65f0b991e3e9e683bd13a227ba34ac097093912de00c831104061f0c3ac80ab135a2f0224ec27504de01741ec40ff80320c4410187c32236025c05580b5179e033c06388b913ce51444228843108e21ec42a878f072e3c744f191251e3e12745ea80df01fe01b425b862f0cbe447c13885cd0cf240f41168def004e28bc21b8694896f1f0c00c8311040602d45e788b913ce5144423878f012e446c1cb8f1d108a21ec42188551e463c7a24ec0b5179e025c3e180190622080c45c89e728a2211443d884310aa211c3c7839722363c7478f80cf018e278c892880b05be2f24792864301561d243a381ad036e15c40de8569093a)) (q (ReplayFast.packedGroup 6 0x432a3e9c4891ff91f2e30082348f8f3f142478fb68487090c716424f849e4e2a3ddc0450a5e47623cec00f1a951e4e8ae84708f1f0b6452f478398da0b645e94747966a0f04556474396c20b74590473d8e7a1d0c4ac82d912391d0e17682d512451cf648088ef05ba23da386ce3f1f2609047ee46758cea4524a03470b8ba2176c86247099dd205a47c940db8972036a376d0c72216148488146cf80aa014c7fb46958d2e27fa2cac5db2311154631c86788a5728f4295454ba53e129a295d4d3252914a60958516895f12bc55b83bf15a512f6008801f01b112de2f18860895f0f441e08b86895342ac36590a6822307640f48110893b1044207845a88d351bc38644678f3a15da212c18b084910662fa87ba87bf38645e0434f892241e21a4c3c3104e1f648ac43418c6e12bc23f433f85962b241ed934a867b1d243a38639051e535404f81f2859730341788bd884ef26bc4da41cb840e072a0eaced3092643ba0e8c3c5184d072e05991e883374c04790414b904a500204bcea301ea38f2037c21d057101461ed8a0080334cf415e4009812e006405a805113420c440cd800904ee07fc88d823b0e821d644f39451108a2104415887b106e0e1c170843f0ae2052c5e781d112ae254c6258c610d4204e46fe86d327ba493439386ad0a56072c0a7815100de1754307856910ae31ac3b584690aa107461c381ff13ce2f3ca288841106e2114415875905be1fe45e28bc90d4204e4a5993dd145e14a40a684f30ad2152c5e8843724522f2a0a5c3e713ce15c4381819505221cf41ce8185256a0ed410e82f90606052c79283870eb204e4926806d11720b020a5c38703fe5144422887b0f961d6417887f90d4204e4369833d067e49341ef87db0b5900260cd8019016a0144188911b1342025c14881d105960d2400440df82aa052c9644009981a0d3c34e874f070e07fc2b68563187e2df43858c2f12ae2f544a98c61189631ac447889107ea037c09c858102fe1e543e5887b0fba07540b883410da615440a7815100de16b42348008869326841788bd90d3a1d5c0ff856d0ff2394ca59910b136e28ba165c20d016a1d2439e8747030a0f8495a8281076a070c10e812524f60b045e085e50691074600c8311033607fc4d089ab03a230349d582cb08320d3e1e78c72869352fc13a42cb803202d40288311033626ac4d0809703a230349d583e10d3a1d640ff91e5108a210c43d885528021c9c3838643058107463ac81ff05e213745ec9451108a210c43d8855070e1a74a4994008337014400c819b03a209de2b789aa83a301440cd8019135a0c441a489fd03a23bf44f741d1816a277c1f389a1139e0a4439e866d030a4ad41da827705f2080c2b891e51436211442086a102721e543e5887b0f8e1b4c0b8833f02de175c0e8848705950d2600c849d003202d402889a1135a066c25b87830622273c1018291047619b426b878f13a622b410184d728a2210441b87c7108a21ec41585710ad212a44f5834f0d4204e42958dfd02fe1bb436993dd0b2a17542a881d102a20e7c2338348896f0c444e783e7052208ec39e8185076a127417c84d70953080ca28884510f61f2c2b8948f13d5066e00c80b500a226b44d089cf0622060c34e819b087e12dc1dd83e1095227f44f792bb0dd648ba254c9a103061a744e7866d0f061bac25e87090cfa19fc25444bd8d3a273c4478891112621ec40a87e70da64b2495d86811816274c94b842b086e12f225bc01900a2268418889ad096e26ac0c1869d139e158c34a89fd145a4aec1e786e9245d1a560288019134226b425b89ab0ac60c440c186cf0f060f140c1834f0dd21a744e7849d0c9222543838f5b11221a0440a869509d2428a367c09700a2006405a89a1135a12dc4d58563041a0c440cd843f03061a7488d87490e7a1d1c0c292b505020ed40e1821d0c7215b4180830324f6051c24e848500921924879936304e20d4413a434f869e27e225bcce706210d3e16e89da8337060c4e7873d0d6234a4a0088770f9a12dc9454051812e006418880510d9e1d0c0cd8145269604d43c98c4a8337014400c834f06221d0c36789a10ad64d2c09a8387135650140cd856518d5066e0ff817d237a2114421879521ce05c407a819a8e871b3c00c8311134201441c3875b05b62b143a180f515c51b3e00c831100a2025c1a782f1269604d4367856b028a0b7c1788bc90f2702cc73546cf826a26843ab83871356137492680f518010d3e00c831100a207fc4d0834f012e0e1c3678c0d28b21d3c34e8793269604d43e98c0f18d628bc944814518c239bc62547938e9e0e1c0ff82db158a04d493990010fa628bc5fd928918091b3e18889a1070e07fc178875705be2f649a5869d07b604d460787d3145e2f4494481450ff239bc5e4405180320c444d089cf0d9e26b402889fd136a1e4ca4a8a1a8f2700644d089fd0ad64ecc4d54051803202d41a786cf135a0c440e289a1052208ec4d781350f2601443c1817b102220a44fa85950f3e46822cac6a10f2a1f2c43d816f02e21654520482980320d3c18886cf135a26bc09a823b0f2615aca5089aa902300641a786cf04761e4c0288783135e0c4409a89ad1342273c4f086e78fca1e848e345958dce1b4a028c9af062204d44d680b507c61654028856b096501464d789a1139e) (ReplayFast.packedGroup 6 0x160c2bf84c9173e199c40b84e101de1994a4486331a16035c68f80b115d649e45774d0b8b0215fc2b78569192d205e2e985850b02205c40c91370fda107c001846f19fb19943198dd0881716142c080950c5a102a67cc5850b02160c2bf8cd5086e32da431c0ef09c919462dd86648c27096c33d85850afe137c40c881d10c62174309860f0d3a169c3284ba38b0a15fc2458e4109be2064402486f90de37dc67c85cf0b662e8c6858cfc9a2b10bc6e34d0b8cf6011c6b182550546342c40c881d10c6217430982e50d3a169c3294d0b8b0a15fc26f84e5091603bc6e8809d22924cb406985671bc2158c0de8ccf0a4a34fa67ec5e91be52e8e6b18ba31a3d33e643785e71bd92e8e2c2857f0d0245d407c8e18973f16142c18ba324d22e7a437cdb310de358a676c7fb226a201c3f5846f0006107a437c86f0c1637dc2da85b30b9e00f42f58d6d19da33e42448cfd066a0ce46858d07856e36849968da499fb199c67c8489007a173c2c2857f0e3a33f4077868104aa139440c881d0fda217421086a10c2533f62e7803d1ada16d467e8d1b1b9e035c69285690ae2146a67ec5b319fa0cd468a4cfda29215a406b4cf98d02339a676c49701f2389a674c5850b0238c2437cdf70b6a349c6f685e51ad21fac89b8d1d1a0e33b424a8e41007a21bc67c8cfd0aa637a419c8ce89a3b1fb440c85cf0b0a15fc0188d6d1a86125407e84e09a1734746858dcb1a3535a62e78d69006221b46b6919d1bc935a66838ced007a46726a1cd691bca03f47134d279bee37b469384950b6a173c2c285831afe013402f8dd908361fac89a9137103e10c472084fb1b8637046e58d429bd314bc8db4dd99a4e12542da85211bd21fac89b8d431c8237626f4c49526f6358a6bfce1b1a8601046bf4dd98a3e37846a38dd09b9714bc6a34d7f8c3e02226a1cd27092a16142bf8d431a5645443f688190cfe137a6a1cd27092a19fc6734d279c36173c6b4803d1ada37949bd87eb0fea44dc3da91351bda17946f48dcb1a4e0ce46a14d278b7216dc2c285810082049c013808b08de376404e80a71a4e35fc8aa823b0111372e2c28583009a017c2188dca9adb14847534d699ada35a270dc0ef1d36148470d84951c4e358a70dc0ef0b9e16142bf8e7b1bca386c20f4de5892e12246f24e9b81de173c74d8497092a122473d8de51d4f10848c384fa9bcb16cc75385e51a4637549968de49d4f349c6ec932d1bd113ee2c085830d0e13ea73dc03d1cf635b62f28d6c9d3716142bf84e1190a106a73dc03d1ad139d6083858c9cdf02740134e538136009a437c5810b061484343886f230e13ea720c5850b0218a4236442f8b0a160c2174e31812611ba716c0550861389e2c2857f26f6386e64284e09c33139440d87b099cf16142bf8ce69bfb06f48f54def802e08b4184464d8f5a1932400c801226a1ed4326c8570b5a19343464d9d87fa1aec3a54d91814e3642692c00f1a49366688c82389a97352c19c83231e1d364e3608548851b0ebc1464d4b9dc20c947bf4d458d220c2a694c2b101ad3446349868f0e95322e645869d1911339e9bd8c8509bd0d2617d8348990b206c3f74c758dea0ee2639c7530d4a1bac8b0859098e336746cc81f28d6f1adc35a85cc901719744054c6da112423c290906e98d71b145964c3f8d721b72606c6b9181710dc44d8c0783d21312602c6150c361bba5ecce61064a39d25e8cf811ed92f3e38e9384979745ac81c45138d72152203cc5130ab901de03c800100ed26ee4dd8b23138a0b6c5a14ba59f123c724dfc6030e9526ee4df82f105ba26ea4dfcb1905be26fa5bec23d04a23f7a5a7c3cf0eaa48bc95d4b498c7611fa59dd49b22cd2cb60b09297229a2904a0f4b258e621cec36e4b218ece168258ec5e50b7618c48c986228f57015433e85d104c217bc3d54aa7954e2ab416e8aa8963717a43304b1795522d1c1e58b32961f1d743a98c748f070b64a5c47438f061d0a582cb2505ba2d12574c12924a5180631c86008fb7178c3ed4ae3837a1eea2cac6430b29278e3ac89e2838b07fc0e24ad38eae5012281c6bd0a052b26339921e958f17746884ac38ece46ca551c6c5285d2906303941293ef18dc9c143e587ca4aba4f3c05f28391f7617682dd16350e3e75e89e7092a12642458eae87171f741c589f718990e2e1c5838f14e928c65188a3d947a125424c8e9c947b3a8c24d906c9463421483984971d4d28be245906a93ff124483749f787122a324f5cb9f174a13445d349e793ce123424b90b893cf3adc2448ec093cb3b148718491217527862fb867893b7179433249d785aa2f923e5c05d0f95273e73e84891cf523bea0a88ef09ae35124dbc2d505da2fea4d7c2d517e1255e277811292a7422c1248fdc8f071e0c16a82ed180d1d0e3a18b409203293452282dd148523de5948b1705ba2cb23a3c74716851806300867891df2d2c2688b48917312642458ebe915b17fc9fa48939c325222448c4af1731223e7568fa10536405a43ccc87190a134463b424f8586093a414d29b28be5042413cb1d16760b745ab48259ea23f3a408d3fb00e51fe62ef8fd28fbb291c5a7838d166d09362eb910c84871f741218e271c36093470f42438486096411f8e308487090c72047dda842098c12582571ed51f6e2ed85d51fa11f662eb85dd0bc6))) (q (q (ReplayFast.packedGroup 6 0x2d4c50880711a011a8e437847d088e147c8f181370b0a15fc2c18cb1099215140888a111a0203dc68f447d826e15fc2c281d310de37dc264846108b617ec23e8ca90d461cb66d985210aa63782351c5850afe37dc43781d3026e1324230845b0bf611f4654872d1bee16142bf886f03a604dc264846108b617ec2c18cb108fa32a4351850f15211cb63528cc28d4716142bf8df710de074c09b84c908c2116c2fd8583196211f4654897112e61bec2ae81e10a8e1ae4510447d8afe16142c18cb103924a2428085350ace307c2b2813315f2330c23e8ce70e5911f62c2857f0aca330c4b889730df6160c658856715f204cc9448c1f0a0207248a1855b08fa120c2e186a3001e0c341dc872da9d630ea351c5850afe25cc4b88583196219ac2a386b90d3a330223ec5670287003439b41378b0a15fc4b989710b0632c40e9800310de283c09b85010a6a010463d8503089e36ec63f8495092e37ec23a8d22826f37dc437800303a6283c2c2857f12e625c42c18cb10afa32a46f6844f028604dc2a2854319d207840ec81eb02b6184c2ae847d24f504de2c1857f0b0a32c40e98ca91bee21bc50784c9252e116460f8137010a01045a9918f2392089c5f741438b0a15fc4b989710de61bec66186150e5904de2c1857f0b0a32c44b98971195228ac335815f03d207846fb886f03a6283c2648459252e143428785531522330c34d86a31982185431085cd2846022409b80c318f60e3c31a80a8826f16142bf8a93195237dc2c18af90286327c09b91c91a6234e469988050ee52a460e98df70b0a15fc2b48c9f18f528ae6fb85830afe1614658851314431a846604a0f8b0a15fc4b989710b0632c422480430a064782396c69b1981140e28085032586151439d86c103c219ac2e6847d0ab919de92f84bf098a11dc0f48d930b9912ee0f184bb0ab9074e2bf81d31455167e2a2854303d21d0426241d383a6160c2c0859e89bf2c8435c943a83a7074c26486771bee1ca42c2858103921c9439685470a86076459084df0ada283c6298af7152232ec65e8cb918f20e341ea86492462100a507c72d0cee4daa26fc43709bd1cb633b84c90e6616840ec854523f6469c35c81d3086e16142c081cf03921c946298af7141e31e45488cbb197a0e341ea92f124c6100a0e9c4c90cee000c6fb856b0ade1d948d385a103b228848a6872d0a8e1ae421b85850b02314c6538af71522307465d813706ea074a510c5810b06288464684db19ad19de2c186770b022d7c2cfc4c917da319c2c1858119ae1614657859f191a136c51082ed138e2d625f6c5830b02319c8d38a2105e2335a33bc4c91bee21bc0018b5f0cee301c2c284370b02314c65c82dd17d9301e2c285810e5a301c59085a10a5a1ccc39a845908b6152431181e9010e13146298a0f05e232e2603c56d0b0a16040e781c903b2076c10785490a261d042b584c5197a31e46298cbb15222bdc50783d5071a40bc978472d8b0a160460381d903b608342a485130e8213146538c5319762a4457b81370e59301e59085a10e661cd43b28549180e137a33bc5bd0cee16843998c230a2a10f4a1a4c238cee168439a8b210b7616142c0856b0a5a198461191bb087a07a40b08459098a307430c8c7918a632f45488cb906ea0e643248d9e984716f42dd85850b02160c657851d0872007424284be8cef16142c0858303b2076c8dd8caf087219dc2624c03800637b226fc5850b02137c6534b5f8afe28ae2c08585196e132467c8c030b06335494b8c23192e339426d8a2b01ce13143a086750a920444a6c808716be089c6b94ce999d236bc2938d3a99d314846744cf58b0615fc66c85830afe1324a038a2319db136c6474ce98a4a34c2673c1912439327e2bf858515f2147c5498a29026e36b4698848d0286011468b4c7f9baa12246dd4be79432136c6654ba39926325434d8c8289bf16142c084de973f122c6de4a298a42125c24485271a3634e45718dce8df71bdc37d85cc907f2f9c64f472d871a074e39681c903a61c9441f477581ce131227dc05509f61dd421848638bbe35b2410ca290d36289a40dc0e723551cfe006873e8c2717e435e85cc89cb320434d8c7e89bf32ec34d8cbc88531a6c66140038006218c33d860b10de16142bf84c90c262e8c2728429085e1fec40d84df09322e7c6d944299b56370429684290086117a272c00310c613946d946138006218c6d9861309cb000c33d886f1bee16142bf8ba31bc237448f38d3f0a4a13ec410881909be139419b849901de369c68f81c1190b011c04e80d28c27000c431886f1b66184c24c8b9f9a3e14b488b46138006218c6d9861308923402309cdf70006174c3098d6290c719ec24a8ce71ac520162c2858119d911be2178cf48007000c43791e7016337dc6b183391a7d000e6d98df31bee02c40018dd108de125c68f809d100a18cc9968d07066a357a402c5d30b0a15fc2908d6d09f600a401e803b104234ac40c81bd0d02218c069446f9bee000c6e8863308de00f401b85d30b0a15fc687868109be20643f6841b0a424cb46af446f9bee174c2c2857f08dd000e2e985850afe1224001846f883e2e7c3f64003891216142c0857f000611bc4028b9f8d02206426f4aef806e33a48ae841e902f321420f40b190de02c42448cfc8163182c4378df70b0a) (ReplayFast.packedGroup 6 0x206405c84e10116024c250848121d91c2e1068b21010e161c2b185a10e661ce404184a310de0e2c224844f082215b42b780ef0b1e1c2c45988b9210241bc8458ea50cf600dc40b84e691730834590839a91670e2c0668101018606f40d688b30a5207cc45a839906ae449452b88f8916b41bc84485231e4121be224844f082201f404388b506d62cbca51925510de22dc08080c3227521be20890f9218e122424b90ed1da221bc06191251ce922d62248087116a021c45b80cd02e922de8b78499092a3aca437cd550b7611fa251c20d0b421cd43ba8563164215b404388b708fe21bc066889b041a16842b18b210ada021c041886f07164eb4043838b0e6a1dd445b847f019a47841cd84a2916f16cc28480b2916b0e6c84648b3a81a2e8244dc89b1172438c2498ec4913743e4768848d21d914262dd85b30c45128e7528f93211a4204837907720f6024c31484a30a1121be043817490d3171c2dc866090430ed468c48058b8a16dc3304793a9ce49b42404771a29a3b2239bd29714822a8a396c6bb06c91ca692a81c2832f00cc0cb80be8e4b17746788ac68d4717c43074677a27e01040a346599eaa431c2919102840b080410289a88b8318ac32c45a386e210fa2cfc0f50f5515f626b8baa8a1312243c9937a8a0f135c78844fb8446423c84485210a4a41bc8f38f2089cb17a499444df808e034a25dc091097616942d18229845209f225dd03b08fa1eb42d3913104f912e62eb825b0b5a490c6b7447d90d240ea23cca4d026a2ab2236c139040605ba234c1fd23dd063e0c78736888300fc73743f3870e2f5a0e9c1910dfe0ed20e7c37f0ee104de35c889a81671164983845e80e3270c26d8b60800713246fb886f03a6000c03884410b42076c0598137039e47d209bc0b30006132422085a103ba076c0ec81d30abe469c038886f0afa0fcc45a88b3026e11a43a0925f0a1a151a234c6fb0e9644e435e84770b990fce00181d30abe3e22059c00303a61324220855f234e16142368003099211042d081dd03b2074c2b091fb234e01c44378df70b0a15f423486b90a261b74972836b09be15543a58bc1088e02cc2c28a85190231041f98aea816737dc43781d3039e02ca234c46909ca136c23c446d9956283426d8c768883074c001855f088216142368c5119560b745f5446d8b0a37dc00187670eca11042368479998e1a6c662446d8882000c3b287671bee16142368c5b05ba2fd2236c5850d36316416e8bf288d3285c34d8a148883132403881c98e6a1ccc60541378b7a1704220867680e3000c43785850b0601c409b87350ece1d946598ce319be324c26d86490392289a09bc0030992469c2c18c68816728a45cf8dac80e3000c0e9886f1bee16142c184c9026e02cc34d80710b4215840ed8cb5039e44e2038cdf701661a6c09b800303a621bc2c285830eca32d464a80710986073e236872c8167000c0e985850b0602cc2af8ca48167000c0e9855f03a6000c09b84c910de160c64180b30eca332c66684db0c9228640e4c4c3265237ca059c58318ba073c0e48725234e47ec2b08a1915f633340598a9707aa0e347c241378d92000c0e98df70b06132439a91a70ac2157c5d18be700e31b2434d882109b63382001c0031bee160c2bf807108d237b409b843708f21a8466d4479886e160c2bf8cd917fe188416c8b5a826f13240388df703a604dc234872d097e13043a081e9113633d2234c13700e2074c4378df70b0615fc264847d09f6104421b843b0872261466486fb0a6a12ec2b28567026633746478aff0a0e11dc23c84b90b9a11a434c86b70d3a336a234c57f0b06261454e81330e5215f40e781c90e4a0be409292a1004e30f4020804507f60c0c4458c210d3a0f6c1b8930908d2464c51e45078b0615fc4c281c919ce44e461e874124be4d7c95044fb88fa01c40e985830afe13242cf8cc909f611e49b744fb83a613244378071026e116422d857f0b06167c4c389850a6a141c37b8c8f00822ffc27d84c50e82336434c84db024a4a0451144fb8b0615fc07384fb1445141e020925f097e131423b80e701d6173430c808888fb01c40e9886f0b0615fc264841508fa1a8c4c28cc90a0e497c2a984be88fb105403881d310de160c2bf84c9086e10e44c28cc90a0e497c2e6847722722ffc073847d09f70b7c66c413780e2074c43785830afe1324207813709f6201421b843b130a33242848507084e009c92f847901d244e2402c40f0b0615fc351852d19911a8e286850112f619da27dc137000637dc2c285830d4637b42238d011bc213ec6e346a388aa37b209bc1371bee21bc0e9807108da103c00184c91bda111c25f940709821d0423e81e91136160c2bf8ced19b111f62c1857f116e288c21b850d0ced04de6fb886f23ce04da236c51f23c201242a981379a7e14946f0407183a6000c43785850b0615fc2648cb112e225cc09b847d141e300c236911700e111b623e8c03088e16142bf886f0006074c2c18cb112e225cc09b86a30b021bec402850d0b9a18946e38d011ba2015421887fb100e11b4205848b1afa18d46f948058aba078440285448d4711f42c2857f12e625c42c18cb103a6000c43786a31952283e2138503100b111c6f647378316009a351c0031bda074c2a986a280e3160c2bf8585196246ec30c81111526)) (q (ReplayFast.packedGroup 6 0x3a3214ec67d0ba21ec43d79183225a183c2d385f122ae3fac24c8e86811b28a42268449089e10ac51587d9053a130c9688861217a3fbc6db8dbb21963ad407c867f011a00d456387890f661ec46e2881d0f92460c27182f505ee195c255948525190a76224844f145628a4226805f082200fc14e80270fb2288c88390f7147b125451e4a23843a42f47f790cb204619fc1618920853b026c04e8a85217a3fbc865902314460a72542c7d9151a2a1481990f10526522a546d0fd1ee650648724a85944628f6151886093b32f944ec8a069457113c7e544c389863b542618a2b1d8d288e24a8a228b47168c1884a2b8986125475a4a29889e295a513c21d014e009a511c48b216d28862248fec942f1aec1b44511a40e4de42884091858602424dbc9b7179a0b646304a158af615dc507c5530a6910962128576941b0acc95849df93be3d8c1248fac93bf095411e8fee85df0bbc12a823d1ff50bbe7dd82491ec90bae1248e8085af0bbc17582d705aa27f2175c9df05d62f524f3d081092a42324ebc0e701c6120a288c411087a10dc2e686bd0a22151c97180270a1a4b3c05449c3a2fe3f72288c411087a056c2a385110b9926a612a8b7c8f0b4284244909e8b4b1e142d246a3a1ee1a8c7ff47ef8582026c15d47ed8fda1fbc89691832702183a3c2c48909223b122d2d0e3092e3afa048c037012202ec3c2878d22621fd413e85a5083d261e84086812115261612f82511f9520060aa944b25d11dc656180888e5f1ae42a3464d8cde511a313c2230c46422a200c6c523850d1e39b8fb0868b154c34a42c9886e13ac3ba422b8dfa0ee2046cac70f621f243d9878b0f5a449c2ee8035055203e433f878901760bd417b8725000e023404782c903f610042d3862704560d141a3872e8b9f1dc48e7459f9b7e4c3a2acc02b0b3d103631d85590909028605084b1090104762ac8b48815b126c822849920a2124c82780ad1e2a11448f385330b9e16cc2da8d4720b2114c228811d0812124c2f7905720ba3e1c71988010d0e096c053864d1616404208ec985081902b608e852d01592616222904a823b047400791e10bce16cc00e898509261034400c80120b1103624c9050823b26a424989c3015b261401984991f0e414482b8213055e103408e8987088a16b4825805510461eb4056876a938725ec82749a9930a170c2da91e1001a1264249898720a220062e8844520963e1c827825b090620042508d84930f41442289058930b38cc24c845320a125ee2a9851a92e70c8c19a83391e1923e647c83210666410247ccf2f06363c6a3e1d209118e190c3cd87c30575231e0bd83cb033d208e12d9432853b0a742ee823d058619fc41148c595ae27c456548b98bca1982459cdf51ac20fec1fe8339064634f494c8d8a8b17162c924486f8b6a198240cc7a90a69205e02a82470bea01cc69692aa8ff31fe454f8a89099a2a4a3fcd33315290e8e39383a2839713640e546898ea21a223eec0530baa34ba3c9cc8b0d4a328a3c3c6951ab11ce64a0893d004d19a646388c5004d19661c0837f1519161e2c391711f6d161e24684971f4d130e2618497093643f2261d0cb093242f21a7c7410f960d9a184c63309090ba62e385b90cd102f605e8e9d1d46122475040bd817a41b4246906a817b125c1a740b981722cdc5e482d9189502e63ee89d7169902de05b85630ada08342d08733010602e467f8739164215bc2c382e902c2481c05e85cb286a0e5c2278e1d02e90ba633384c319fe151c2a4805f05d207cc2c680e3020212041c7830909472e3458a8ba68613199c89040bd8202030c0d6915324b102de2b1856d041a1684399808301722c8405b80bd06120334903430999fe151c2a4869500be0c24174c12f05d24952184c549019a070c1f0844f0612459ca708b2c86134ce4a1e839514e23aa473283251d2506a6434919e817b03342b1820d0b421ccc04180b90e72161c0d492070a8e02f42e58de8817b33fc2a381f3024e4b8a05bc0b70cb215b410680cd0522158c2d08733010602e426180ef032a00d405e87870612481c2a38695094638aa3c3c0cd0e1706fc160430999fe1cdc10f869513ce151c8a6872902b60f8418446598ada15bc1068b21019a0a442b185a10e66020c05c84c319fe03bc0ca88690cb21c2c01a9207022a151c9718695024e38ac25187379a9641241908f3a8e1715bc1068b210ac615b42d087330172020c2618659032a3eac7e08037052203bc251c497094519662e786610b8650d4227808707361cdc597852909ce3e3a294c5e30bae41c205ec5e3231102de05b8195017a173c2b1856d041a168439980830172130c2b786610b8650d42278fab09cf17543fc40b7819a08342b180b701261e4c7dc40b7832a02dc05e44c3a3c211242da9434817b0a44077858f1f823f3424c80bd0f0e1e3440c87f509ce19ec7e584551f5600dc8ce40b78522020c2b680ef032a474c7d58fc1006e125c69a80b68173020c10685a10e6a15b4590856f010e01f405c91d30cce03342708459098616c4a73844289874ca433084c30b763552270c5e50a121982251cd35017902e6041820d0b421ce4399856d0ac62c8407781950b0e163c251844f089221bc38590f9220e431c2ea80b91da204040de85290cb24e6c64340b9806e107c3fa87ed0f1a) (q (ReplayFast.packedGroup 6 0x222497d86b1158625724a4c84321ce2d9a3d3c97311f10fde0a983f70f4e4a9a495c92b132a1d744cb492b8eae1d644c946b18822105435886af125635644a44a25944a2522515c3cb25e928a611d91b4944f24cc3748ce71299289635c8cfe925b104420a815302aa24b46ac897893bf0cd47c349a9a7323ef24c3d0871f8e0c9c85149538e2e1c443a5446788ce15ea47bcd110a3523b61f091d4913f1c4c67d4895a17643ec2938f48900307f47894701960a2d8a313c63d075e0a3a2aac9a9284a254a177c5550e010bae4ef82ef0922189c11e82ea8c4f3a2412a8e708a23124473f43479a960d1a255c20f1641006647f88ed05ba23d2002c019148228a4002844d089e01b421586270ec626ec0ba8ac30cbe1974480874314561444372839306d610f4255815525961e443ca882d108a14f439191e48a23240421584110d761ae435b88f70a2212aa339c37f06e22ca2313ca411452189c00c89bb15861d0c480820302ea1134339881b235620041e7837f11de4f5a400c0dd08562d0c58c8b390ce213445124673948228a43138aa70032290451489bb15861d0c4808203089e01b433983d525760dfc09a87e30fca1e543d091a302d519ce4dd8ac30e86240458c81350b561d4c101842b06d64d1c59e8437167219cc59b4627964e2d9416e8b468a231acc1bf88f487332d945b08a4d16ba11e49a340bd8c5e18c43a54019948228a44c38b43130e29045148b63149a00645b280050c86225200cc44d148228a444f8987149a189c5b188ff01060064002844900be01b42158b43071a20045ae843702ea197c32e8b4d087a14441cc9143017919ce070867328d1227e5208a26811b23d444f82db11d9006600c8a41130e28a45b18a41130e28a404680051482306c4c38a2916462d0c1c6839b138528fe2d88cf2930f29045148b050736261a515ca2b1375261e5208a29120211342278387130d28f62f187889457080c0fb8743016e2a9a21ec43d0d8a51f2510c32f064e42aa430d3ff1f81217659f8b3324522ce240ed101027628fa3ecd255041607cc08a80c322491f2635d92e68c1f1aec3b186e48c073e841508eac8033017c8ef4005889e11349cd8019000a183c1c94005810e0c44226844f010e207430780190c06001451484490f9231a43ec839690af0b6c56247d982b60b443fe87d9024e2e9409c8ee91eaa3d24a608f34903b021c307801906d610ac0368311087e2074359c6b302aa512c90a460f8032180c002836b085601b43b8860f010e0e4463489a10622200440ec20103fe27f2307c0190c0600143b88a2906d6017c215806d149a2d74313860f10022d8a3b8c40102624532307c1590d76183c1b48155026245345ae462784022d0a307c159001e0dac03686bb0ee22d0c3a183690ec20c0491283bd1669180e1328a408033113c224844d10ba006411d808710c1128624790788033290400c844d089e11245148aa31039006642e8857089a113c224841100321d040048a4114520014007801d1441006642b844d089e112402f84110c1e28a4002826f001e00743138a2b103a0ff491184a102b2180c180812d088639d400c81749457183c227826f144f28a44dd46278c1e001400e800f089e09bc5148857089a112402f84110c4e110c3018a21a4462072313d13901ce26ea307c60710ba1134227844914424e6c30789852749183e3078f9304aa189a511d1830cad2886043823b10ba1134227844910c3268418883870c1d138e3b391fa85ef0bdc1b884e290bb113c2d5485b8a0a1ff242bc21b0046001240ed39b1eee183a3fec15b0e5d1fb61c780b88fb31ae4a6b47c98fb21f6c7d785d11f591e2601e922b08411dee7e586cb1f9d1a8e9e191068c1f4204837908d1f261f6c51e4539841e0452271c36d14fd130e1b88bc282e705540b9915b0a7112ae5ae8b1f05ba2cf2250c023003a003c90b42f794de0dfc60a42f59eaa149c88542a99d9a1484769408d810e2932002c08d000a1754514844d089e4e6c15490f91f821a8c151803d1b1d0aa6227844d2736023400285d514520aa47e69009007a17c4307829d10be3b443da82f5281e40ea154c5d5145228f424a82a91ed239fc9bf82c305ea3dd2154c4950cfa175415487ed05ed0a6630186b9088509f614c827c85ef125c01b841e853b0b949219174800b001422490c6800b1124002829d0552506c2248eb305eb087402f8411007e394a14ec005011a19f42e8844d1452112451085f10c1e217442d881d23060bd410e8fa9053a1ff47d342f59452023433e8a210ba217c430788572262449c13e8449204109f6161862b1e86001c13e429d889211347d4805f082211049cb8e791af203e47b884e30942450a002c08d0cfa174451484490546001481d87af225a183c2f88fec800b00e4208805f08921134514808d053a00fc151867d0ba200147f58f330be20bd4307802710ae026c898901f058644f2002c0390822017c224844d1452023414e803f054619f40028ef305ea11040138fe9091605040638ba685eb00fc10e89170ef20aea002c2a30cfa11242f882e510ae216c8939183000a1ff416182f5043a245c780877b05750bd601f805f08221104013809b20390a7615185d1053a45d481d8e871d6200a42f882e510ae216c8939183000a1ff41618eaf144e) (ReplayFast.packedGroup 6 0xc3c9bd839d074e1fac89880ba817f45a481c40bba0f609fc80a401b812a02ec207909926f61fac89a84b7047610548528411213a009400d80210b7e004c05f90ab065e148419c832320ca258c81f8d830ae23f8c334856d12de1dcc9a38968817f42ac01280130672050479540bb8176237c1e683ca8177025420980bf01760cd487740bf882a0cd488240bb812a084c2e48025080a103c2088413082a0c9c19a831b066602ec79a90551e423cfc2f1937b061e0c343f587f319ce35641a8913512ce259477b84f90bea10cc23587a481771724012801b0042004c2088415028e19a42b8856d12de41744b4830d268e35644b240958a22244428880bb023e3e842098fb9081e3eac0128013012a39fc04980bf0f1a1fd42c8841e817f065c05f934f1dd1025628880951eea02ec08f8fa108263ee42078fab056a3f34314870510f9047e2078fab004a004c01b803b1cfe3ba40de81408177103c7d5802500261a2404a8f750042171405d82b1051502ee2098fb91cfe024c2078fab023e144420e87f50f1a02ec04a8f7510c2104c7dc840f1f56059c22b839f056612ea1cfcfcd27e235c208fc025081e004c20a851f19de209204ac51108223ecc20a8fc908263ee42078fab0b9200942028217012a18b420d87c504fe0e741878f87073e3e8434d811f0a3e2094012801319dd047e08f841d0fd644dc40f876b08e210b427e469b881e3eac01280130d1300dc01d8e7f0ef23ba220dc415081e3eac01287f30b22107c20d80370a3e209498c8e7e8b23177c7e7451188263ee42078fab02ce0084247849109123f3473f8fc12712042415b85111f42148ea3d8ee88a2300840098d3688cb123c23244bb88263ee40b3802112224e2428844a5806a12ea24ec40f082610547d0909f214a178c25281bd0f12148c795446589363afa1fad13104fd059e0b3823b23960aa69fe823d2881059e1e58167093a104420783f50b220b9c17882a908ca191c34490b11c9a01543b68faa8d1310442098415091e394487490d300aa34bc29090ee88cb059c208840f05ce0bc472c90dd218e015401880730b521ebc7e683ff8bc640ea154c167093a1044207845d0e7a0fd42c882e705ba0bc42db85c50826199415490b1216a393402a8fab005e01cc3be9131224e04646ed90211fda0ad41598267094a0ffc83742a982ce0bc423282a88d073b4c24890ee855310447128fb300aa0aa47e785df1a5d11960b382e70bc61e24154c51f093a059c1fa85910826105438786830552124423290ee8d07009498c459192d213bc45882f107950fd60b38411081e117439e86210c161274264802500360084009875d07ea25b43418591108a21ec36a83cb071a19a22c8c75d0b211a0e35486af19fe25921fac1670eba1044207845d0e7a1884305849d09920fd4775884710d61a6c34186890c92266a344c411081e117439e862107ea059c24e84c91dd6210c8738413082a1a244c78ce70aca15a449c898111d21b360fe8b668d133bac420880f124a0b7c92388bd0d1225da34dc67112490fd60b3849d09920fd444088491dd50fd6208840f08ba182c2e485b70b8a16fc1fa86a90d5e33fc34d89790d9a0f2c1c688ca8d9b1a84369469b87ea1aa467f86af0e4e059c3ae8411081e1174305849d09921a6c56a81331dd6210439588370c92262c2b285711306238c0be884b092621d234dc381079516465c083ca894b531c7564465881e104c20a90b50a4243a21fac1670eba1044207845d0c161b54208840f08ba1cf431088d082cf1044207845d0e7a1884305849d0992104c20a896b132e20143a988bb0d1213bc4ba892b1326059c4c684650b22394485a90e921a6211402a887b07ea1b320b3c411081e117439e849d0c1618843a988bb09de264c4958997100a1324209841519ce24dc0b388e70ad226642b3947712fe211434d8d8082cf1044207845d0e7a127430586210ea622ec277899312561a244ba8997100a25ac2648413082a07f42cc8845108621ec87386d50d9a059c72890b521d2434c02a83f58bbe1484697416782f60fd42078411102642c472684a5110a059c46748138922465c1e548058d521abc4c44753879603bc45247398e761cc4370470f881e1054383cf5121923d5c29191048ddb1b7c358c73b0e3d0f2e88d802500360084009868907961ce2344c41108261a221e5c6b112a20f2c4b08413082a1c3c376894d19ce15a42b2893311ba25140fe89490b251bb6358870f1286254448e9247101e210477589588d63446c1e587f712c10f2e1e589410c9225621e5c9590796254488d86ed123a19c43a9857f10260fe446182031e2245944208843109e2154358870712ba0cdc195934714491bb6208841309921344a03894287970f2c46e856d12821c0c4ac88050c92251420784150dd9204e20984150dd6289a1e5c3cb1076204c4ac483b92a207f43a98941123a104c20a89430e1e16644208843101e439c42a9247094e25346738933118e124c5154813923a104420982df115e1a262759406879724742088413082a1a241e5893319ce204c4a1895905be22244574813929a250448e8465113220ec4099247099a2562344c94112b22474208841305be22bc3448943111313b4a034689923a0b7c45786710ea2104c20a858523ee253467389330d12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe34a0442c78d7e4fda150c387295109e61bf94a4844f07dc89140d1877a27c2012c38705c1007e0128023003e19a41e44025804a08741ce82e904f23dbc011801f0cd216e42e386650761008e1ce80d105b6008a068c8a707390096068821f043a00948e0822705420b4c1ce42a181a2087c10e802523821a0a113c907077a242a068c0d10cd2007a0c2c0e72271034606883bd01a2087c10e802523820e7416d88a881a30e74455802385be255200fc01f044e236a00fc01f08e200943fb8022811b0e7416a854c803f034410f821d004a470400f8011011a2284373870e811b008c25e808d29ce244c487821f043a00948e08907073a245c2b084cd24a22452046c025097a087c10e91c1011a24c434d866e81a3034416d839c81a303bc238821f043a00948e08931003e0044068808d121501be0ec83688047008c10f821d004a470403788db078624c2037c023043e087401291c100de0ef446c406f879a008e011806f12520e7416e892e80df087c10e802523821dac1504023873a0614037802305d20e843a9406f80460e74162821f043610041ce83f900de251c4aa893d0eba135c07988c080df0b1c113876100de02ac2344227844e0e721e9c6bb07350b1e01183c9052a0a4c16343c9873a1a244854023873a008c0c2c94f05ba2642011c2e9004601bc055818511b6255449e817b03fa141c42190e70786067a0c2c0ab073a06141e0822785ba23920c2c761073a0b74472817b08d1008e0c2821f043a00948e0890b0d36403c7b7802300220c840a0822685d3087c10e802523820a86498821f043a00948e0839d05ba24d20c2c21f043a00948e083d3043a06141e38f6f052212f41504185873a0b3c46d408d878e19ba012c39d011a061413c80250522087417483c9203106160c2808d07a70e741678930879308740468025073a09e41518f6e830b06141e443b1854640620c2c21f043a0ec40c2808d052212f21e4c0250cde0232012c5c5011a0a4410f821d07a60f741e4802511b51716046839d059e257a046c08d0b8a0e74344c2dd122d0b1e1ce821b043a3dbc1618f60844f0e7410d821d1dfe0b0c778408d811a087c10e890b044e1dcc498849d07621c9c344894b02ee24a42c088db073a008c10d8011118205040fb813507ee0b1c7784773843e086c3b589290ee60e4404a477392be0e7410d821d12b61a747f382c320351dae17d8753873a087c10d821d201e0b0c7eb45c98006368a113c90b00de257c11388ab019a0f6c46d422792be089c1e28930844f03bc037868929ed023604688f50a9a0e72046c39d05aa089c48188eb11e6023403780ab0eaa033446981fb0f85171610e85c8844f089c481839d05aa257a113c21f043a0ec40c282270b8a0f3c46d473d806e4c822e2c3db044d153616c8954844f0e7439e854d044e1714475473d8e4e0e7449482d511e1171610f821d0762061424e88f511fa234c3aa81fb0b89153610d85b90b8e15343308fe48a9b08742a6937707391c9e10f821b043a0ecc1d8873b25ad1c3e068866e8497092c7b4470598ea0fa2373c8ab11520f0444e469b8d3623541e089068d370efc1e888d88793242c4af83c912611a0e48b8955077e24d21cec39d120a2484173891a8cdf087444742a185260a8474545c5843a0aec15c8643015637321cec5c511ae2484337839c8b8b17141ce869b0d06246234dc21f043a0f8c8e0468392360f340fd89210ebe1c142dfc6e708050e7648d89270d06235c1ea869b0fca1f7c3d087d5073a247c24e891907da4b843878133064a16fa1cec91b02fa0e7445f470f92360f540fd817b033202ac037470592360dfc45f4683923624840d480cd0d051a6e48d92bb117d1a2610f821d07c20092337c91b0cde1a0e17888a28cdf0f9c334c0cd00dd172643482ba87470e8c1a645c5826a22fa2dfc21f11f23e9224ec191093916de35d83928b230c041dc451180261cec602923c89fb4b6c6e992e889f306f404e921289770f3c57a449d843e087437f83b888e353dc037446b85ae26ea209c55d0de615ea1e5c5df08410a36158828c80270f2c209801288cb188413944338d760d9a216c4cb24a1107610193dc88373b6477d83231e1110560aa935a88270b3c173892288230e34946440fa8ca1f5a1fac4d10cde0bca1cec3d5254e498c95d419d83f605f40ce427f8d764b92109c29305423a3a0b3c251048a3da204ac6bb06c500960c283b08043178c97b401b89b2081c91d40138042004c0de8095080a008400981c10036059c207839d21320424514849c8043006c2db85c5081e104c0cb802104fe1c7433040218036025419a840f08261a0c8644013804a103c00984150426006c04a8167004a008400981490e1e238420283f50156034c04388c911f624b409a83831391101619a83331ead0fd62078413032e10541e583cd04fe1c741f68ce70af10e7e4f3906e873b103c2098785213109fe20784132991065e9608465216a124c75940bb8aee339c1f6401b812a006c05d8025081e004c20a81970427050429a4197804a004c4b181490e1d02ee0128013017625a42b68963028e1c3a05dc3cb077602ec1b587e8823f41bc18a904481771724012840f082602ec197831520ba43bc864830f26f60e741d387eb07ea40c205dc5c9004a103c20980bf20de) (ReplayFast.packedGroup 6 0x4ce4470810b08bd0a261688291052a0b341449427022613ac27783fd04e209d4300835907220fac3b4896885130b3413882d105120a4414a83f119ee4e4c9be820b28e216ec4704289859a09c41488b110b760a541f7932505a208e403288d6809f0b3414a82910c6a28349198289002a0ebc6dc86670b62013c38c827104ea1d2c1ac8238933325d43a549978e620ee24cacf991ef60c9476e49938ec623723cec79d08e526461ba8b30846f234411b498f8f6e1af2360c6310df217322c5c58b0d821732487d437121e51e47e7498d8a4e3b4a4c5c2031349262637e85cc930704e43528f56930304ac75d497f8e361d2a4bccae71e8d25de7338e6d091e39a21f7c3ad03560fba4bac6c30d7e17324b7ca0312dd25ce31d874a92df1364a0542f585ea431a14bc6350b99084e1098e7f052e3dd20b8c13902e125b638e83f0852740541498f9292d703d473f4969875e1d2a4b3c7130e321d2a4b2c2610549258e1698bbe92c307740f7811692bf2b941e38c2e8dbf1adc36f44a9895241924aec6c711cd256e9c9938482d339640b4908c92b3450c1c74955a286065a0b4c1691ea9254e11282190d220d7405e85cc92a3473c22e494f882615d24a6c38706fe4e824a5c225043207cc33788e092931d8c38f49478ec2073a4a2c1b7035a07ca4a1c02d0f550f5e08583d69283099c5c4493d8d7648f2373c5e50db62e221ebc0450dce0f5c47b4307860e173248bc917214524c635b8688854f131c278429f919e443a14ac931054e0a5414f8fcc92733ed417382d317911756168808705990a962ea8df0852b24c414a829f054a306c7ba49319f420a7e152893118360a8c14f90a892630a7c498493786a24ce2387d4ab0e1d24d61988fa492671a442e649318526405a301c8d104710a961528602925f0494013492d925a04e409d899c925b269c09a89b2925743e41518fc092530b1c538492783ba07bc08a49258152009a491c2830c81248619683311f9d247e0948162923b53446ed491b9f2608f47ee49199f2208f47ed4245848a09447b3491786723ca248ac3392155244e348830c92230af40ba490fa86e242e19c890786424172482c18d0312009a481c5e52651235e46d92bc8a97152c91b483b8416235a3d3c7a710763b7a47ec61325b123ee09c837f0ec20f34a4c48f9874e225a47bc06500c207ca2bec4cd0af923d62ef91d691e7010446548f183f60dfc58946e782161b9a384c1f30ef2232a0efc7091c49018e0ef806290fb077c43e47a583be1e92475c1df1a8902f60ef80bc91d3077c47b48e783be254a009c1df002519de0ef867691cb077c9ae466383be198a471c1df1a2123860ef8d9891bf077c58e48dd83be367246dc1df209923660ef936c8d23077c34848d783be4ada373c1df0dcd04ae0ef812a91ab077c92248d383be454a468c1df2361233e0ef91928d13077c34448cb83be4512464c1df227d1d2e0ef874a83e7077c0f948c786d62dca2dfc1fb078216fa460c1df1a224ef245ec6b70dc122be0ef81a522891a3e2de868f06d2538c90048a980ba09a48ff468d8f5e44b4346489d82fa2002311c5b50c45108e29993e283bf22bc6c688c11a82049445e81bf118e340c6b281df27c622c4239851f0a6634846da8423115235d4120889c918f22f445788c11b1a3504461c125037e2282460cdf90672359245fc2af093612da44ec89d147922f66fc8da9066a3592454c2671bad077e45481de91770c4409c8ba49163002c94848af9aca0c8c6fc48ab80824d62454cdf9065e3592453c24727d922962fd844291470b0415e828307d922860208140913b4d54690489995e60b7455e465999320b745f041f184022a220f6cc9b05ba2f8a0f3c659189a0e1c53a41df83e207b40ef81e718e1223e0aa841c9113170c2da8664910b3bb419c92ea90fb00fc93a486b840604d495492a690c3290494b46bd8d7a056c2a2485986723c2a427c5ad0f5a1ebc893912d1af60d0c4d1484b803e16e42e38b1b07ce1992280c76725dd019e280854480c7019c03148478c3618542e6428b814e18fc145483b9f4a0c947be482581d6009a40fc4d713f5204e0be91731c6e4a32405c09b1bbd201612a85d7005e015407e93c919d51f661518495096d1af62a192970d7a0c323ebc5e922511f3e379871e87af02641eb47c58ea2192495247c38092049c29881468f4b17fc4df414b8702052c97e401380261f623c4c0131015110600984408df7004c37d45038026140a309c0130c25063e009818e8e53004c3944785802649623bcc01324a91ade00986b68ee7004c911476b8026496a3a9c01327c91c9e009925e8e1f004c9b146ef80264b8a373c01310b11a6e00992188d13004c8cc46838026458a33ac0130ddd19be00991248cd7004c33540278026009a2e6c0130b990e8e3f187df0f9e1f541d1466997b23a122e5c4eb23151716249849b1fd116460c2844283fb087c10d8a16811b16d40fe4019811a00622a6c49115dd0e763ad839c85d3026c17442c78b960b1a273c20324ad11c69ba801e88d306242c843ff807a0ffa102c5e309cd062e104820480f3062c03c43dd8d6a48f21e4c761161d0a3604d828c8007000c6ad43b1800637720fec5bd249d05b60fe816c874319d43ba439d871a49ca0e7c201039d0ba6a15949e85c3)) (q (ReplayFast.packedGroup 6 0x2cac1ba8b38964f2d0452283c924992c7e15c863511712c765ee8c8705ba310a58bc8df13b52c5689991a8930b26148c649c18e4e131226ecb4d138213745a54ac5954e0b545624913a5123112453caa705b22aea328c5b10ca10a7684590770bde0a72437c5c310dd147629a855f0a39204e6508c4b10263262394c51f1225129602988a686f71d3c1bd429b8536129234bc01f0e5105c61c381708d1f1a5c347408d8b860232589c63313ad1b9e13386e68def00f496e40798dee01e2587c5530a5a16cc242801d0b6a146a585c08500fe021c011802691a3089446843f783ee0fda1bdc37b25a91cae3ab872a903318cc40c478385da1e0a0b9c20302e510f621e92968e4b0abc39243c5878a31ca46fc62f11bd01ee016807a948f2cdc1bf8a46960b3fac7f4848d1d0d22de0db88b694df41bc83d8489210122de0d6887c89434204752848d20f5125e45b90c71da2125c87c4307860e12542504307a0fa1224842418983120c1a48dc91b14dd2bfe7d5823d1fd92bee29a85670a392bdea6692f28d0707dc3414af582f64a9a577caef14fa0e0c5a04aef86fe0df45254aeb84a63952573c365294619ba56ad45d1cad0b46168821b06c12a7e2ae852d0af52a7615e83a7051d2a5e71e82531f210e9e15e83a705812a567c88a3d20d90a76840908b1d4a0a747c94a938af615dc2ab853493c7278c13c41d583aa442a21ac7e908691dcea51877294bf14b42ae442d94f629cc53e8a5f085a29da548c3e328992a361c38c62950b0e041bf8a9a8ca746143294a839f2628f48374a8185020ee2537cea520de420424b89f094d30f8c1474a5d96964f5c59b4307803e0c1c1db4a5b825a07ca369c6d320052956626869d189d1f0600e818d0f8129461e78b5086f30de45414991932229422dfc75b0b7d1e9e82a87a6949f39fc2498fb88f9f1f3c2ba430785060c1c1da40d181a230ca51cc66b0a8d28ae1018a74945304ac34d4a2795ae2c5a512c12b11d1285e31382bc941b4edc52d49f1a0de12dc7c94419858610624eac10d020a07ca2c5c58b0e95273e2b48bb492331adc91e40a5814a1202122c2451231272647b8234937f030c06480268347080c0d149bd84c20954712416782ce246a41dc3f110760faa4c4ce3f04a63e4a131c42b1591096621592e884af262412c8fa304ae392212cc25904c638824c4d0671f1a096c71c46138e76184a382c70507e108fe12b823f1c5d25b6112823311a30864468486190c210024b1cb97173629545ce8e0f172108c61188301004d25360f080a90cdd244e28c870687670edc0c48913076524e61fe866f004e07cc096836890f7009c6d880788b0f161c43d8e7886f32d1c1bc8c188b6f16dc36e492b8a6a06bc2ab8576913f00ec730438587060df41c28a80859f056c1674435886a313a43dc587139d1f4e1fd81f28efb232409585348dab400c3e98ff08da73fac2478ff88d8f0ff42e689750d224f822caca450702293a261c5f90d8d058e35c816287af07044b643ad844a086411c889f0c050dce377937c867729d462692e918890b464ba8364805b00b416842d385a60e1c26142d386e629a2027c04f04d90b3e2828544859b1bf437c8846854701f4908402d805a0b3214ac8b30e950a4e3ab86d4842704e409d8a3882d3177c2f185951fa903061dc86f9131102d672e834727de2c1a027c5fd11c100b60168291016a013c2f28db9042502d602780b5005a306c2f282950522199ca448713132622cc4678963052502d60278291052a00b49cf80b50676306c2f2860b077644ac33386650e3246cc1698ad3116602f435482e1018213249f5884510f6253436a40c1830a2c0ca35902a805b4484043804f0c420cec11d804f02d20dac133802d09de08ec0b4836b009e099c016829505220a8a016c291016a03bc027860b052a0eec16988b3281e0b3c98984c9075a4f5c22583ef2742053456993eb257e10744228ff5005a01cc43d877d01821b4c36a91270d5a0ce49558f6882d30a54148826d02d213bc151d1a703821c6c1f84169844a086414880b5281e0b3c08183d703be0a8c0b442cf8522503c14582d3127224ac0c28b030996135c16746138c82184a4ddc6f90771267e39d899e93471adc36e496392c60cea167c2cf17e10b4e94382e705a62f4a3c2c0c30f090dce1b98a5c933f19044ba499d8cde0e5a4ccc6ff282d17564598998809f1754027481d937a0dc44cf4683826a2752331c8e31d7510d653a91bf189907be0ee81ef021d0ebe880881d15310a3618086ee851303b4341419387de198c0c9404f859a013c1d7843505120a54148827104ea39cc3898719051925a639d83ab06d110d616882cd075e4e4c027843526fa082c0f7896893372344470497f853248f24b1c2f706e20dfc4b14969852a0a441388e7311c2199c389871911a110d614882cd009e0ebc168829507e20fa41fd86f5272631d414a829104e239cc38c888911a210d246bd14d08850ebe02782d1059a09c413a8289281e089410c821b052a0a44389871911a20a3411c928300160054072820b0356252a146c22504320d641c880b50e950a2602782910cce503a143c71512fd013e143804f22410a1e144829105a20b3414a809b051a4c94588949f050e16ec1d6827104ea0ebc1ac897e87df042c08181f2875f) (ReplayFast.packedGroup 6 0x1f434d41b583c6040443e41ab836a06ac0f942d58e82267a051c9010146299c16a8a7e86af132c5d6434f8252296a17bc4af12be2242009c8c9028d001600984530026115c17b834f0b5611ac03e8013069e04340828019000a010498283930e121aec91e839306ae0dac0098005026613240368a5714850d3e009846b021a041400280410736059c1a7814702460484638434f8a3e0e6c1be40058026114c00242f788d613bc00942ed87360e4c3b386bb0db9028e176878e800b004c22b800505ee0e4c2d540058146001494b890f0e5226da17bc01308ae0e6c0b382f7211e41bc2938f208147004c23584ef01450bae1a7890081470e0c051801308ae16aa0c0cbd11ef105361d481af07d9028e235808300fa00640098105021a0e4c1c186bb08ae48f40c0802709d605d405182b907120ff41a9808d06dd028e3a183c901720e4c1fe836b099201b48a180a313aa05341ab82eb245a24021c4c6bb057a28fc9008369129a283c9674181803a06021c1c39b0026115c28f837d82ce0bda1bcc16704450dbe9d789d4869f0e0c33942f7a1163e4c17b906e864b25dc4bc849309363cc2182cee51f7e0c947c142f7805a095451e42f38c2211fa14ec14711662322122c7a90b8625ea0c0c3fd0cde16240f981810aed08f609681290fa60c2a05bc6110909029e2b5886f0a3901661c1837d06de29aa009c0b7047a004c0538910802702dc02c823d08d618bc903844908aa004c24194e70eea1d0c3a0873500f61f2c54e82c11f860da41dd83930dca059c84193d7168508f602c804308aa004c05b863309ca17a48f0866508d62c4c8d58019047a007405388a105721c644d1839b02ce4bca11ec5650611045631b863b119e142202dd101153101660028013016e01641b5805b167a182c05c846b02ea481c31782bd0582275c4ac8539022a1dd44548743267a0d3c0fa866d048a0f8c17b83790c920bca11bcb491f81016e02c8167016e18cc59e836b0032179418288b880b3016402d8a310171016e02c8b3d016e0e6c1c986db0db20ff4308846b240e05d415e80a709a5016605b8633167a004c02c9081016e11ac895863313ae46ac45c870300321b24009839307fa211c041868500b608dc7d48e7d1f8e177c01b86a710e60f2a11bc013046e4304191833920864d6479942378ec61c0c364802d0bc628f437b823d0fe2214c35382372009016e28f8145112901662f2839b221e52446cb85f911ce22e2009c05900261934224845505390166009864d00b2016c224845507121dd4584816680b72b0c0b340598c9a004c22484550086022402e855500b2016c0b387f9161210cc2628a4909aa2072326c013016e02e459e80050d1e1e0c235920702ea0af44ac94e70c991e0e05b801301722cf434780050c66179445c81670f061fb45ba87748fdb1d8c01188bc8f070e242b092ce8d1f001451889030bca44ac38e82b9228611ac3ba868996ea5242326c7750e860d3c26b82f68c5f18fc488447b87060df453a43058d6e4b9a009c39b08d6004c22484550c5e039c9dd84c480270e4c1cd846b240e07f4041807d0d760ff405b864d01ce004c182801d014e11ec450800502ea116430d884711520af415c86610d1e0da45488ac4860b11ac32680e707260e6c90381fd010601f435d80b7004e00142628459115218dc18288468c9b0e6c235862f89561e0c05c46118c6e25ca2cac5b309050e2e1c58a0489b3143c39744d391522ce2182c30506d10e2e5018a0709a631f2038c07109b2135c4e24385841623b211bc711046d08c62eb8d8e82cf0e142ca837f070e2d1205bc46b124e4de49038167041e14e48d380b70956234c07187330eca0e2c11884550fd908c600281750736116402182c107da08c41b38b2f05390e2e2358167234e1d9425584e108d6059c8d38733240e0014255839b0eca116458d8b2b01720d9c59784a08463086c97f823106c9059e0b3889b0171059e0b385e908aa0e2c00c81750c221d8c32e89a28c2311ac0b3844908aa17a40ba86110c5e4bb415c462f82ea501c1598a5711de3ffc7e08ec521ae40ac02b829b85860a6a11bc05d0f96237411b461182ce17a4595866082cf1fb43448b3d08d60014a03838b0c2a184400c86430c1600b490389270c5e1d0c219891b02ce0bdc524864d120118be36c862f07251a264548b3c8c5f179421983690db6237c49946118c5e19e22d2c68912ce007a1c5c38b000a1154235940707360a744c2838921ee3f0476290d722ea175c2f787af225a3c7c308438b88d60014a038b47071616944f2438b968e00b41cd838b12352d2625b90ba968f2cf45c485e507360e3c0f38222967b001422c4aff898212fc0ed81e90679169647785a515fd2ce654e8368966b0e9c1874b3191f214d2596c3fd0d7602f255dcadb094e2aea595c5bb24012c9e01e8b268b8b3fc42e28e86958b1c1c4db46df8ec61b7a1eec3dd0f112a9e32f8918935f13a424048a7958a229c1768aa68f071d0c4778b030f06132c4d749919d761c1a1bcc99106f11fe602d805d086615547bb43898ff22c0c1c488ee9653189c3a549b7936e209a44fc037113d2c9e01a80391ccd28165028c7b09aa326a409c81315e5074e6c881d326792b165628ae48c4716f43114a438e860f249268b2714860b745264a499492))) (q (q (ReplayFast.packedGroup 6 0x816466858a834f15cc0d382b5096a044c26482b3043a0a441b584eb08ba450c5208829110e0814a648a5c840b20a43868829040a0cd440e488786fa0e6a43ed39312ee4e123fec27107224ce22b9c1a704e20f7615983dd08b912d622e84b5034e0acc1eec9370635093e1a885ec834f069c12780cd07ba12d6138846a87bb069c12783dd147e033406780c7056e007c230845d23a213c425a87790ae50f760d3824f019a0adc00f887d07ba0dcc06780c7056e007c22e80cd08c213c421d877910fa12d42b9c937129606c4487424f834e0adc2b987fd04e211841c983fd1256093c06892850aed093e138846b114e028c0778135049d1ff60d38573044a086443782b7003e118422e91d112561ff46bb8d670f4d1ff6112821909d6042c081869b239e04ac3fe8886925711cc493ca090242048c1f7465392b20e5a2b9c1a70cba197c15b801f0ae609c448c839a8ae71174230865d0cbe0adc00f91d1267e23343039339126e1e244ba86990ae6042c0818a288ae72824487424f9dfe3c9c7968e13049e3bc2267cc2b07862b721c5c38b12de133a26cc39314820da2108c1e303b6070a0d3c92710d20ae4108865307c224ac0d3804b12f207bc9c993cf11b64df4105858d0dde15cc26c897a92f3243c44b81b38e0e2e920d3c92705720844329892b07c206cc0d3897903de4f3c46d858d08ce0e4c635897b947e2ad24bcd303147e257e235894d84e20e44470492b87360e5c1388351124b4f8c487470988c212d422e4653924e08442bd446784e20e44499437384e20e6a108c2b9124e0dcc138821108ce194c1c882b9044a086451f892b03722382329c3e104e20e5c1ac8769044a086405e853505de1c22233c21106e60ae4493846707220fb4495895e88cf0dcc13882b9124e0e5c1a8839884230dcc138822504320ae449382110722119c0d981a71299119e1b98211124e22c41c88271147e08e2108c2b906e609c41128219124e21a41cb903d02ca119c0d9813d027e069c0f986ef04221182233c2b90733194c1f6437392e60ae41b9839b07261aec1cc83e118d611ac9e7856706d245ec29a4399924e0ae41b9897310520eec1b5845d08ce0e6405187432986229a1b9d3050572249c434836b07360e4c35d8973105211ac9e78369024a0dcc08984c90d764f3c09983bb11620fb44b4845d09d6249451f874d08864a243a188a7113a27ec59f4977827a0dce09f837292e7290422e495f8a6a2c949064925924a11824a6ca3f11c124ce99c845c91bf24440a3866f024a0da2384c0090e9508461fe84f108ba12b425a843b129a1c2446f8210924f0ae438c865d0cbe249c49982710436268c1cb4933872a00644d1492785721c64389865d0cbe249c49982710436256600485d492671c4c38c839b124f4eec46e4925924a1172462c4e912a103464628ad701a1213e200884f0f4d237e09f813d0ef2237a267c4cf14221334a0546938d261d2a412c0e91049249605e88ad0e95246e1a88698922f2b641e18c26909f22c42214333947a42ea102d1092016396c8648fcf0be2081442741b58b0e06d451e8333066a3cea488c00d263d1a4e468867885df1c4434982ee92031184897845a836b161c51e81b491ef02a433548df887612d4256892488fb17c423e48d591b2443a460d097147a3e7a45bc66f06d1224600b8d8290ff317c6b58cce90fb118422e843909e121ce34a9285112d214e46f88b8863f14d43db87a68637214c18d831f13bd0c6e82e831b1f9d214e855903f06463e823a2c73b0e821d142c5423d847a0c3240ece7f1f5612447dc47a58f1e12447a2852721dd13563d285cc89a7135426946558f6e1c1a26ac4d51f8e0cdc773441f883e19523fcc6fb0ab91b96836852120fd0a1646a82850dc91fc633a871e8dcb235437247ed95360e0453c47d384e605d23e5c02d14191e3e4c68e6a8f07393407a8eb28e4f06f49094051937201444d8441fa30a107a386ca51166d1506386854114f91c361c3837f18dd15061c08aa080c704f40d28063004d119e29a854108cd1bde21980588cc7391419c8e108b7f2bb45438c89188630d409a85be8a2b238c28a464193760ac41da42858506173212ec09d050a1902128c25104ba388a329c9990aed0bae2ed86530841016602c82ea882715d43318412860f0c1c8398a2f20d9184629a851d289e230226ec6110b1101c603884dc8c5f2624317825d1311025e8d28096847f08fc38646e5a47e1732233c5350a7e119a31bc63715151a9e47b89be8d1f290422d468591924452339c33520c519b61938f2a84970c54197905c847f08fc125464d8e4e192e27581848c7723dc8ff46378c962a3a317c2511c49092e1258e248c2328847d0832b1f9d16267c99065066a423a2aac30d0f6e1ff21bcc5ab06f114e639384be83a30744627441b877a0f3c61c41818836060419083392025135619a887e89a7245c7cf44cf89b6133a25dc0bd117112bea678faa890b433c191904687973b5c74c8e828753133465443899f923ba42928fce87070d4c1d481f286fb1974553436f86de313c1ed8ad886df0f3425d41b5a12a425c2468eaa820f1da405e400591660064002810702ea00140da837d06de23241c1437d800a00fc1be4383869e243a083c03f020e02240db933486fb022445b933486df) (ReplayFast.packedGroup 6 0x24002406380a2001400480628597209422084c080c70144043802300c60e5a0f6c085010e008c0f6865f097e131416588251aee15a499b42cb84ca0ae404f86f505022c2c0c486090d860e5a14dc0231aee1102102c9ab13420c440d887590ffe10f421f4087810e00120f6c65d0cbe1c4c38c88348363268418889ab258a31a20d3c44d00a1060e0f68c4882e3268434e806e81232e9432a890e80df0b2c0c140638cba197c1fe897511cd0146031805100de03344ab406f80de05c42f288b9178218c403c806300a202442b681bf0345029e1aa890e812305c403788b90c6217945e0807900a205c403788b90c6a018c15c856d13422e940de940306210146031805101220adc4ab409180a2018c00f820f00de05c42f291b3158613bc51f932917821b9c2709227030a045c151845b0dde110c3b8839680a301bc0b8847502e2018c03784e104ce02446bb85e526520adc11d829114120a6c05389a100a223041028a3d0362069c7d240a78536112c5d280a7252e0c7a14dc05124ed08167cd909b1c8e3f842f080fd090d06c651e83dc812305c4031806f09c2099c2f2932901220acc11d860b05220dac0d8874d0b36116c10281a30abe14d4279851f0a7a161c51e8b0508260a6c1ca8eb888273ccc19c90c08537123414d80531c95068e0d18ba4840b4f8c29782048537123414d901c840b10ac1b58397229a06d618889a109fa31a20d8c17100c601bc27088b90bca2f04994886f012218640d881b508b616840ed81dd227202f42098ba50a6a14fc1028442882722c41cb86c5114906d60b8806300de024415984e1036217945e0886f052213a4225859d174a157c0da83ed072e0fec94b8610872b0ce473341b5917218c42f2932904ce08ec1f683fb017a0e5c234814100520e5c1aa834310260e5441641b18a3e4f8c0d1c31128062682048c171163e01be031856f00c61d948d9846b00c61d948d9806f02e2179403182910cba35dc2b593190ac21884133823b072e10f428b87070b160a24980892d05e24402037c06312ae05c4310826700c60dac1cb871d004602442b581450eca19742f2861912ea1e24310823b05220ae4414933d034610f42d0872900dd068e0a281b50b7d02463b2865d0bca186433a85d509d21c3a03cc8b3119d018e03c8171050a05c42f280790122018c994886f056e007c32688b9147e033413386210ed20e5c1fe80bd06aa068c427845a83470ff44a5406382e201e445c80630db61884596839280c7104c04882b702e201e406780c706d61da41cb83fd09761b141aa801f0346116c21580fb0f4e06c403141a38c1613240d14413812201e40b8841308eb1b6c36c862107260ff425d4413872e0ff43b482b7097628241aa87a6872b0aa425b42cda67a2bfa14fc0230bca182c43793290a720e2c0d1409182e2024403c828587260ff44294215859a0ed2048c17100f20a140f780910db61b6425d4091850a044c0b881ef00f2112c3b484bb0352179499482150566099c077823b05220a7c1cb834306aa024428f8977222620b2048c0ef072a1e4c8188ed320160244864439581de20740df8d51105a1e94a67429f80f21da414281ef02e212ec0d48a3f2726085415985e5072e0fb41aa80c0850b05c4310821502e201e414885e526521da41dd823b06d60e5c1fe84bb06aa249428f8813086a26aa10ac171163e01e632e81710bca131c03c83e7019a52ec00f81ef02264e4c07182851a3101e620984c70ca605c432e85e500f21d042fb867909d60e4c9a2845b08761d4c26c40798e2e1c4415b801f0cba17942ea85f300f2258446c829e80f30adc00f87110e2e179432e85d50196031405584eb089611d447e83950db2233c4238d0d042a01e42978698850b1bd438b88d927220a12209c4c7022607bc329865d02e2179427584130db218542d2c6790b49104e0f785f883d722cc4c040798aea01e443d811b03c207ac20946538e2e05c430c8877056e007c2f286750c42197432948778e3a05c430c801f0bca19d4263811309d6188432e87170e1e20d62ea8396905b20b451e8fed2162205c726482d9ed23ecc40b8e248bf3179488794910bf2239a04fc2b91a324cf404f41a39356268463481a3062120a64ba830325ae3b0a263c46b098e05c4011865d0bca25d41fe86210ae5131e98d8170813f027c263478390520d44771407180e2290441444b78f0612dc4b58e248efb4e4c470433f8efa2bea0d3c69d067d05c60d388ad02e1204e40e8799947a533a0b8c1a702e209c41764171834e05c41764205802e14720b8c31102e20acc10281a708ba221c99c89370ffa45344d08799037e500c2b68ba48f3321bc1f689991bd2243a29ec8131a124ae219fc2cb14150a2654c89a705e229e20b8c8c5051209c207dc311174a268463488bb0d5e055429e8835105a1e6443b817102de4d6ca0080fb1401014619f80508513069c456828887bb12247ce4289840a0f7415c8225043221a40d3846108ba221c8e884e9126e25bc10680c7019e0a224b7c2b9129724ac3d348cd8ece268a462c2ed034d22b62778460910f2314230470da3e216822c5cee9147a3cd2102c205034e1d948d98023110d08160d3865d0cbe09c410d846108ba22b410245738012239a102c45d08c21d94462933f040912d6018803b1c19)) (q (ReplayFast.packedGroup 6 0x5c49e34207840e262a220d305162d10f605e84d48873199c0b8c2050e3a01c6235807103ca05c221ad33b147505c603881708833396c71983231c49104e7698e97064639fa202c57f0b061614658425184a22a5a1fbc01d03120a3a1edd27f05710ede137845704d90ed63fe845e8767181c22e43ab90ba2cda1cac8a508b50e1632e893086ef10e44e0427d80da47f209fc13f0a89079631085aa83af07940eb4249849209f21a6d2b303b50a6e99a829a86871be432040eb81d649c2177c63105dd0cde06683848657087c4974297843a0a5a194c1e70869064e0858192861f0f6c435430d8e82184a184c6fb14bd0c1610f895283af075c45742f980622592178c95104e50b5e2f282d38c3217320b8c1b302e10b3e0ed93591f1507a60ed8c171f1504fe0f081e911ed04f609f813d004d0a9e1698c2505be0dda096c30d061604b48d74205840a4f1a14fca950dca421a0b8c171211d0a6616f89ec83b706e40ed8299126a3b7a14cc32b06523bba13dc7330e8909de13b898706560cbc7cf423f96e62e2411f4277930e19cc7c8420580e213720f6c6c1076d076e196866c8373423c83283371e4106ce13d89a0829b0554a414085810a1014291412f9cd63b4c2928ecc82333ba47a98e1509723cfa06fc3fd06aa02f2059d2b5294d021679589151f4101c60d98051147e037c03881db08d618849818085037215b40d793171299021602881b309ca01c406f846b0c42076c07d80850ece1b743548b1b165a10fc188815300de0acc1dd85e906d60fb40e281191642117c05981d700da157c11582f9069a1f443e687970fbe05ac95d813515b24d2c09741198366076c02884e500e2037c235862101f61d9c36e86b918d2160c981831105ae2c6c596843f147e0acc15b83bb0d92048c14884530b3a25340bb814d023206040d882c507ed021627480848233444c0c093e7160e397425c80550cd20c1407a8811023104be4d889fd13f247dc4f940fb8c4211243fe409f9c0237fc19c8e0a80e3014406f81b3025e03ec2f4809f0892111c3fe807081f706cc028812301be076c1dd812f09ca190c1b581ed0a5a02ec1f0856701f507b643791d30af6003c1f0830f1c5504be27285e908a611445e08a3f260604ba0edc05101be048c2f481b31782198443786310c6a076c3b38b2d0726188498183b303d9076e02885e90366198431a863110de28fc27280df02460ae493f80470a5a076c95a846b03db0e4418587a683b7008c99a80910aed06ce02885e901be008c32e86b7036648f20dac39107b209c20d9c62108d504be09781e303b6257a0d8c2770362215c57241b185e24caa0b9c45308a209c206fc39b01be099c01180510bd206cc330863510de1144223845502460dac18889a103da109c0da82b702e60e5c3d3835303620c3a0b9cd77059e05ca0dac0510246037c22a84510366099c188806f134207b43a784470c160dac889839702e20d0c94b829f18d206d42b686af02aa071482f9431102e402a0f6d403174906ce011865d00a217a41cb83fd12ea15ca06fc0df073506c691f914103ae078c0c6835500d624e206fc397036208ec02885e905220dac138806d08a6112494b81b30cc218d403789a1062205c4634874f21f6037c818900b21be442434081ff083106ce0d88271036615ac32e80510892114c03685e906d6002410281ed0715041e083866083670e6c02885e923c2010c13881b18246069e81e890e82e715b414f4085810a12fa097c445054d048e9a1805180a2017c135800481a3259c51f409f804621bc99485390715017e028805f000a02169dd800880c7048409e841280bf0144042806310de017c04f82b301a20f8400283910616243a07dc06f13560c449eb8203259a45943758c2c81a30014437808707220fb459281730f821edc585812f0771027e028800500be01440428391010e1e9c3db817280bf0144042806310de00141c88c1700be0acc0df88a107da048c59283b880bf018c437808500a200141c88c1701a2017c0de82b880bf014404380230082001403f806300be02144378391182e03443bc8459056a2c941da809f2782244422040d184760a440a288a10a3e048c59283b501a203ea0c7c35507561d2a042c05f00c601440438291000a08ec0428397252e05cc0c78519121d063e28f843c82e714d40d9408580a2001404281730a5e4c320b9c05100be11642648173000a0214043806d06d61af44558125028e15b40d8417382660144043806300da190c18d83bb06d605c44d083111d2201ba07dd099147a3e82048c18f0ff1017e02f93bb0729017e028808700a2001407d8391034e017c215806300da0dac4378309012214d427987b702e61d9c36e8c3f05321474280801d103105ce7158173181a0e2a184c06310de03ec5928051000a0e440d3805f08560a4460b8475091a138c3b3855f11421b7400e829906121402246c005072208ec036836b0a3e0c4421f89ab04060ccc359838b181a31a223ac051000a0214011805f028a24443bc8441a7c606f4410433386663f0207dc42b01f6147c02880050476018c148843d82e2432451e8fce81f70144002808504ca018c0d1839700460dac46f86c501f505ce18889ab02e631a2209c39726b2538a1eec6770385018e028808700460df4031439580a2) (q (ReplayFast.packedGroup 6 0x49ac859a8247016c0a2851f0176049c089845102d2099c11d836b01de0a4415e8123035613ac8a1818e83570b041dd811309921a620c7c9a9147a12fa091c12712ad02ee09381130246016c9f180bb024709c481e831a8177049c9e7939300b609c410d80bb11b606ac9be40bb84e202ec02d81430246075c327818f072d075e09380bb04e24e4c1cb83510e09048e1f880bb80b6048c09382c1024e016c05d8145122214dc1f394bb07c213bc3b48271057a1714a62814e8177049c8cf93cf2726016c05d88db297606ae071813c8177049c15e827100b6050c05d83e3072e53140c7c359050d02ee09382bd04e213bc02d87690a5e15dc1cb83ed01760d649da8802829f1d2c1ac8602824f016c093814f03564cc4028414f80b606ac093818f04ce016c0a78045019a11cc9ac82bb03a64d141cb83690e661cec2c391a70849049e02d81ab024e048c02d412780b6049c0d5c1bd0f39049e0c7814f00b60114066847311624d64093845f05c609c415d8607072e453417481d30b21063e0a7801f00b60114081810b1256075c0f980c31339054641f8c4c829f016c0dd892b03761e7415b8291028a147c156823b029e099c2998169066610642578799094a3da20a7c1bb028a14cc230411b8c2204d436e410788a20142057c52b0946029c36e8611026a27ec5cc8909121a2e6c3ae8f1118024d3420e872b015e1aac3568151029e191c322914a80b7016c04240a7805a2e5ca1f8bb880b7041c31080a700b60e5c1a7890e80b7029c083805b022611440258621279e099c1cb883b07d625a448784710519029e083805b0226114422584eb0c42014415e9143014e0e5c94b890f15221ca40cb8b1c814f041c310805b022613bc3b4845100a20af4339861f279e099c1cb80a712d20a0c4ac40a7872e1da49e783ed04164df419e80e3014e2ca202dc1070c32187c310805b04ce046c0e0818f268a0b8c3fb839703560d3e1aa86b0843f00b410341ab87d212f406083690e820a2c0c2868e831f0e5c081810b031e06ac1a9890e831f0e5c1c183e88237509c02dc469020e188408d8267019a0a4411d8397031e0f8c10f834f121e225c38383d90b1621fc58e84d700b50d3e548890e843f040c085844b28ce243c10f834f0d35063e0838621072e11a413382b1019a0fb43b4855b05c64d144b4818e8ab70e5c081810b07070e0c4874469820e083c27782a3268a0b8c310826724d611a20c7c18f0771046e083862102360e5c004890f06aa0a1a08dc10704ce11449a28447023618841718469856203341cb83ed12d20ee4234821f0d35143e28785788a0b1994319864c898f0d443d34107921e041c138893708bd0f6644a83328387082c6f381c286fb17a402840db8bfe036a115c52d23c1041e0838084834f19742f4801f1231046616e8be8820f04648ca84ef02320adc028827127264f3c2f480d107220d6427581a7179e041a068c21b00a217a415980d1002e236c1cb837d0cc221bc1f68d67045503461ec82390c0a03421e3c77d04e1069e10d80510bd20acc1cb903d045e0d6406083ed0e321c4c32e869282cb2a9431b411989de02141dd81190216040c138821b09d6069c0b280690c0e110c3c283f112fe09c4264903d098d05960d381190216117402393f307de05941cb8b2502ca09c44a6899b0b7616f43b18b11271e4dca0d3c11904e2069c1c883c7019a0fb415885770732064457483ee878f0f8c2f6890e834f069c13841d596f22e7416e8bbc8233046404241b580aa436a08cc271121e40f40da87fd005a1b241e384a30dba03bc2828119026a18449be85670142075419c8a4e878f1b743048139023106d6138903d078e0e9c1f68def161a1d8c0da8690898f00b458086a887a31ae491e43c7857a4f3c9c9827104164df41f3833701c6171419e86790b7623844a683590ab61d2a1dfc5d3078e2b3c1df8ada878f0f1c1e88c28893f00b430884a3093e202440688370f46131c8cb8b6905ba2e1a19fc9450cd60cfa308c02d0c222ac236ec02d14a5128e01684a28d83102402a876e84530b0c02b82288d7b17bc2fa9006831f00240c746b389d62ad234cc18327ae1a6456c813514e9182601686088d6301ec14346a994b22ee45dd93e917311a669eb8ad91896528453a468f805a081c7154679866e480a339c051233d19b6444865112b9132e65584cb199d195637a87650e3d17160718a168aa318542a888ce897f17144d48487097d194e3e38fa8897f382425f453f8bba14fa320c6f51291184e3c39166809f013c13a4611955e2ada304cb6f176117e61a38e2b092a0c8644290611faa0c847ae416982d246222fbc21b00d2009a0f6c01f03d917663ed85d10bb243322e9cb8f15660f045c2459b895e1e646978e248ab7166c3b440a58ab602922dfc0510579168628889488b0f1ccc358457d8bc21db22b9c9bd15a914fe29e8fd10bb23f4a29ec5d70ba617447ea45239c6a38a41918e5e8a0b441c72c8fcd10464372280d1090646416227ec3a71a262a721abc69b279d081e4f5857d06ae2ee20c5c18b040d136614182ba89ab06ec504441b91521a3a0e8c41b03a10ca61b7832915e2327462489e31511131e5c18b8f24522e5225fce4f1c96124c70244bb803a141451c44b78fd2258a246d297131d11d6133895088b3) (ReplayFast.packedGroup 6 0x7c13388d5162e1b643c48051072614b448d40bd80d21794388871702e6234438e801f0ae215ac05e88890a0a1794a44808702264af411c83050f3a1a3a05ec71d0e2e01a42f281730e22234400f80870cba1e2445e8b89244e044c17182b5018a46bc163834c80d305cc043838300d2117c13a8a4080d31c7400f87110e2e05cc46880690f12197c32e8383010e13ac13a88d112da52ac363408194e252ac2ea4069810e02f422e80bd11121c7438b8173003e1c4403482250432234404384610d66020421e86c5047102f644485710ad61c741c185ab02e6007c2f484270fae36e432680bd00d211141a782ef214212a41738206817b05cc11282190e2e17a433280bd291236e41c187d70a5a14cc21385ab0e3a1c44468801f0ae204fc33683050f4d04fe3629283027d05ce0b983850ae2159404382e504da190c043800103ba0fec4b081ef138e132405583a1292e127a1d0c08700020ff498d42e582ea05ce38b81730742197c38e801f0cba22f417243a182e60e1438b85650e22021c028839508a2197c32e811312c20e8446a88d90db216921cac717051905ce04382f700a200040b98960870b0e541c282f7810e09b2177c2f7077e2ae417784cd1e450b9e58182e725590e161ca871d003e0e142d5851f010e059c1d6934302ea090c1488a82870b17942fd8689221e05d49858384875b1c740ed83958e2e021c1ca800107fa0e5c310828c872b1c5c1ca808700a2111c1464395a60a2c5c1c1c71706a7021c146434f920a46ba19ed1cd0d990be63b187ce85df245c1e683bd15990b960b385888557149c47a425b893642ba118c02d04a61db20f1c0ef05221a6c026876c826300b411882e481bb175c34681c680eb175c12d805500e9033e3c582aa816f19f42e8802d05f2169c20f4093958e1c943d785a70c19020e05b801d11d1006e0e183e700be006c108908d0bb2020c049947e8107084483783e70522020c7528093837a06e2041c703032a020c83d928f03c64052041c09310ce492c920401b80be070c1f3801b14e21d8c376401b8ae2070c307856f0a82059c1fe821103860f9c00f8083229a033c09880ab019a031c4d681e70cde0bbc036801b01ba2512177c27308ba473c38489448263017c6c4408380be0f9c04183e7261a1e9c44b813110e614641408aa30bee4a5a067c3e700be020e06782c080fb1fb45428a8c80bf0f9c0b880cd00be256c105808300fa1a5a02fc171010e0bbc0b883e7019a244400f81c30cbe1974108805f0dbe15a468c898504ea0f9441381670d2a31b2177c171019a0f9c174c01f10f90846174934305d205c406683e7042215c498b94ba85d30f9c16083e705d1070e1f381c305d306f404242d7803e1d8c30b861d0fe1070e1f381c305810816a4e93ea8387197432f81c307ce007c10280cd010e52ec0f7800101ce188416b87110e2e27842ea869114e240d2102c3e70409070e0e180cd08d5070e1f381c30bca0b020f4c1710581070e1f382c105d25244311850903860f9c00f80510e221c5c2ea81e885d30f9c00f8d890cba1adc0e1805125cd070e2b8845108aa179c1f382e905de05c49a981c285df179c6c482e9819e4782137c1ef0001078e39e924b0b8104369e3808183c60ba42f2826f232a4c740868105000a0204465808485d309bc33387170bca0a3698e80010b6e0e6a137d19503c617940e4810d020a00141378225043223cc0ed41e3a78e17a42f281e3015606f40848d0d0519078e9e385e51166078c082828d839200040ba41e38cce4f1c2b881e3179e22cc1058677021d078e9e3820b0b72078c087876b000908a62da85b11122359a0e4c27502e906ae0d581c8841305f42a7416391ba058a0f8c1bd0d09075e0a9837108d9072627484370392498426241cd8d5e1ba427a853b105e20c441c8851039a45ca0d5c4e9086e1cd438641a783ca05d20d2d221000a044a0c7c39508c1061e0de892a824f15bc9fc412397ca2f8c2688bda823311ec52340fb964e227a071c0e303e23122071c2091455037e08c8ca081b317d411440d1810e481205dc74b06aa23aa01ac035207501d60178074815f1af49d890da80b70bbc29a40018176044c02d8001015e02ec0de804502860364028862101f6117a05dc05b000202bc07180bb003e0344091820b0722037c32883c68247000402d88b1015e038c05d801f01a2037c3288391047209c206fc05106fa0ae431a81a70cc10346081810b1256069446486a704e102ee02d8001015e038c1c880bb01a2037c328820b078d038e30e86d90db6114405e80510cc9037e02d80af000202ec06883910cce1c6445883ad04e10346000839127264f3c0688270815f000431080ae817706ec49540af80020ed40008467015e000402d87c3164a2524561853323ce061c48884eb0b2902be05781bf00b501ce03987bf1add02be02d80011256051401484eb0a5e4f3c138872f08e900a629981448003049c05d811308a200042f280510cca199c1cb871d0e2e037c18d400180b602ec093811308a24f3c9c9836b0002082c46d937d0b1a038c01489570c3e1864251802d014e065c8a1883d0902120c2e3813d0ad24f8c0598b8b096d00a609380010e16016a000c05b0176049c089845102d21324305823b06d603bc0a2851f0246255c01680af0052))))) (q (q (q (ReplayFast.packedGroup 6 0x22cc4654123916607ca083c8b32956238a076c32f1ead004e459853701da004a079c5d708f9038e4598087027d037e0b882ba8097109c02540b9805a26244f8408f81be02e417384a3011e041c44c40df817203cc06f408f811e054405c942d0eb609e205cc2e701e6313c3fb88b3189600b405c808f0012054417380f31792060c0f381231102038c33e8c4f09460e0c04381732119038e62580e30525048e53a88491066107c9f58c4109920b243ba842b0675038e0718c4b0ce229d449f893b0d5a1aac3578c4505922c0c6208f11288a0814420869f101e1dfc31484a681e7023c38180f306521c0c047816d09460b9c52a81e7019a048a0b6c0f303060b9c0478151094650b41c69449113203341e793d709920692079c2e709de0b9c04781510946021c08980ab019a03cca168201113210441ea90010fca2c743d0855f033e05f432c40f389460b9c0438113019a03cc56c413787d6143c2a3412385ce02e4043826f211d03ce381808f14aa079c53a81510e9e06540fb81350d060fcc7ab8c0f188e30444898144811f128c17380f3020e048c04782dd151604dc64881550b0603cc100837f09460fe45798135079a05340c1856b028a3caca41935b07c61c843c88c370faa05ec3bb82c5074905360aa8761290504de07982e7017200063b1800081e70b9c091808f05ba2a2c1bf8ca125761f8c3f2879510921e8440a80f319221ae45618183026e2bcc91b830f111a251a09bc2e7094602e4066820b010e271c08993cf18fa1324131854881e7023c09182dd1516328495d87e30f2a0f3c1da820106fe05543f4818302de520c09c8af30ada321a047c123189629d40a681830eba12345818c41011e310c9ec884510821e54415880f03ae129c5648c1108c610ac0798c4f078a287c61384f31ab2339c9dc40f3829a060c0478c4305ce29d4625875d091a2c0c9ec88450f2a075c60886bb01720e4462081231082203c564842b09461d8c00d8ad9067a309c1f186f5132603cc6228aa30c26180494240f3916603841fc80f302ee021c232927d0d25023e2468c41029a2c0c62581830eba0b9c091867114ea02e411d813715b2023c9e882b91821000645986b90dc2021c00041378246123462080e1029a2c0c62581830eba0b9c071867109460fe404380cd14ea4f3c17483e1184e159c623936902fe10ac0798136811f313c07080e314ea24ec0778ad906de04d42cb82270a9622749b48801184e023c2318c4702ee05e437f8ce7153e14bc79a816d006e1b02246c2e70172188404384eb076e117a180c00f06022b9a0a6cac305cd04de2898c4482472f241738a61005a2db4561812306fe1232091cac3010e2f943af8a610992048c9a2881b026e2af40a68bde891b02e4459862105ce021c2468be90b560ae409f448d8da22f8a139c8b311b22344139448383de48e212ac2550fb10926898912704910fde00f85cd051e1be41fb447b80924d6223ac3e30ca911c66218c650c92318221ac77b1f250a5e3f789dd058107e614b8878838b07e40e2843488db2094260446980aa17d41239310867f06dc04e8553265a04ac05085c3067d119e07e89cc887b021c044407380aa01ca041c5530682020a20fc4d127d510760348666848b2c3c29691e1001a003c12243fda1d6124c76783fba1d6123c8628149a1d6122c87b804711660fec7a9853302910fee7e58339221105260de89270291061e459818687d7003c25d40fb882e03ea0c6c18d15010f960f7880a87af0adc1eb423f847608fa165c03f05950ede3fe82748753176c20f4215803e08521bcc8b312550b4e00f87f080e3199c277807085730e443e442b3858207bc15c41078ade03341f382c1020e0ae214bc4cb09ae0ea210ec61f05a507e60fb81f903f626920f7c21d010e041c27781ee843b041c33383e524d504fe0008392820f021c083863503de276c09f8db883df0ad408941078c6a0f9415a81070cc222e41be808703de02f41bc410787ca0acc02f821d0e92021c27580690c02041c14b8001076d041e9dd810716e90a5e0a2839b03b5087604383e5056a197c10e805f03de02f4000939304da17f414b84eb00d2450c38b88e3129d08761f2865f056a18d410e800503de0fac48c861512610fae1cd83e5056613721f2c10d1b710f1e1be8660870705c404383c700a20e0c22883d980d249fc0894383878e0e0c0b843c781720f1c310823b02e2021c14881e707b20adc089845113e10f6602f83d9028a076a1ecc06902e10f1e0b8808704ea02e21dfc14306550ed61da875f0eaa32821dacc4b0ea2313a1d6c51f13210e8619c90cc870b0b0453482bc82574cb42a985c30142146c9b3812a816f126c05b43778476001206ac03f01a90d3e31985530f520d0400e851b11d216d438b9328869b124c7a242ef9166000205bc031016d062e0c589aa85cf4ae468489d885cb15bc4e742c7916e0da406593ce8433123428c418987c206220eec1dd1c3e3e547c787dd1ebd07762948a3d1c76121c7ec417380020e6a09fc5e9021a118205ec00104e90206073837680d31c4438e871702e6234403485e5027e020444494891b723e2c182812c810301a40b9813f017a1144275871d0e2e179438888d1003e147c148865d0f1222f45c4823b01022a0a09fc22504321c4438b88d10e3a) (ReplayFast.packedGroup 6 0x34c0b887ee855700b433f84668527112c2a142638932023a120c495011d087e96382d0842318b406c41f195d63f02067c0cf01da198a067ce1f26ca3832003c0f70bba00d43b687b3000e033a0f5cb3b14e1074e41b83aa839b17f42f28304837743d487d85251e9104de09b869a8373147c0f58706825b3ba42938fce821f0fb41d383f08213101c20490b0820b402448e90dc820302740e984fe81db0cb407640f181aa0a6c99e82fe819340f41b940c386aa0d74136400380060732059c00301e1019e0598066817b0cac57340b3803602cc1f3806681670214059806707ce06f4160406780ce4f1a059c067016608449e340b380ce01449e3406780ce02cc08180c30192042406681c1037a081400f866f017a04fc2c392e714e206e205ec1ef111204b43d340b380ce02cc108845108a602f2059c0670ade04042b48571037e04149be82b30142039c059810d832e023a059c1ef11121c5c388889301664d4414a8f8b05de0f4c0714105820206fc00f857100ce001408282628203019c2b48571010e4df49c9895b01422f3c1f3808f0dba182409c832481630e3c0474067834a03340ba80b10202039403380c301920bbc08681bb06560c4a086c0cd02ea02c408082ef00ce2bda068c10104e102f605e81748163082c043811680cf082c068856f034a033410f403b805e090481d403789d2158c2404003806e347c05883b10076114c033851f00063402033c3b100ce042c08181f08007043c1d880670076000c6fb85850b02160c6f9867d05263784343810d0b3e371a149c53109d632aa087c3b1007611446f6410d807611141d84067876200ec229845100ce44d4222810d08de3412086c03b0762019c89a844508a20ed468a8dc880cf0ec401d87ad08a611446fb8d011bda358c19a85ad1b4e0a449df403b9b66019c1d88df7021e3404018810d1a7e00ec43182ab1bc21fac2a9913522da0ed42568dc6821b34040188df710c62b8c6f0403b800637dc6f98d3f1ba200ec293810c821f019c6fb810f0a42149c6f08ae31a7d043e0018df30762019c0848023007e37dc1498d3f0076218c0868de1021e3742149c03f037a0ae40a0410f858a0a6a086c3a522ba50e2033cd1f006f0ec40018df3006e111422884531b8e043c6f640379b66019c2258dc7006e0f143f5913500ce115c1da8d0080cf37b46d9803700ce0432087c5591a0104366e3810f0789019e0338df70bbe153400185850b0237cc6e8849b095a154c63c40679bee00dc4318de08007000c68f806707620a4c319810c852737dc1498db30bbe15346e84293876217a40338cfd08a211146e384530b0a160c149842f0862015468242938bd21fec403840b1b7235f213dc7170ccd0436086866480cf000c03383b1052618cc22285e908a616142bf817109d613bc9e78971080a09ec2a4429380ce37dc00183b10bd2114c2c285810afe05c4275844509de4f3c9c98971196e10148dd87f90612144c2868789195210a4660425f834a05c2033c3b100a2366c0338ded061e0ad4047849100ce01441498df70b0a15fc12f86cb05ca0cbc6ab8d530c6612b423f85ab195a157c660430f80a237dc6ca832f1a9d019e00182930b0a16042bf8171010e13ac22584ef279e10146548067196d0b9658a842e856b000c68f4293800637dc6d98d1f0a420ec428f808f092237441498de0821f46042174003821e05c42bf800302120ad405e874309de000a15ac003021e16142c0857f07060ad42778cb6856b0ad4087800307060adc22885e501960314066928509de007c2c2857f080a32fc57c8c551876112c335854505ba0f0428191d924ee0a72087d3c70cce0f5c087802d05ca0c3c6a68a371a610c3e2b585810afe15945da410fa78e000c6fb86670afe043c2b580a6821f040c0858585021e0c3c276802d17510c3e2bf830e821f043c2938d3e87af01a493f40039bee0f5c2e4833500050b962c0857f05c90ad601682b503de15fc4e582b52886120a1e7c5d114ae45da1e2c5db1ab90ed62c285831c590e962478e40871b00b4129903a846702f4119438389d605c21b7c0590e5a059a04bd1c506da025c1b78447011e0e341c18e431c7a1264701438d9f2239dc24c8f968707423401785dd046240ec00380550f6641d40678e9e86df28c405c436d88a251fc05c434f87fa43f20e8c1d120d10bfe17f82bc867f0a745d2433d80a20b0219dc69d1eb10ca61bf836d14d90c3e0168bae84c7082c3b5810904c50a765e68bfb0ebe298c14e8279157d0a765e6830f17f20a745fd8a6304020dfca728bdd0fc221542b78bfd0f8a158c5fb430f853a2f34531820117f60dfca7287e51092141c5ee429d87762f3430483cd157e033415941d7852a1bcc0eb410f853a0104022810e85e70f0c57a42e784da05d2164c9950592241c7ab42c986462162041c8b3010504ae459812a827f22cc09f42c591660cfa15cc8b3124d0a4e459834e817b22cc05e4173916605ca0f8c8b303e102ee45980ba829f22cc0a7404f9166013a143c8b30aa109be45989c884c722cc1ee422791661452102c8b3128907ce459863a822b22cc08a41d791660bca0cfc8b3144906564598286832722cc0c9418391660fba0bfc8b311d505f645988e882f322cc4724177916623820b7c8b30b1905b645988d282a3)) (q (ReplayFast.packedGroup 6 0x2b0c176934506ce2cbc02140eb94ae4a4c47740e9820e146a072c2ef00550356538802a817b05ec94e40938bba024a05bc62b01b101a638e801f0e2e02f432e865f117a02f432e8027010e01a438e802b003e02dc2308901043a489c0d280c5125102f601581a70f9502de0f783da811305140cd4081941a00aa029c325011d00ee19480e506e2304a015c03b1c7e021c01593c6806f42340219081005600ec71f848b006e035483d40438076021c71f402b807638fc043802a806f4234752803b1c7e12648c8947e8057023c015803b1c7e088c01b906f08a6010c22a91e1210215b40c3908d0932122c7528c8520f500de015803702e2423201bc417007638fc321848f073e51fc83d809d006e0a6a015c023007638fc015845708a613c48378187211a023ca3f848f007e41ec258809d053613e40e081ad036e0814790906502da19ac337891f063a40e2015d08100a60e2c0c3802b073e023a015c053030e4234845908100460a4401d8e3f0446010c8f0844920ee00ac04480eb098211b407480811aed022601d8e3f089241dc0218053030e423484590810522321404e808100fe0012040c0230cf600ec71f813d01123c8411d80dd1f2500ae029802b1d4a420407c805321161a0401689cd2102014c0c380bc80a700ec71f805308aa41ba029c03b1c7e021c9e3803b1c7e014c846808702e1014e1209080807701b4029862f005a00ec0328081004e4202040c03b20de00b47c9806d0c5e0ffc3d987f30bc6014c264886d147a29bc319932d09f500ee016803b211601b405b84510476420407e844720ee01540848f9280cb41bc8468a8313e2147c4f3848f00ca04ac83d40538102014c05cc02704bd0206752803b21164234040947f00da02e2029c03b211601b40d4908d06da014a0d4c03b2116023c752912b20f6128422889fe80a742040d282aa807706bc3058053211a01b40e481a9039200ec7ee860b00da25ca0e4c60b00da09d20d7d08100763f74305806d1f2609d44028a4120ed014e305806d0392182c0c3403b8be200b4029908d0ba237ac42f87b500763e4a029cf93044a182c03687d300a6175c11880ef02e104ae09584f9116906a68458175052238fc7c985ad0f5e44b42228c0920ed061e0158170816f02dc71f844720ee01540ba82911f2618bc07e81098afa423a05ec263211902de228908081031144131908080cb00ac0438e3f01de112c01384eb08a241dc846906f00aa00c40328ea528fe0f1412d87f504761e340ba829105fa361c8be901480cb00ac228906f004e42342ed80871c7e112c83b8055021213ac077808f091e41ec05290b3228645b40c18625202a154c032821721123f744e1824708d217d43de8d2f0f7213dc2d7402b8056021c13a402b8056021c0ba908b1c7e088c06680b7210211840c3908d056e07bc05e82e3003e41945b98f930d021d1c47785d703c607b49078080830f420433d808702ea033471f822304c2479c23c8f20816f021c0ba80cd211638fc11180ef0992009c27784eb211a19f41308aad149a2d845aa81f70b26210440780b7088a479c83b89431e4102de71f908b04c219f4264845d08562b24591402b810e422c71f8ea5005611848378027016e4232015cea5211606940438e3f005603bc0138445211a1eac83b41858d360442072c0e515320b7453c4159805a2a52072c29d0511033e2fe8238815302740b882b880cb0194134865b03b20784054835b009d02a632d8bca80cb01948ff4091807a12d2035c08708c1017e88084b280b70af49e34007855e001a026c0cd05d1012e0ac8356804f116402f8027009601a40a2404b830a11640358087004e05dc02f857b0a5e4d0c2bb8a3f0a3e21a402585e512061fe40c3939280970a44275808701de16ac22e82750b9e090c0ee88b111ae2cba013c02700d6076a013c05f02ee1c7401384e51429009e38e817700be15dc2bd805b08b2021c0c282b7009606a40e6806b052207bc07784250aba1bbc0548027009a02441dc87b7019e030c9b040cf819e028c453862f03be04d42be8f568123017c98a405b8c621bfc58d805a80d7061402f8459010e05dc1be805108a211149a181af00d2109c296857710d228fc99480910ff203940f0806b039a131c11941cd856e4e4a0d7c3950af5061622c808704f6061417784410519061622c805f083a05148ca81da80bf061422c8087019a4f3c9c981af00be006c437820b0b5607940f98433039a016419b830b059106be22c80cd035e07360df82b2835f116427580cd0416021c9c9817700be006c3b483df147e07bc264895b077606bc13a826d009e073448741af89c2059c1378b730e864f5c4e18b1880bf11642758087099206140288451109605cc02f83c70c62021c1ef80512686082c06688ed06fa0dac177813f0d7623743a682b300be28fc9948087019a082c0bb83bb035e4f3c137836914ae225c3fc80a30e86080c2cc93d703a621020c2c0670ccd05de22c80bd817a021c8d987f709de083c399873508be11842f484e5163606142dd85c70cce021c08982a3008e0314221822b147102f605e91b308b102f63b387650872138404382ef08b2021c8d987f709de083c3998a3f0cce138408982e30546489c06280bd02ee09b205ec667056e02f40ed42b9860e023a15ac04701ae) (ReplayFast.packedGroup 6 0x16641dd884d01721f9c95d8b64827b293447d9461155a04ee0338b6482630dfc52641118b1e132402088ee809b29345618b6102ea00141b590c30fd221141dd8795082a013423c41098b66170c3198538820b27445e382db13dd03ee9d584d70a81038e26d89ac81b3009c22c406b805a017a034c5dd0499014604381728087028c09a88a6804f021c01382e300860144043806b004e486c07d806904ea17a451f81ef03da03640668985144e16ac12b84a90e0101ae01380fb00d501a6021806880a3010c03486668087010c07180fb010e0bbc49e839a8087199c04380fb004e117c0289343010e0bbc082837d1782290402884e50c96009c90d84d3010e03ec0214105810e014401383d881f703ec04382ef050a04141eb80d8820b03ec04382ef00a2110207dc0690cce009c043921b09b9036601381a4812b29fc09a8ae480bf01ec04a8bb9020a29645cc80fb17661b1409880d900be1d9414a86f507d2044202fc105173204c406c861101f62ecc52c810917762ef41f8868300be4a245db4131973229640848bbb00ce0a845de40fb97322964100810917761abc1ce814b01f504260ba810514b20e445cc837f0055041604a8bb9021215bc0828b9914b20364088c56b00bd04165cc83bb012a2ee4084856f0c221d94082836b00f607ec1f486f5052a15ac2b08bb1176e04ec0ce879b21ce20dc3f084030a161c845dd82090d722eca084cb99177a02545dc81090ac62edc374856d176229643528b4e821304244e68105012a2ee45618396821318445bf810514b2054c5de836b17321d5494687e30f2a073c07a88f0820b2e645bf8a5906ea00aa04aca5917320dfc04a40fb81f6184204ac7e9012a4e8a07dc067177902563f4806701b1022e164808b065e0252079c213067d03ae37b8166818f031c9e340e7a1f63f0419a90a081bf1e4c0e840dd8d4600aa06cc3cd0c2102fe12580be817b0f0c05e40978c6a025a067c6fd124502e600f85a0806703ec01940b7805e0e32031c01d0601003e007806281631e0c5b940af82c60a5204ac31906623b6a045cf5720ba0c5c16440719162002c1df406581ce021c21b91f523e6116c9b881108083021c07391f302b6057c0c24039807200f6043829a8073001401c8087008200f44ee826b01ae115c054403d810e277404d80d7007a015e8fc80de807b001401c80870082277404d808b01ae0a4411d805704ca023c1fd803d21e240cc806834f0c5a036422690da80af42441fd808e8083277406b829102e2112422a809b011608ec02b82650081015e8488149011d010604783fb21c243c48198211201900f61fd90f10912432a01cc039010e277404d80d705220104002808f007a037c0b884d510ca099411d844d0bae182ca4680af20761eb43d79127225a0f3c082403d810e035c1488041000a08ec01e91f900c900f64ee809b01be035a01cc08713ba035c0208005099202a404784c9013608ec13280df02e2135401c803d04aa04c42f886d48073015c2458ff100723ce202bcf3100723fa2020c0870082015c31480050476035c4ee82910116026c224845300e200ac86b902b04ca03647ff40718916023a02bc449010e010401589dd0136022c06b81710522001411d8265056a1354229805721b23fdc7a080398be200e202bc5ef00ae084481680391e0d015e8018ef9007300e40984041800a08ec0208449010e035c4ee829102e2026c86a907d2052099415a8ffd09aa015c1618f47007203ca020c449007e010404d808701a50106020808701ad01060438291000a2774045804108a608ec83c902721a2099431580d91ff101064ee808b0522190c2eb8005047619ec01582650576135402081c701ba1eb47f98249204901067818f3d016e3bd2008c6390c7a01e2006c2b303d1002e075804900e2014407580450e1602540758045057a0b0403880cf00160e4435d804100920044006810f0c4e2184235811309d60b1c1438950812b03ac02282bd0582033c0058011001a0f8c3b18511298a2372005c071073601c4020817300e201140758049067a00342df86270162002414a874d00a21c2c067800f012a010409981c501720dcc117807101d6012402285bf00a2033c020800b02122b0409e40b9862226841b5860b04ce100497c8c68816303ac024804500e201442df80cf00820d6435f86c3016209c430f8c31021902c61cd8070812b2cd42e18a9c80e303ac02280b900e203ac02280cf0082012400785bd0d862cd41b185fd076501c604a80710b56059c015409580160034022804101d6033c038800f012a08d454e8361279e11aa04ac5c3166a08d404a850880e3033c075804100920114008800d04ea188430f800900e202e415e80b102db18fc08640b185820af431385d5070a1da204bc63f016101c60758045012e019c385807104bd025e067804104ea187c310823b01d6011400681450172025c0b6856b114505b654e82d1279e06ca09ec955011d0426445810c819f033c1cb81090c4201040848049076e1172067c0cf021104ae2f18a6482130e4c083c0590055033e005804104ea033c13640fd805a0752075d3c701d605d402082ee81d705d40208275005605d4016862114190346a03802308d900ce5938e7900663b82021c46101d6044c9a282e3041e048c06891b30e66))) (q (q (ReplayFast.packedGroup 6 0x1d40438173077613249eb800107ce02241f18087005e1594098847e8033023c0138087003605cc09f80750032168401283bb09924f5c03380270002010c03d8c57185e2b9453f82f321ce210c273407b804a0eec26493d700ea009c000804300ce00bc277852b1e220b644208843106e439c03d8a77147629cc5b39229053a159453d407b899213bc033852b004a3c4442088370eba0eec9eb8075004e0004021802f010e006402586bb003a51d45658adb24522b842b2814526020c94447818315be155c14980b0805f13bc29584c9009a3c449eb884316662aa452290e705e5006e03a8001004e007400d808f223a0de40174075810e0392039c46309de14ac0008027099245b424082bf02860eec79093d7085a025409a8f11253e2aea025c15d00950096012802a80870f8c3204025810e0bbc27787428003010c013801d09de021c264802d02ea01ec02f86dd00ce029c101861102361d7404785991086439c179807317061bd403a800116f6264c5cd8c01293202ac1dd9393235e0a2c177911c800300b402f86dd09de029c02180670c22023c03984c902361d7403d82030b32210c87382f317061bd403a888f172605d40128001173501d6506837113262dea039c37f103d010e047801d09de021c264802d01fa029c02f86dd0792080c32491ed09d62dac5c7867101c24da437183f4805f010c790401d88a2021c2b9808708a2009c00e802f00e63f2c03a843480e7009c2288087088a0074017853f01de01cc0528e5680e7009c2288087003a01cc72d86cb0056026c3c0804c80eb026c06a4073810e11440138445003a00bc3648051005602fc365838701da437c03a816500ce11ea017c6c902e6037200ec445004e114404380ef003a441c72c90dd1f9a14f425c802f044201ca00ec451004e111400e802b0136021c077853f0ae601343c093f10cfa02960da8230803b021c1b588c701bd005608e80a509020d040508123002a007405740e3803e1a6c15940df8b5609d438040d58cfa0132067c423217503261bb81f08023004410a828e809f0b8c02740c781c64eaa009d301075e0b7407940038a3e002c0a2814724de2444033812100de000c0638c6902aa03241a589ab041a004c27484e281930dac39685a2818f000c28f800b028e0484063872e8007147c0a2806700de244400589a10e9e03240fa818b040207fc00989d313fa19c42b189f9000606ac63440c98a3e0514033806f13421d3c063813906f652cc21f914d18d1031e005930c818704145e28299020a30ba04bc7070e52058459d821f068a033a045c1bd08e501961968f3480c3002c0a8405782f621d2022c0451bf900de01586210c36185400c80590cea1a244c94017805222a42fe806104721b1402b821b12ea00fc2c387410476005c33a81c305220194045825d05620b540c78477006e1fdc2b58727034500de0478575006e147c07d83328117025c15e4065811e00a445485fd00c208e4061835f00ae086c4ba803f002e19d40e18065057a18fc0cb406592ea00fc2c3874104ba0ac416a8065018e13ac909808a818f13c4052818280cb15844d740618052005c11680d4805317cc00b80570f922e2200bc1c304ce17cc1a880170052243a00bc26723fe018400b80151482196c06c821b0bfa015c33a81c31712252428980791162106c1f194c50b7e4cd42758193021652ac2b281b9136d015e02b826723fe08a40e188b1121d015e015861f02ce1f2402c861d14e101060208c6114360b6c19f404180d6010404380cd12ae010410580cd00ae318454c8ccf03f247b40634041953203246308a9915fa01046658065029a333a032c087153213bc56187f719a2334c357928d07aa0b843f1860b1062096422f404195fa037c667897d008207e44fd404189d6010403240df810e25f410784ef23661fdc399860905464d1409b811281930dfc63040c780ce334a05ec17b06fe07ec1e6815305f60e8c20187210e46103c05e40a98192243a04ed0371375026e04382ee80ff1d8c16b86ec80bb05144968f2080af021c2e5403f804e05c2002c08708aa115c227813d00ae0174002826b013a188430f8619007e035c4ee80a9004601fc6bb82cb01361d942b0856b0e7e03a4383807c8137021c22a8457027a015c02e800504d60274310861f0c3200fc06b89dd053602a404d80991aee0a5c01180c701be0a9c5518363055a0eb428e807c81bf0c3416a84c2818f0fb45388303068500fe2b7856d23f61ccc39880c7038200fc58593870ee6062453880f1060e037a02ec03f00ba09a421e409d82ee015e043813d007e02741f2810100ae035a080c09d010e019c21c409d820204f422b8109010e4f1c0478455013a0bfc4ee409d813a2192080c13d010e026c01f845702124f1c158808f08aa00141358b0b15ee04940808864827b021c22c8457027904ee74a80ad20a5042604384570716113c084813b027b023c22a84968213008c0b8810913b504ee22b80870716113c011800500fe187c30c82cb1a4a35dc0b8801d03820bfc16684d907ed04c62d9823e809b013423541118eb60e045bb404d96860444098804d0e0104c609d82a114990446526804d0e021d6c13c8aac809b2b0c098802b16c204c4026813d16ad01360ba81310ec2293410088ff009a2d74013811127ae) (ReplayFast.packedGroup 6 0xeec1b5804d00120e5c069807f026a06643cf8795032a0d64362827104fa0202026c0d906d60e4403f8097026a0bec0a980bd1e323c5c059867d009900be1f1808f05220eec06c826b011a05a431087030476033c0618079068e0c842fc818102f60244315844b022200bc1758095016a0b7c3ab856b03962f4a046c23b07c6225c14887071522004c2c540878776021c02b809b018a023404cc07f019e01bc19d8078811b0e4403f806f1306243c04a808d0aa900e604780d906d600e4a31807f026a033a043c0ab06d6020406780ff00fd015e02380a50136031403980770156021c99384510c42111c06880cf00f203847ab869d00de0f8c2b580c300f62b4c0608056810f036c04c809b00e6028c03b80870156033c06f839100fe025c09a815301a60eec1b581a127762c943cf879502d601b4138809d0e36053a06fc0c500f2037c03780cf0d3a3d5c070c13500fd037e04d8009018a01cc03b83e30e3605e4487409d87da063404e8d6681bb225c48740c7910643fa000c001018d000e00080028187000406140db8002137a02dc00100b50176000805c81af00040d140d580020a5a069c0010389033e00081b08023004445b40cd80021352065c001036501be000806e8193004446640c580022822060c001071502fe0088974816f000449640b1800222ea057c011108d029e00093c6814b000464240a3800234a204dc00108d5025e000843e812b00045d24089800226b2043c001266902060008c6880ff0004188407b800226aa03cc001134101de0008d7680eb000406940738002035a034c001134d019e00089ee80c700045094061800226ca02cc0011439014600089f4809f000450c404d800227f2014c0011369009e0008a32804700044f4401d800228d200bc00114590046011800180a22b0c00080870226004410580cd002d0046027808705de013c1cd804d010e0aa40ba804f01b200a400e80270576000404382e3072603141a88010804f013452b8a41004d00a60ba801d0562000404382e3009e0e4c026802907da016452b806106a2265a02cc02907da013c1c98001010e05d400e934503fa0ac4171804d00c60d442fe8a410182179c02c4063810e0aa2014c1750ec6021c026806100520aa2030c353009d0166043800108b5005e00b808700020162026c017009a018426b808e80c3018400e804d01562d045258aab0ebe073a030c00109560146028804e80b34d14171802d02de081a027c0870056013c08c8b7103cd013e0278059002e018457784d7009a021c3174061810e2dc202cc0fb002d013e00e806100b2086c1078087000249ac8d3873300ce489c066804f022e1bbc03183ed059d019e0168001041e2c84040406180b2083c043800105c629040f9802680b300ac03082f7000212ac59791b30e66528c02c4061810e0b9a02cc08700020d8c1b3815d0252061202ace6b09323d52022ce0709323962013c0870002117a00bc017004e021c1778174804f0004043811300aa08ec0308059002e021c000802d004e52f411b804510c9018600b86dc80b3016401580012999016620b8001019e09da02ac01702e9012e0678f48806f1784034403189fa0af41408d48805f1c1c28f8219121d007e0968faa802f021c00b80011ca9005e0178001011e007c85d8087004e03bc148845b002e194c52085e3090e1b4a00bc02f003e005c0188291006e021c000839b02ce094414f4037806e007c0008087005e116c00b801d0062031420680db268a032c148807904a20a7c02585cf01d5012e0008087268a036c03c843b06560dba018c01d019a1eea00bc01f006e0074000808f005e42ec01880c5004e005c02590bf112a10843fa87b5016e194c08a87a88097007c0008087297a028a00bc01f005e1c1c00b401f809608ec00e8001005e42ec0668291003e28f428f81448097021c177823b000200bc85d80ef052252f403b85a90f5e0ffc7e04037805e021c0008460805f00bc01b800101362bda01bc001082e033c04d8276805f00040648291009a007c000802721f2000406480ef0bba19f43b6805521ee111c86b401f80023f0200ec0870002044a00cc6bb0c42041a00bc535136d000600e8027002e04340008017004e13ac8a182bc802f000400c82b1002e03341f681030216018400e84ef010e15dc2bd8399032212740c1804b011a08f200dc93304e100660008103019a042c03081db0002040c066810b00c2032c00f80c5010e04fc337818309de005c00e8a92802f006c000801906d600bc0b3801d010e09d400b826c803700bc00c80870002059c1b594ad006e012c00d8027003a4d841b3836500b2018c81b869b166901660338071289900de00c836b004a29c200dc01906d6009c01b801b14e201fc02c401b804e00dc03384ef05f2009c01b8587003e0064033814506d6000400e808702ce01f402583650e0e006c44b4037803200bc1b58167010e1c5438d8273006e006453886c50e82021c000816706d652b4025807d00ce0514013801d09d60bc400b861f012e0d8201bc009032900be00c836b004b00dc2d5401989d6006200dd36100c6038a00cc001004e00648a182bb0032450c0128001003a021c00d8763005e04fc35d81d713ee16fa017c3bb00020f9c1f1808f09924f5c8a180890aca01ca00dc0250032)) (q (ReplayFast.packedGroup 6 0x54c069814110b6020400d806d02d61e443e681570186010c141806f01924d1c03d4009800a16ac004800d000600fc00a4009800a003401f829101360e4411d8535063e00243db801e801b00340488533001b00142d58085000a026c01f800d08a600241c8808f00620c8400e84991c5500360478005013609c401f80090722003c1f085ed0019003e00293bb0012026c1c8803f011e0034012810e801b4f9c1908b07003a00342ac8e2b088a3972002c0cb00560014048800e802b0064020401380260052007c00501620052002c03f002e001402b82c0800b002401f8017004217ac00582bd07360e5c0478197037e001431f8141017e003a010c533002f02140048291007e005c15e839b04762cc400fc03327ce0d1c00e80230641005e01f8009057a023c00f809907c2005a00fc03f00120af404783e3002f02a422980168007000c00f401d800619a200cc00327e100560018ee88023000c020808f002a3f32006c00d0932000c7e6400d9cfe000e001809a800b117499784608007000c008800d0476000c002827501b20334000802b062a007400c8e97117e416a00ec019023d0036033800380320c6c00480d9001a000c016823b0032001400e80210796148c07a80270256023c24b844b21b9009e00c84848043003400c808f0042126c2094021803212ba006c4230019007600c8500801b000c000801927cd000e0068057000600643d3400d800600340534003801200640028419003a08ec0108005005a35446f187b30fe6006403f800310e212ba010c423003b08ec06c8009005a00148898de30f62460c00c890b06423d5c33e83231cc602b4049869d0cad004600880198136006400e80390109006600c8001000a09d4004801d814e0064000800504ea09c41a880d90061006600e812501b200640458074803b021400cc019037e01c400cc0190012019a00cc0d900b623e429a8707012900460158327062a40fa002c01100ae0364002807480230214002c0050846019c00280d9000200dc00893e7064219f44858f57064600640048e6280330c8c0168377006a02b404987b10d3a288a008c067000a002422980d9000200b4008805f074e0af40478017a67a226a008c0c706723d2a002c02d06ee00440028a3d0a3e4f8a002c005095d00464878005918603640168377000a28f404e80090f1e22fc17a4005800a002400c4005803203640028011002e01aa00cc0650055005e0168377074e16fc44b85350e0e01040088021267a0062008c0290cfa3ce419c910a8003026c31080cb005600042288417005d001e05f80108003000402b8009010900060008049000211542288447014e179c043894120be036414880070a6649bc29186cf05523f342be910a800f19fc299926f00820aa420980511cb6001c7e7400188aa114422380a70bce021c4a0905f01b2000404f8263002d000606c82910002442c3678fcd04a615f2000c90f0cfe036415e83a7059a018c000808f228612643454001804e1a7400e8001018100be7e090fb01ce0ce4025402580f21d8c1f1817e802f442c70b83391c510056324808c8003049c01d8017002a3c8401780250002114406c856b0eca1c1c3708083008a0c940f3404581b215842b5856f00e601dc23a81eb0a2d00ee0178017004a000422880d90ac216742b587650ade1d04383819f02fa028403b8052805f000406c8025002e023c01784510076002436b403b81b2005c2b5856f0caa0174795402f802e15ac790807d04fe00ea012c0150ad616ac06b40158ad6035c0478079001200042b585610eca167427480150ade03640098088803303640cb40178ad615bc0094001811e15ac012856f005e036400b800100fa00ac1cb80190012226c122914d20be013a00cc56f028a0212000c0170ad600942b781450ac200bc06c801928a60134000802b001205140dd812f008a011c07b80b6809b091444d8077229e146a00cc56b004a1d942b7856101b20064122817d00ee226a00cc56b0ade051400b80010056005c1cb856b0ade0514042890f06aa0652000c0010375005e3b280170b560064370404780aa06ea00bc09b0c4215ac2b7814500263d5c04d8391009a009402380790e2a034c2b080d90eca0f449dd8f4b044e01ac1c48475064602ec00b813b01f2398a026c56f0ad6051406c8041010e004c7a5404780f201cc0048046804b03640478497009a01e40048024809b15bc3b280d9005e15ac2b0808f092e0514230845b0bf6013417a8707112a007c34a84950e6d013603e804d0e3e0b4c378861f22920e6c18340518d42009a027c05900c20144034839d009d01360208009009a01f426d825102b100be2b7856b028a028c017809c8147158406c808f00b6364444d409d80ce00ac4908ee880cf03b40154023893619f401183a880530e8479b40238b4e0a9200bc0170052019c1a4802281230254001807e811b01049a0847080eb0b040534047808e1d8c1f382b700ea1b8439c85ab16ea1ad412e80ae811339ac1a68f54810f188404d407981b202e202ec4cf077a0f345684057837a0312026c08900b900f6065802a80730494045402f80e6002406c80d48013070404d80c500e6028c0558057010e0f8c0178009049e09c401e8038801301cc04380a3018a026c02b80ab005e033c1f180c302f6) (q (ReplayFast.packedGroup 2 0xfc0de870a80030014043800300160014000803f0736099c30f807102860e5c003805702da0af2001c085007e0024002800107c2070c001801101ba14d2004c085000a000404d8621121e004c5488098800b00142d580090122002402b800501360024006803f0bd60e441b5800b026616fc03f870b012e) (ReplayFast.packedGroup 0 0x29c0028001010e00f2000c0030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31999 : (runProg 6 (evenMask 217) (s31999,get4 s31999 0) p31999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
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
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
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
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h44 h76 h82 h87 h88 h90 h96 h100 h102 h108 h110 h120 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31999 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,Z7380,(R u1 Z3 1)⟩,⟨(R u15 Z764 15),(R Z4858 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u24 Z1624 24),(R (R Z5496 u87 87) u120 120),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2633 113),(R Z6714 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z179,Z3863,(R (R Z7668 u44 44) u108 108),Z179⟩,⟨Z1057,(R (R Z5010 u76 76) u96 96),Z1057,Z1057⟩,⟨(R Z1919 u102 102),(R Z5795 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u24 Z2878 24),(R Z6914 u82 82),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z380,(R Z4244 u120 120),(R Z7832 u122 122),Z380⟩,⟨Z1273,(R Z5187 u120 120),Z1273,Z1273⟩,⟨Z2110,(R (R Z6011 u44 44) u108 108),Z2110,Z2110⟩,⟨Z3175,Z7072,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z645 79),Z4668,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1407 26),Z5350,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6402,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3357,(R Z7218 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3699,(R (R Z7448 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u26 Z875 26),Z4889,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1736 u36 36),Z5639,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2693 100),(R Z6753 u82 82),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3986,(R (R Z7713 u44 44) u108 108),(R u65 Z233 65)⟩,⟨(R u24 Z1088 24),(R Z5052 u76 76),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z1977,(R (R Z5815 u102 102) u120 120),Z1977,Z1977⟩,⟨(R u26 Z2981 26),Z6974,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4358 u87 87) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1296 26),(R Z5218 u87 87),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2144,(R (R Z6084 u44 44) u108 108),Z2144,Z2144⟩,⟨(R u63 Z3232 63),(R (R Z7113 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z4736 u76 76) u87 87),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1464,(R Z5383 u102 102),Z1464,Z1464⟩,⟨(R Z2505 u108 108),Z6503,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3456,(R (R (R Z7243 u44 44) u82 82) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R Z7587 u122 122),(R u65 Z63 65)⟩,⟨Z973,(R Z4921 u76 76),Z973,Z973⟩,⟨Z1808,(R (R Z5717 u96 96) u102 102),Z1808,Z1808⟩,⟨Z2750,Z6826,Z2750,Z2750⟩⟩,⟨⟨Z273,(R (R Z4078 u76 76) u96 96),(R Z7753 u122 122),Z273⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z5096 u87 87),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2025,Z5833,Z2025,Z2025⟩,⟨(R u127 Z3061 127),Z7014,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4520 u96 96) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1314 26),(R Z5264 u96 96),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2230,(R (R Z6152 u44 44) u108 108),Z2230,Z2230⟩,⟨(R u127 Z3257 127),Z7143,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u110 Z717 110),(R Z4775 u102 102),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1503,(R (R Z5440 u87 87) u120 120),Z1503,Z1503⟩,⟨(R u113 Z2533 113),Z6571,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3517,(R (R (R Z7273 u44 44) u82 82) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R Z7632 u122 122),(R u65 Z126 65)⟩,⟨(R u24 Z989 24),(R (R (R Z4957 u76 76) u87 87) u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R (R u100 Z1870 100) u108 108),(R (R Z5735 u96 96) u120 120),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6884 u82 82),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z320 15),Z4164,Z7794,(R u15 Z320 15)⟩,⟨(R u24 Z1193 24),(R Z5143 u96 96),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R Z2052 u36 36),(R Z5861 u120 120),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7043 u82 82),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4552 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1388,(R Z5307 u120 120),Z1388,Z1388⟩,⟨(R u110 Z2377 110),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u63 Z3274 63),(R Z7177 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4811 u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1534,(R (R Z5476 u87 87) u102 102),Z1534,Z1534⟩,⟨(R u49 Z2550 49),(R (R Z6655 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3615,Z7343,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R (R Z7390 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u15 Z768 15),(R Z4874 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5504 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,Z6729,Z2645,Z2645⟩⟩,⟨⟨(R Z188 u76 76),Z3873,(R (R Z7673 u44 44) u108 108),(R Z188 u76 76)⟩,⟨(R Z1071 u87 87),(R (R Z5025 u76 76) u102 102),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z1925,(R Z5800 u102 102),Z1925,Z1925⟩,⟨(R u49 Z2921 49),Z6929,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z392,(R Z4269 u96 96),(R (R (R Z7847 u44 44) u108 108) u122 122),Z392⟩,⟨(R Z1282 u90 90),(R Z5197 u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2116,Z6030,Z2116,Z2116⟩,⟨Z3199,(R Z7081 u122 122),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z656 79),(R Z4684 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1411,Z5361,Z1411,Z1411⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6418,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3375,(R Z7225 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3708,Z7466,Z35⟩,⟨Z940,Z4893,Z940,Z940⟩,⟨(R Z1763 u102 102),(R Z5655 u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2706 49),(R Z6762 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z244,Z4002,(R (R Z7725 u44 44) u108 108),Z244⟩,⟨(R u24 Z1092 24),(R Z5062 u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2002,Z5819,Z2002,Z2002⟩,⟨Z3018,(R Z6981 u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),(R Z4426 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1300 26),(R Z5236 u96 96),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6102 u82 82),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u63 Z3239 63),Z7121,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4747 u76 76),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1479,Z5390,Z1479,Z1479⟩,⟨(R u49 Z2515 49),(R (R Z6516 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3463,(R Z7250 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R Z7596 u122 122),(R u65 Z70 65)⟩,⟨(R u24 Z977 24),(R Z4929 u76 76),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u100 Z1848 100),(R (R Z5721 u96 96) u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2767,Z6836,Z2767,Z2767⟩⟩,⟨⟨Z284,(R Z4096 u76 76),(R (R (R Z7762 u44 44) u108 108) u122 122),Z284⟩,⟨(R u24 Z1136 24),(R Z5101 u87 87),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2030,Z5839,Z2030,Z2030⟩,⟨Z3071,Z7020,Z3071,Z3071⟩⟩,⟨⟨(R Z510 u90 90),(R Z4532 u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1356,(R Z5277 u102 102),Z1356,Z1356⟩,⟨(R Z2240 u108 108),(R Z6182 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3261 127),(R (R Z7153 u44 44) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4788 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1509,(R (R (R Z5455 u87 87) u96 96) u102 102),Z1509,Z1509⟩,⟨(R u113 Z2537 113),Z6591,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3547,(R (R (R Z7278 u44 44) u82 82) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R Z7642 u122 122),(R u65 Z130 65)⟩,⟨Z1006,(R (R Z4964 u76 76) u87 87),Z1006,Z1006⟩,⟨Z1880,(R (R Z5740 u96 96) u120 120),Z1880,Z1880⟩,⟨(R Z2804 u102 102),Z6893,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u79 Z341 79),Z4184,(R (R Z7803 u44 44) u108 108),(R u79 Z341 79)⟩,⟨(R u24 Z1198 24),(R Z5147 u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u100 Z2061 100),Z5959,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u63 Z3127 63),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z579,(R Z4608 u102 102),Z579,Z579⟩,⟨Z1393,(R Z5315 u87 87),Z1393,Z1393⟩,⟨(R u110 Z2384 110),(R Z6223 u82 82),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R (R Z7183 u44 44) u82 82) u108 108),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4835 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5480 u87 87) u102 102),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2573 113),Z6667,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3620,Z7354,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,(R (R Z7418 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R (R Z810 u76 76) u96 96),Z4879,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5599 u96 96) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2671 u36 36),Z6736,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u1 Z200 1),Z3878,Z7685,(R u1 Z200 1)⟩,⟨Z1076,(R Z5031 u76 76),Z1076,Z1076⟩,⟨Z1931,(R (R Z5804 u102 102) u120 120),Z1931,Z1931⟩,⟨(R u113 Z2953 113),Z6944,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z401,(R Z4280 u102 102),Z401,Z401⟩,⟨Z1287,Z5204,Z1287,Z1287⟩,⟨Z2125,Z6042,Z2125,Z2125⟩,⟨(R u110 Z3211 110),Z7098,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4710 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1429,(R Z5366 u96 96),Z1429,Z1429⟩,⟨(R (R Z2475 u44 44) u46 46),Z6442,(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨Z3432,(R Z7231 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R (R (R Z7482 u44 44) u108 108) u122 122),(R u1 Z39 1)⟩,⟨(R Z964 u87 87),Z4899,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z1787 u36 36),(R Z5661 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2731 113),Z6776,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z261,(R Z4016 u102 102),(R (R Z7736 u44 44) u108 108),Z261⟩,⟨Z1110,(R Z5077 u96 96),Z1110,Z1110⟩,⟨Z2007,Z5824,Z2007,Z2007⟩,⟨(R u63 Z3025 63),Z6994,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4470 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1304 26),Z5246,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2171,Z6131,Z2171,Z2171⟩,⟨(R u127 Z3248 127),Z7129,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z708,(R Z4757 u96 96),Z708,Z708⟩,⟨Z1494,(R Z5400 u120 120),Z1494,Z1494⟩,⟨(R u113 Z2525 113),(R (R Z6550 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3491,(R (R Z7256 u82 82) u122 122),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3767,(R (R Z7613 u44 44) u108 108),(R u1 Z90 1)⟩,⟨(R u24 Z981 24),(R Z4936 u76 76),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u100 Z1856 100),(R Z5725 u96 96),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2774,(R (R Z6858 u44 44) u108 108),Z2774,Z2774⟩⟩,⟨⟨Z294,(R Z4116 u76 76),Z7769,Z294⟩,⟨(R u24 Z1185 24),Z5131,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2038,(R Z5850 u120 120),Z2038,Z2038⟩,⟨(R Z3094 u44 44),(R (R Z7029 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4540 u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1369,(R Z5284 u102 102),Z1369,Z1369⟩,⟨(R Z2319 u46 46),(R Z6198 u82 82),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3266 63),(R (R Z7158 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4801 u87 87),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1514,(R (R Z5459 u87 87) u96 96),Z1514,Z1514⟩,⟨(R u49 Z2542 49),(R (R Z6611 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3578,(R Z7290 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z158,Z3847,Z7649,Z158⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4989 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1894,(R Z5749 u96 96),Z1894,Z1894⟩,⟨(R u63 Z2815 63),(R Z6901 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u24 Z356 24),Z4202,Z7815,(R u24 Z356 24)⟩,⟨(R u24 Z1202 24),(R Z5161 u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2080 u102 102) u120 120),Z5978,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u127 Z3152 127),Z7057,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4634,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u26 Z1397 26),(R Z5321 u87 87),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u110 Z2393 110),(R (R Z6274 u44 44) u108 108),(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨Z3320,(R Z7192 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4850 u96 96) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5485 u87 87) u120 120),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2598 49),(R (R Z6682 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3637,Z7360,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,Z7442,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4883,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1730,(R Z5607 u96 96),Z1730,Z1730⟩,⟨(R u100 Z2683 100),(R Z6747 u122 122),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3883,(R (R Z7692 u44 44) u108 108),(R u65 Z225 65)⟩,⟨(R u24 Z1080 24),(R (R Z5039 u76 76) u120 120),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z1940,(R (R Z5808 u102 102) u120 120),Z1940,Z1940⟩,⟨(R Z2961 u122 122),Z6969,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4322 u87 87),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1292 26),(R (R Z5211 u87 87) u96 96),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2133,Z6070,Z2133,Z2133⟩,⟨Z3218,Z7105,Z3218,Z3218⟩⟩,⟨⟨Z692,(R Z4728 u120 120),Z692,Z692⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5370 u96 96) u120 120),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R Z2479 u44 44),(R (R Z6474 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3439,(R (R Z7237 u82 82) u122 122),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R (R Z7573 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R Z969 u87 87),(R (R Z4906 u76 76) u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u100 Z1797 100),(R Z5679 u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2739 113),Z6818,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z269,(R Z4038 u120 120),Z7746,Z269⟩,⟨(R (R Z1123 u82 82) u88 88),Z5086,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2015,(R Z5829 u120 120),Z2015,Z2015⟩,⟨(R u127 Z3050 127),(R Z7000 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4508,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1308 26),(R Z5260 u96 96),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2211 u44 44),Z6139,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3252 127),Z7135,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u110 Z713 110),Z4767,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1499,(R Z5412 u120 120),Z1499,Z1499⟩,⟨(R u113 Z2529 113),Z6558,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3500,(R (R (R Z7267 u44 44) u82 82) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R (R Z7624 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z985,(R (R Z4949 u76 76) u120 120),Z985,Z985⟩,⟨(R (R u100 Z1865 100) u108 108),(R Z5730 u96 96),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2778,(R (R Z6876 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R Z298 u102 102),Z4142,Z7780,(R Z298 u102 102)⟩,⟨(R u24 Z1189 24),(R (R Z5139 u96 96) u102 102),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2045,(R Z5857 u120 120),Z2045,Z2045⟩,⟨Z3106,(R Z7038 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4544 u96 96) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1376,Z5298,Z1376,Z1376⟩,⟨(R u110 Z2329 110),(R Z6206 u82 82),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3270 63),Z7170,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4807 u87 87),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u26 Z1518 26),(R (R Z5463 u87 87) u96 96),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2546 49),Z6623,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3595,Z7333,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3859,Z7660,(R Z167 u36 36)⟩,⟨Z1025,(R (R Z5005 u76 76) u96 96),Z1025,Z1025⟩,⟨Z1912,(R Z5791 u102 102),Z1912,Z1912⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6907 u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4218 u102 102),(R (R Z7825 u44 44) u108 108),(R u24 Z369 24)⟩,⟨Z1235,Z5168,Z1235,Z1235⟩,⟨Z2095,Z5999,Z2095,Z2095⟩,⟨(R u127 Z3163 127),Z7066,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4652,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1402,(R Z5326 u87 87),Z1402,Z1402⟩,⟨(R u110 (R Z2399 u102 102) 110),Z6302,(R u110 (R Z2399 u102 102) 110),(R u110 (R Z2399 u102 102) 110)⟩,⟨Z3326,(R (R Z7201 u82 82) u122 122),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z760 15),(R Z4854 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5490 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2622 113),(R (R (R Z6688 u44 44) u108 108) u122 122),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3644,Z7370,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,Z7381,(R u1 Z4 1)⟩,⟨(R u15 Z765 15),(R Z4868 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1629,(R Z5499 u87 87),Z1629,Z1629⟩,⟨(R u113 Z2634 113),Z6719,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3864,Z7670,(R u100 Z180 100)⟩,⟨Z1058,(R (R Z5011 u76 76) u96 96),Z1058,Z1058⟩,⟨(R Z1920 u102 102),(R Z5796 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2880,(R Z6915 u82 82),Z2880,Z2880⟩⟩,⟨⟨Z383,Z4250,(R (R Z7835 u44 44) u108 108),Z383⟩,⟨Z1274,(R Z5190 u120 120),Z1274,Z1274⟩,⟨Z2112,(R (R Z6012 u44 44) u108 108),Z2112,Z2112⟩,⟨Z3177,Z7074,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),Z4676,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1408 26),(R Z5352 u96 96),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6406,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3359,(R Z7219 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3703,Z7450,(R u65 Z31 65)⟩,⟨Z887,Z4890,Z887,Z887⟩,⟨Z1737,Z5643,Z1737,Z1737⟩,⟨(R Z2695 u120 120),(R Z6757 u82 82),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3990 u87 87),(R Z7717 u122 122),(R u65 Z237 65)⟩,⟨(R u24 Z1089 24),(R (R Z5054 u76 76) u120 120),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z1978,(R Z5816 u102 102),Z1978,Z1978⟩,⟨Z2982,Z6975,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4360 u87 87) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1297 26),(R (R Z5219 u87 87) u120 120),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2145,Z6091,Z2145,Z2145⟩,⟨(R u63 Z3233 63),Z7116,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z697 u46 46),(R Z4738 u76 76),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1470,(R Z5384 u102 102),Z1470,Z1470⟩,⟨(R u49 Z2509 49),Z6507,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3458,(R Z7245 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,Z7590,(R u65 Z65 65)⟩,⟨Z974,(R (R Z4922 u76 76) u87 87),Z974,Z974⟩,⟨Z1817,(R (R Z5718 u96 96) u102 102),Z1817,Z1817⟩,⟨Z2753,Z6827,Z2753,Z2753⟩⟩,⟨⟨Z275,(R (R Z4080 u76 76) u96 96),(R (R Z7754 u44 44) u108 108),Z275⟩,⟨(R u24 Z1130 24),(R Z5098 u87 87),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2027,Z5834,Z2027,Z2027⟩,⟨(R u127 Z3062 127),(R Z7015 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4524 u96 96),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1341,(R (R Z5265 u96 96) u120 120),Z1341,Z1341⟩,⟨(R Z2236 u108 108),Z6163,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3258 127),(R Z7144 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z718,Z4780,Z718,Z718⟩,⟨(R u26 Z1506 26),(R Z5441 u87 87),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2534 113),Z6579,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3519,(R Z7275 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,Z7636,(R u65 Z127 65)⟩,⟨Z990,(R (R Z4959 u76 76) u87 87),Z990,Z990⟩,⟨Z1871,(R Z5736 u96 96),Z1871,Z1871⟩,⟨(R Z2801 u120 120),Z6888,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u79 Z328 79),Z4168,(R (R Z7798 u44 44) u108 108),(R u79 Z328 79)⟩,⟨(R u24 Z1195 24),(R Z5144 u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R Z2053 u36 36),Z5862,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7044 u82 82),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4596 u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1389,(R Z5310 u120 120),Z1389,Z1389⟩,⟨(R u110 Z2378 110),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3291 127),(R Z7178 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4812 u87 87),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1535,(R (R Z5477 u87 87) u102 102),Z1535,Z1535⟩,⟨(R u49 Z2551 49),(R (R Z6656 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3616,(R (R Z7348 u44 44) u108 108),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R (R (R Z7391 u44 44) u108 108) u122 122),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),(R Z4875 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5506 u87 87) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,(R Z6730 u122 122),Z2647,Z2647⟩⟩,⟨⟨Z194,Z3874,(R (R Z7679 u44 44) u108 108),Z194⟩,⟨(R Z1072 u87 87),(R (R (R Z5026 u76 76) u102 102) u120 120),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z1927,(R Z5801 u102 102),Z1927,Z1927⟩,⟨(R u49 Z2927 49),Z6935,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z394,(R Z4270 u96 96),(R (R (R Z7848 u44 44) u108 108) u122 122),Z394⟩,⟨(R Z1283 u90 90),Z5200,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2119,Z6031,Z2119,Z2119⟩,⟨(R Z3200 u46 46),Z7095,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z657 79),Z4692,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1412,Z5362,Z1412,Z1412⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6430 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3378,(R (R Z7226 u82 82) u122 122),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R (R Z7469 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z941,Z4894,Z941,Z941⟩,⟨Z1765,(R Z5656 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2707 49),(R (R Z6763 u82 82) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z247,(R Z4006 u96 96),(R (R (R Z7726 u44 44) u108 108) u122 122),Z247⟩,⟨Z1093,Z5069,Z1093,Z1093⟩,⟨Z2003,(R Z5820 u120 120),Z2003,Z2003⟩,⟨(R u63 Z3019 63),Z6982,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4428 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1301 26),Z5239,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6103 u82 82),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u63 Z3241 63),(R (R Z7123 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z705,(R (R Z4748 u76 76) u120 120),Z705,Z705⟩,⟨Z1480,Z5393,Z1480,Z1480⟩,⟨(R u49 Z2518 49),Z6535,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3465,(R (R (R Z7252 u44 44) u82 82) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3763,(R (R Z7600 u44 44) u108 108),(R Z87 u82 82)⟩,⟨Z978,(R Z4933 u76 76),Z978,Z978⟩,⟨(R u100 Z1850 100),(R (R (R Z5722 u96 96) u102 102) u120 120),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2768,Z6840,Z2768,Z2768⟩⟩,⟨⟨Z285,(R Z4098 u76 76),Z7766,Z285⟩,⟨Z1155,(R Z5127 u96 96),Z1155,Z1155⟩,⟨Z2032,(R Z5840 u120 120),Z2032,Z2032⟩,⟨Z3086,(R Z7021 u122 122),Z3086,Z3086⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4534 u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1362,(R Z5281 u102 102),Z1362,Z1362⟩,⟨Z2241,(R Z6190 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3263 127),Z7155,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4795,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1510,(R (R Z5456 u87 87) u96 96),Z1510,Z1510⟩,⟨(R u113 Z2538 113),Z6595,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3566,(R (R (R Z7284 u44 44) u82 82) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z139,Z3823,Z7644,Z139⟩,⟨Z1016,(R (R Z4980 u76 76) u96 96),Z1016,Z1016⟩,⟨Z1885,(R (R Z5744 u96 96) u120 120),Z1885,Z1885⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z6896 u44 44) u108 108),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z344 79),Z4190,(R (R Z7809 u44 44) u108 108),(R u79 Z344 79)⟩,⟨(R u24 Z1199 24),(R Z5157 u102 102),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u100 Z2063 100),(R Z5962 u82 82),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u63 Z3128 63),(R Z7050 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z586,(R (R Z4612 u102 102) u120 120),Z586,Z586⟩,⟨Z1394,(R (R Z5316 u87 87) u96 96),Z1394,Z1394⟩,⟨(R u110 Z2386 110),(R Z6226 u82 82),(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨Z3317,(R Z7185 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z752 79),Z4836,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5481 u87 87),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R (R Z2593 u82 82) u122 122),(R (R Z6678 u44 44) u108 108),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3632,Z7355,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R Z7422 u122 122),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4880 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5601 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2673 u36 36),Z6737,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u1 Z201 1),Z3879,(R Z7687 u122 122),(R u1 Z201 1)⟩,⟨(R u24 Z1077 24),(R Z5032 u76 76),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1934,(R Z5805 u102 102),Z1934,Z1934⟩,⟨(R u113 Z2955 113),Z6959,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4282,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1289 26),(R Z5205 u120 120),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2128,Z6050,Z2128,Z2128⟩,⟨Z3212,Z7100,Z3212,Z3212⟩⟩,⟨⟨Z669,(R Z4712 u120 120),Z669,Z669⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5367 u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R (R Z2476 u44 44) u46 46),Z6451,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3433,(R (R (R Z7233 u44 44) u82 82) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,Z7486,(R u1 Z40 1)⟩,⟨(R Z965 u87 87),(R Z4901 u120 120),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R Z1788 u36 36),(R Z5662 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2732 113),(R (R Z6813 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z262,Z4022,Z7741,Z262⟩,⟨Z1111,Z5080,Z1111,Z1111⟩,⟨Z2009,Z5826,Z2009,Z2009⟩,⟨(R u63 Z3037 63),(R (R Z6996 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,(R Z4472 u96 96),Z459,Z459⟩,⟨(R u26 Z1305 26),(R Z5247 u96 96),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u110 Z2180 110),Z6135,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u127 Z3249 127),Z7130,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z709,Z4761,Z709,Z709⟩,⟨Z1495,(R Z5405 u120 120),Z1495,Z1495⟩,⟨(R u113 Z2526 113),(R (R Z6551 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3495,(R (R (R Z7260 u44 44) u82 82) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,Z7616,(R u1 Z91 1)⟩,⟨(R u24 Z982 24),(R (R Z4937 u76 76) u87 87),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u100 Z1857 100),(R Z5727 u96 96),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2775,Z6861,Z2775,Z2775⟩⟩,⟨⟨(R Z295 u102 102),Z4122,(R (R Z7771 u44 44) u108 108),(R Z295 u102 102)⟩,⟨(R u24 Z1186 24),(R Z5135 u120 120),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2039,(R Z5851 u120 120),Z2039,Z2039⟩,⟨(R Z3095 u44 44),(R (R (R Z7030 u44 44) u108 108) u122 122),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4541 u96 96) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1370,Z5288,Z1370,Z1370⟩,⟨(R u110 Z2326 110),(R Z6199 u82 82),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3267 63),(R (R Z7164 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4802 u87 87) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1515,(R (R Z5460 u87 87) u96 96),Z1515,Z1515⟩,⟨(R u49 Z2543 49),(R (R Z6612 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3579,(R (R Z7291 u82 82) u122 122),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3848,Z7650,(R Z164 u36 36)⟩,⟨(R Z1021 u88 88),(R (R Z4991 u76 76) u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1896,(R (R Z5750 u96 96) u120 120),Z1896,Z1896⟩,⟨(R u63 Z2826 63),(R Z6902 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u24 Z359 24),Z4206,(R Z7817 u122 122),(R u24 Z359 24)⟩,⟨(R u24 Z1203 24),(R (R Z5162 u102 102) u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨(R u127 Z3153 127),Z7058,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4636,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u26 Z1398 26),(R Z5323 u87 87),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u110 (R Z2395 u102 102) 110),(R (R Z6275 u44 44) u108 108),(R u110 (R Z2395 u102 102) 110),(R u110 (R Z2395 u102 102) 110)⟩,⟨Z3322,(R Z7195 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z757 79),(R Z4851 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5486 u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2609 49),(R (R Z6683 u44 44) u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3639,Z7362,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3691,(R Z7443 u122 122),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4886 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1733 u36 36),(R Z5623 u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u100 Z2687 100),(R Z6748 u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3885,(R Z7696 u122 122),(R u65 Z226 65)⟩,⟨Z1082,(R Z5040 u76 76),Z1082,Z1082⟩,⟨Z1943,(R (R Z5811 u102 102) u120 120),Z1943,Z1943⟩,⟨Z2977,Z6971,Z2977,Z2977⟩⟩,⟨⟨Z406,(R (R Z4326 u87 87) u96 96),Z406,Z406⟩,⟨(R u26 Z1293 26),(R (R Z5213 u87 87) u102 102),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2134,Z6071,Z2134,Z2134⟩,⟨(R u110 Z3219 110),(R Z7106 u122 122),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R Z693 u46 46),Z4732,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5371 u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u110 Z2494 110),(R (R Z6475 u44 44) u108 108),(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨Z3451,(R Z7238 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,(R Z7577 u122 122),(R u1 Z44 1)⟩,⟨Z970,(R (R Z4910 u76 76) u96 96),Z970,Z970⟩,⟨(R u100 Z1798 100),Z5683,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2743 113),Z6819,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z270,(R Z4040 u120 120),(R (R Z7749 u44 44) u108 108),Z270⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5091 u87 87) u96 96),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2016,Z5830,Z2016,Z2016⟩,⟨(R u127 Z3051 127),(R Z7008 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4517 u96 96) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1310 26),(R Z5261 u96 96),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2212 u44 44),Z6147,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3253 127),(R Z7136 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z714,(R Z4769 u87 87),Z714,Z714⟩,⟨Z1500,(R Z5415 u120 120),Z1500,Z1500⟩,⟨(R u113 Z2530 113),Z6559,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3501,(R Z7269 u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3795,(R (R Z7625 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z986,(R Z4950 u76 76),Z986,Z986⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z5731 u96 96),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2779,(R (R (R Z6877 u44 44) u108 108) u122 122),Z2779,Z2779⟩⟩,⟨⟨(R Z299 u102 102),(R Z4146 u96 96),(R (R Z7788 u44 44) u108 108),(R Z299 u102 102)⟩,⟨(R u24 Z1190 24),(R Z5140 u96 96),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2046,Z5858,Z2046,Z2046⟩,⟨Z3115,(R Z7040 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z551 79),(R Z4546 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1381,Z5299,Z1381,Z1381⟩,⟨(R u110 Z2330 110),(R Z6207 u82 82),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3271 63),(R Z7171 u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4808 u87 87),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u26 Z1519 26),(R (R Z5473 u87 87) u102 102),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2547 49),(R (R Z6634 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3601,Z7336,Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z173,Z3860,(R (R Z7662 u44 44) u108 108),Z173⟩,⟨Z1045,(R (R Z5007 u76 76) u96 96),Z1045,Z1045⟩,⟨Z1913,(R Z5792 u102 102),Z1913,Z1913⟩,⟨Z2871,(R Z6909 u82 82),Z2871,Z2871⟩⟩,⟨⟨(R u24 Z370 24),Z4228,(R (R (R Z7826 u44 44) u108 108) u122 122),(R u24 Z370 24)⟩,⟨(R u26 Z1236 26),Z5172,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2104,Z6006,Z2104,Z2104⟩,⟨(R u127 Z3164 127),Z7069,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4658,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1404,(R Z5341 u96 96),Z1404,Z1404⟩,⟨(R u110 (R Z2400 u102 102) 110),Z6306,(R u110 (R Z2400 u102 102) 110),(R u110 (R Z2400 u102 102) 110)⟩,⟨Z3328,(R Z7215 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z761 15),(R Z4855 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5491 u87 87) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2623 113),Z6703,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3645,Z7374,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R Z7382 u122 122),(R u1 Z6 1)⟩,⟨(R u15 Z766 15),(R Z4872 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1659,(R (R Z5500 u87 87) u120 120),Z1659,Z1659⟩,⟨(R u113 Z2635 113),Z6721,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3866,Z7671,(R u100 Z183 100)⟩,⟨Z1059,(R (R Z5021 u76 76) u102 102),Z1059,Z1059⟩,⟨(R Z1922 u102 102),(R Z5798 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2912,(R (R Z6916 u82 82) u122 122),Z2912,Z2912⟩⟩,⟨⟨Z386,(R Z4254 u87 87),(R (R (R Z7836 u44 44) u108 108) u122 122),Z386⟩,⟨Z1277,(R Z5191 u120 120),Z1277,Z1277⟩,⟨Z2113,Z6019,Z2113,Z2113⟩,⟨Z3195,(R (R Z7077 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z647 79),Z4678,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1409 26),Z5355,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6410,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3372,(R Z7220 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3704,Z7453,(R u65 Z32 65)⟩,⟨Z917,(R Z4891 u120 120),Z917,Z917⟩,⟨(R u100 Z1752 100),(R Z5650 u120 120),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2700,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z238 65),(R Z3992 u87 87),(R (R Z7718 u44 44) u108 108),(R u65 Z238 65)⟩,⟨(R u24 Z1090 24),(R (R Z5055 u76 76) u120 120),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z1990,Z5817,Z1990,Z1990⟩,⟨(R u26 Z2984 26),(R (R Z6977 u44 44) u108 108),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4364 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1298 26),(R Z5220 u87 87),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2146,Z6094,Z2146,Z2146⟩,⟨(R u63 Z3235 63),(R Z7117 u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z702,(R (R Z4740 u76 76) u96 96),Z702,Z702⟩,⟨Z1471,(R Z5386 u102 102),Z1471,Z1471⟩,⟨(R u49 Z2510 49),Z6511,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3460,(R (R Z7247 u82 82) u122 122),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R (R Z7592 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u24 Z975 24),(R (R Z4926 u76 76) u96 96),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u100 Z1845 100),(R (R Z5719 u96 96) u102 102),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2756,(R Z6828 u122 122),Z2756,Z2756⟩⟩,⟨⟨Z276,(R (R Z4086 u76 76) u102 102),(R (R Z7760 u44 44) u108 108),Z276⟩,⟨(R u24 Z1132 24),(R (R Z5099 u87 87) u120 120),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2028,(R Z5835 u120 120),Z2028,Z2028⟩,⟨(R u127 Z3063 127),(R (R Z7017 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4528 u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1349,(R Z5266 u96 96),Z1349,Z1349⟩,⟨(R Z2237 u108 108),Z6164,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3259 127),(R (R Z7147 u44 44) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4781 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u26 Z1507 26),(R (R Z5443 u87 87) u96 96),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2535 113),(R (R Z6582 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3524,(R Z7276 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R (R Z7638 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z1004,(R (R Z4962 u76 76) u87 87),Z1004,Z1004⟩,⟨Z1873,(R Z5737 u96 96),Z1873,Z1873⟩,⟨(R (R Z2802 u102 102) u120 120),Z6889,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4178 u120 120),Z7800,(R u79 Z331 79)⟩,⟨(R u24 Z1196 24),(R (R Z5145 u96 96) u120 120),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R Z2055 u36 36),(R Z5863 u120 120),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z3122 u108 108),(R Z7045 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z567,(R Z4600 u102 102),Z567,Z567⟩,⟨Z1390,(R Z5311 u120 120),Z1390,Z1390⟩,⟨(R u110 Z2380 110),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u127 Z3293 127),(R Z7180 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4827 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1536,(R (R (R Z5478 u87 87) u102 102) u120 120),Z1536,Z1536⟩,⟨(R u113 Z2568 113),Z6663,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3618,Z7351,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3679,Z7395,(R u65 Z20 65)⟩,⟨(R u79 Z788 79),Z4876,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5507 u87 87) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2669,(R Z6731 u82 82),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R (R Z7680 u44 44) u108 108),(R u1 Z195 1)⟩,⟨Z1074,(R (R Z5027 u76 76) u102 102),Z1074,Z1074⟩,⟨Z1928,(R Z5802 u102 102),Z1928,Z1928⟩,⟨(R u49 Z2932 49),Z6936,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z397,(R Z4271 u96 96),(R Z7852 u122 122),Z397⟩,⟨(R Z1285 u90 90),Z5202,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2121,(R Z6034 u82 82),Z2121,Z2121⟩,⟨(R Z3201 u46 46),Z7096,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4700 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1413,(R (R Z5364 u96 96) u102 102),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6432 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3380,(R Z7227 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,Z7472,(R u1 Z37 1)⟩,⟨Z951,(R Z4895 u120 120),Z951,Z951⟩,⟨Z1783,(R Z5658 u96 96),Z1783,Z1783⟩,⟨(R u49 Z2719 49),Z6767,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z251,(R Z4007 u96 96),Z7730,Z251⟩,⟨Z1094,(R Z5070 u120 120),Z1094,Z1094⟩,⟨Z2004,Z5821,Z2004,Z2004⟩,⟨(R u63 Z3023 63),(R (R Z6987 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4444,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1302 26),(R Z5244 u120 120),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u110 Z2167 110),Z6108,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u63 Z3242 63),Z7125,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u110 Z706 110),(R Z4749 u76 76),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1481,(R Z5394 u120 120),Z1481,Z1481⟩,⟨(R u49 Z2521 49),Z6539,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3488,(R Z7254 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3764,(R Z7604 u122 122),Z88⟩,⟨Z979,(R (R Z4934 u76 76) u120 120),Z979,Z979⟩,⟨(R u100 Z1851 100),(R (R Z5723 u96 96) u102 102),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2769,(R (R Z6843 u44 44) u108 108),Z2769,Z2769⟩⟩,⟨⟨Z287,(R Z4100 u76 76),(R Z7767 u122 122),Z287⟩,⟨(R u24 Z1183 24),(R Z5129 u102 102),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2033,Z5842,Z2033,Z2033⟩,⟨(R Z3092 u44 44),(R (R Z7022 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z512,(R Z4536 u96 96),Z512,Z512⟩,⟨Z1364,(R (R Z5282 u102 102) u120 120),Z1364,Z1364⟩,⟨Z2295,(R Z6194 u82 82),Z2295,Z2295⟩,⟨Z3264,Z7156,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z733 15),(R Z4796 u120 120),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u26 Z1512 26),(R (R Z5457 u87 87) u96 96),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2540 113),(R Z6598 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3572,(R (R (R Z7285 u44 44) u82 82) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3829,Z7645,Z141⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4984 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1892,(R (R Z5747 u96 96) u120 120),Z1892,Z1892⟩,⟨Z2806,Z6899,Z2806,Z2806⟩⟩,⟨⟨(R Z349 u87 87),(R Z4194 u87 87),(R (R Z7810 u44 44) u108 108),(R Z349 u87 87)⟩,⟨(R u24 Z1200 24),(R Z5158 u102 102),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2065,(R Z5963 u82 82),Z2065,Z2065⟩,⟨(R u63 Z3140 63),(R Z7051 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4616 u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u26 Z1395 26),(R (R Z5318 u87 87) u102 102),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u110 Z2387 110),(R Z6227 u82 82),(R u110 Z2387 110),(R u110 Z2387 110)⟩,⟨Z3318,(R Z7189 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z753 79),(R Z4838 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5483 u87 87),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2594,(R (R Z6679 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3633,(R (R Z7357 u44 44) u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R (R Z7429 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4881,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5605 u96 96) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2681 100),(R (R Z6743 u44 44) u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3880,Z7689,(R u1 Z213 1)⟩,⟨(R u24 Z1078 24),(R (R Z5033 u76 76) u120 120),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z1936,(R Z5806 u102 102),Z1936,Z1936⟩,⟨(R u113 Z2956 113),Z6964,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z403 u88 88),Z4294,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 Z1290 26),Z5206,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2130,Z6059,Z2130,Z2130⟩,⟨(R u110 Z3213 110),(R (R Z7102 u44 44) u108 108),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨Z671,Z4716,Z671,Z671⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5368 u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R (R Z2477 u44 44) u46 46),Z6455,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3434,(R Z7235 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3724,Z7567,(R u1 Z41 1)⟩,⟨(R Z966 u87 87),(R Z4902 u120 120),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z1789 u36 36),(R Z5673 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2733 113),Z6816,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z267,Z4024,(R (R Z7743 u44 44) u108 108),Z267⟩,⟨Z1112,Z5081,Z1112,Z1112⟩,⟨Z2010,Z5827,Z2010,Z2010⟩,⟨(R u127 Z3045 127),Z6998,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4502 u120 120),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1306 26),(R Z5255 u120 120),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6136,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3250 127),(R (R Z7132 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z711,(R Z4765 u120 120),Z711,Z711⟩,⟨Z1496,Z5408,Z1496,Z1496⟩,⟨(R u113 Z2527 113),(R (R Z6552 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3496,(R (R Z7264 u82 82) u122 122),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R Z7617 u122 122),(R u1 Z92 1)⟩,⟨(R u24 Z983 24),(R (R Z4941 u76 76) u96 96),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u100 Z1860 100),(R Z5728 u96 96),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2776,(R (R Z6864 u44 44) u108 108),Z2776,Z2776⟩⟩,⟨⟨(R Z296 u102 102),Z4126,Z7774,(R Z296 u102 102)⟩,⟨(R u24 Z1187 24),Z5136,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2040,Z5853,Z2040,Z2040⟩,⟨(R Z3096 u44 44),Z7034,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4542 u96 96) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1371,(R Z5289 u120 120),Z1371,Z1371⟩,⟨(R u110 Z2327 110),(R Z6202 u82 82),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3268 63),(R (R Z7165 u44 44) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4804 u87 87) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1516,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1516,Z1516⟩,⟨(R u49 Z2544 49),Z6619,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3589,(R (R Z7292 u82 82) u122 122),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3854,Z7653,(R Z165 u36 36)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z5003 u76 76) u96 96) u102 102),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1897,(R (R Z5751 u96 96) u120 120),Z1897,Z1897⟩,⟨(R u127 Z2846 127),(R Z6904 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4210 u96 96),(R (R Z7818 u44 44) u108 108),(R u24 Z365 24)⟩,⟨(R u24 Z1205 24),(R Z5164 u102 102),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2084,Z5995,Z2084,Z2084⟩,⟨(R u127 Z3154 127),Z7060,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4640 u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1400,(R (R Z5324 u87 87) u120 120),Z1400,Z1400⟩,⟨(R u110 (R Z2396 u102 102) 110),(R (R Z6276 u44 44) u108 108),(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,⟨Z3324,(R (R (R Z7197 u44 44) u82 82) u108 108),Z3324,Z3324⟩⟩,⟨⟨Z758,(R Z4852 u96 96),Z758,Z758⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5487 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),(R (R (R Z6686 u44 44) u108 108) u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3641,(R (R Z7365 u44 44) u108 108),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3694,Z7445,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4887,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1734 u36 36),Z5627,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2688,(R Z6751 u82 82),Z2688,Z2688⟩⟩,⟨⟨(R u65 Z227 65),Z3978,(R (R Z7700 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z1083,(R Z5043 u76 76),Z1083,Z1083⟩,⟨(R Z1948 u46 46),(R Z5812 u102 102),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u26 Z2978 26),Z6972,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4328 u87 87) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1294 26),(R Z5215 u87 87),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2135,Z6079,Z2135,Z2135⟩,⟨(R u110 Z3223 110),Z7107,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R Z694 u46 46),(R Z4733 u76 76),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1447,(R Z5372 u96 96),Z1447,Z1447⟩,⟨(R u110 Z2495 110),(R (R Z6476 u44 44) u108 108),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3452,(R Z7240 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,Z7581,(R u1 Z45 1)⟩,⟨(R u24 Z971 24),(R Z4917 u76 76),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u100 Z1799 100),Z5694,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2744 113),Z6822,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z271,Z4044,Z7751,Z271⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5093 u87 87) u102 102),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2022,Z5831,Z2022,Z2022⟩,⟨(R u127 Z3056 127),Z7009,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z492,(R (R Z4518 u96 96) u102 102),Z492,Z492⟩,⟨(R u26 Z1311 26),(R Z5262 u96 96),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2214 u44 44),(R (R Z6150 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3254 127),Z7137,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u110 Z715 110),Z4771,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u26 Z1501 26),(R Z5416 u120 120),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2531 113),Z6563,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3505,(R Z7270 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R (R (R Z7626 u44 44) u108 108) u122 122),(R u65 Z117 65)⟩,⟨(R u24 Z987 24),(R (R Z4953 u76 76) u87 87),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5732 u96 96),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2788,Z6881,Z2788,Z2788⟩⟩,⟨⟨Z300,(R Z4148 u96 96),(R (R Z7789 u44 44) u108 108),Z300⟩,⟨(R u24 Z1191 24),(R Z5141 u96 96),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2050,Z5859,Z2050,Z2050⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7041 u82 82),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4548 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1382,(R Z5300 u120 120),Z1382,Z1382⟩,⟨Z2347,(R Z6210 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3272 63),(R Z7172 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4809 u87 87),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1520,(R (R Z5474 u87 87) u102 102),Z1520,Z1520⟩,⟨(R u49 Z2548 49),(R (R Z6635 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3613,(R (R Z7338 u44 44) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3861,Z7665,(R u100 Z174 100)⟩,⟨Z1046,(R (R Z5008 u76 76) u96 96),Z1046,Z1046⟩,⟨Z1917,(R (R Z5793 u102 102) u120 120),Z1917,Z1917⟩,⟨(R u24 Z2872 24),(R Z6910 u82 82),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u24 Z372 24),Z4234,Z7830,(R u24 Z372 24)⟩,⟨(R u26 Z1239 26),(R Z5175 u120 120),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2107,Z6007,Z2107,Z2107⟩,⟨(R u127 Z3165 127),Z7070,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4662 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 Z1405 26),Z5348,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2401,(R (R Z6331 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3351,(R Z7216 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4856 u96 96) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5493 u87 87),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2624 113),(R Z6706 u122 122),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3647,Z7375,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3665,(R (R Z7389 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R u15 Z767 15),(R (R Z4873 u102 102) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5503 u87 87) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),(R (R Z6726 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3868,(R Z7672 u122 122),(R u100 Z186 100)⟩,⟨(R Z1070 u87 87),(R (R Z5022 u76 76) u102 102),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1923,(R (R Z5799 u102 102) u120 120),Z1923,Z1923⟩,⟨(R u49 Z2920 49),Z6922,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z390,Z4266,(R (R Z7846 u44 44) u108 108),Z390⟩,⟨Z1280,(R Z5193 u87 87),Z1280,Z1280⟩,⟨Z2115,Z6023,Z2115,Z2115⟩,⟨(R Z3198 u46 46),Z7080,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u79 Z648 79),Z4680,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1410 26),(R Z5360 u120 120),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6414,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3373,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3706,Z7461,(R u65 Z34 65)⟩,⟨Z922,Z4892,Z922,Z922⟩,⟨(R u100 Z1753 100),(R (R Z5654 u96 96) u102 102),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2705 49),(R Z6761 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3998,(R (R Z7724 u44 44) u108 108),(R u65 Z239 65)⟩,⟨(R u24 Z1091 24),(R Z5058 u87 87),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2001,Z5818,Z2001,Z2001⟩,⟨Z2986,Z6980,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z441 65),(R Z4366 u87 87),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1299 26),(R Z5221 u87 87),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2156,Z6095,Z2156,Z2156⟩,⟨(R u63 Z3237 63),Z7118,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z703,(R Z4744 u76 76),Z703,Z703⟩,⟨Z1478,(R (R Z5387 u102 102) u120 120),Z1478,Z1478⟩,⟨(R u49 Z2514 49),(R (R Z6515 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3462,(R Z7249 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,Z7595,(R u65 Z68 65)⟩,⟨(R u24 Z976 24),(R (R Z4928 u76 76) u102 102),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u100 Z1847 100),(R (R Z5720 u96 96) u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2765,Z6829,Z2765,Z2765⟩⟩,⟨⟨Z281,(R (R Z4088 u76 76) u102 102),(R (R Z7761 u44 44) u108 108),Z281⟩,⟨(R u24 Z1135 24),(R Z5100 u87 87),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2029,(R Z5836 u120 120),Z2029,Z2029⟩,⟨Z3068,Z7019,Z3068,Z3068⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4530 u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1350,(R Z5267 u96 96),Z1350,Z1350⟩,⟨(R Z2238 u108 108),(R Z6174 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3260 127),Z7150,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4784 u87 87),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1508,(R (R Z5451 u87 87) u120 120),Z1508,Z1508⟩,⟨(R u113 Z2536 113),(R (R Z6583 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3536,(R (R Z7277 u82 82) u122 122),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,Z7640,(R u65 Z129 65)⟩,⟨Z1005,(R (R (R Z4963 u76 76) u87 87) u120 120),Z1005,Z1005⟩,⟨Z1879,(R Z5738 u96 96),Z1879,Z1879⟩,⟨(R (R Z2803 u102 102) u120 120),Z6891,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4180 u120 120),Z7801,(R u79 Z335 79)⟩,⟨(R u24 Z1197 24),(R Z5146 u96 96),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R Z2056 u36 36),(R Z5869 u120 120),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7046 u82 82),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z573,(R Z4604 u102 102),Z573,Z573⟩,⟨Z1392,(R Z5314 u87 87),Z1392,Z1392⟩,⟨(R u110 Z2381 110),(R Z6222 u82 82),(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u127 Z3296 127),(R Z7181 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4832,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1546,(R (R Z5479 u87 87) u102 102),Z1546,Z1546⟩,⟨(R u113 Z2570 113),Z6666,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3619,(R Z7352 u122 122),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,Z7412,(R u65 Z21 65)⟩,⟨(R u79 Z793 79),Z4878,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5589 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2670 u36 36),Z6735,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u1 Z199 1),Z3876,(R (R (R Z7681 u44 44) u108 108) u122 122),(R u1 Z199 1)⟩,⟨(R Z1075 u87 87),(R (R Z5028 u76 76) u102 102),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z1930,(R Z5803 u102 102),Z1930,Z1930⟩,⟨(R u113 Z2952 113),(R (R Z6941 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4278 u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1286 u90 90),Z5203,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2122,(R Z6035 u82 82),Z2122,Z2122⟩,⟨(R Z3203 u46 46),Z7097,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u79 Z659 79),Z4704,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1414,(R Z5365 u96 96),Z1414,Z1414⟩,⟨Z2454,Z6438,Z2454,Z2454⟩,⟨Z3395,(R Z7228 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,(R (R Z7481 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z952,(R Z4898 u120 120),Z952,Z952⟩,⟨(R Z1786 u36 36),(R (R Z5660 u96 96) u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2727 113),(R (R Z6774 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z256,(R Z4008 u96 96),(R Z7732 u122 122),Z256⟩,⟨Z1095,(R Z5073 u87 87),Z1095,Z1095⟩,⟨Z2006,Z5823,Z2006,Z2006⟩,⟨(R u63 Z3024 63),Z6993,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4458 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1303 26),Z5245,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u110 Z2169 110),Z6110,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u63 Z3247 63),(R Z7127 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u110 Z707 110),(R Z4753 u87 87),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1482,Z5399,Z1482,Z1482⟩,⟨(R u49 Z2524 49),Z6547,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3489,(R Z7255 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,(R (R Z7607 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z980,(R Z4935 u76 76),Z980,Z980⟩,⟨(R u100 Z1854 100),(R (R Z5724 u96 96) u102 102),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2773,Z6846,Z2773,Z2773⟩⟩,⟨⟨Z290,(R (R Z4112 u76 76) u120 120),(R Z7768 u122 122),Z290⟩,⟨(R u24 Z1184 24),Z5130,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2034,(R Z5847 u120 120),Z2034,Z2034⟩,⟨Z3093,(R (R Z7028 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z513 15),(R Z4538 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1366,(R Z5283 u102 102),Z1366,Z1366⟩,⟨(R Z2318 u46 46),(R Z6195 u82 82),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3265 63),(R Z7157 u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4800 u87 87),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u26 Z1513 26),(R (R Z5458 u87 87) u96 96),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2541,Z6607,Z2541,Z2541⟩,⟨Z3575,(R (R (R (R Z7286 u44 44) u82 82) u108 108) u122 122),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z152,Z3830,(R (R Z7647 u44 44) u108 108),Z152⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4988 u76 76) u120 120),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1893,(R Z5748 u96 96),Z1893,Z1893⟩,⟨(R u63 Z2814 63),(R Z6900 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z353,(R Z4196 u87 87),(R (R (R Z7811 u44 44) u108 108) u122 122),Z353⟩,⟨(R u24 Z1201 24),(R Z5159 u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u100 Z2074 100),Z5970,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u127 Z3151 127),(R (R Z7052 u82 82) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4620 u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u26 Z1396 26),(R Z5320 u87 87),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u110 Z2390 110),(R (R Z6230 u82 82) u122 122),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3319,(R Z7191 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z754 79),(R Z4846 u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1550 u96 96),(R Z5484 u87 87),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2597 49),(R (R Z6680 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3635,Z7359,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R (R Z7439 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4882,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1712,(R Z5606 u96 96),Z1712,Z1712⟩,⟨Z2682,Z6746,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z221 65),Z3881,Z7690,(R u65 Z221 65)⟩,⟨(R u24 Z1079 24),(R Z5036 u76 76),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1937,(R Z5807 u102 102),Z1937,Z1937⟩,⟨(R u113 Z2958 113),(R (R Z6966 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4302 u120 120),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1291 26),(R Z5209 u87 87),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2131,Z6063,Z2131,Z2131⟩,⟨(R u110 Z3217 110),Z7104,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z688,(R Z4724 u120 120),Z688,Z688⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5369 u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2478 u46 46),Z6466,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3437,(R Z7236 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,Z7571,(R u1 Z42 1)⟩,⟨Z967,(R Z4905 u76 76),Z967,Z967⟩,⟨(R u100 Z1796 100),(R (R Z5677 u102 102) u120 120),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2738 113),(R Z6817 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z268,Z4034,Z7745,Z268⟩,⟨Z1122,(R Z5085 u120 120),Z1122,Z1122⟩,⟨Z2013,Z5828,Z2013,Z2013⟩,⟨(R u127 Z3049 127),Z6999,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z472,(R Z4504 u120 120),Z472,Z472⟩,⟨(R u26 Z1307 26),(R (R Z5259 u96 96) u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2189,Z6138,Z2189,Z2189⟩,⟨(R u127 Z3251 127),Z7134,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u110 Z712 110),Z4766,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1497,(R Z5409 u120 120),Z1497,Z1497⟩,⟨(R u113 Z2528 113),Z6557,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3498,(R Z7265 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R (R Z7618 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z984,(R Z4945 u76 76),Z984,Z984⟩,⟨(R u100 Z1863 100),(R (R Z5729 u96 96) u120 120),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2777,(R (R Z6875 u44 44) u108 108),Z2777,Z2777⟩⟩,⟨⟨(R Z297 u102 102),(R Z4130 u87 87),(R (R Z7777 u44 44) u108 108),(R Z297 u102 102)⟩,⟨(R u24 Z1188 24),Z5137,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2044,(R Z5854 u120 120),Z2044,Z2044⟩,⟨(R Z3097 u44 44),(R Z7036 u122 122),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4543 u96 96) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1375,(R Z5295 u120 120),Z1375,Z1375⟩,⟨(R u110 Z2328 110),(R Z6203 u82 82),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3269 63),(R (R (R Z7166 u44 44) u108 108) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4806 u87 87),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u26 Z1517 26),(R (R Z5462 u87 87) u96 96),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2545 49),Z6622,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3593,Z7321,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3858,(R (R Z7655 u44 44) u108 108),(R Z166 u36 36)⟩,⟨Z1023,(R (R Z5004 u76 76) u96 96),Z1023,Z1023⟩,⟨Z1911,(R Z5789 u102 102),Z1911,Z1911⟩,⟨(R u127 Z2849 127),(R Z6905 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z366,(R Z4212 u96 96),(R (R Z7824 u44 44) u108 108),Z366⟩,⟨(R u24 Z1208 24),Z5167,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2086,Z5998,Z2086,Z2086⟩,⟨(R u127 Z3162 127),(R (R Z7063 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,Z4644,Z618,Z618⟩,⟨Z1401,(R Z5325 u87 87),Z1401,Z1401⟩,⟨(R u110 (R Z2398 u102 102) 110),Z6298,(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,⟨Z3325,(R Z7200 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z759 15),(R Z4853 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5489 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2621 113),(R (R (R Z6687 u44 44) u108 108) u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3642,Z7368,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3697,Z7446,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4888,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1735 u36 36),Z5628,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u100 Z2689 100),(R Z6752 u82 82),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3982,(R (R Z7707 u44 44) u108 108),(R u65 Z232 65)⟩,⟨(R u24 Z1087 24),(R (R Z5051 u76 76) u120 120),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z1950 u46 46),(R (R Z5814 u102 102) u120 120),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u26 Z2980 26),Z6973,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4350 u87 87),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1295 26),(R Z5216 u87 87),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2136,(R (R Z6083 u44 44) u108 108),Z2136,Z2136⟩,⟨(R Z3225 u122 122),Z7111,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4734 u76 76),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1452,(R Z5382 u102 102),Z1452,Z1452⟩,⟨(R u110 Z2496 110),Z6487,(R u110 Z2496 110),(R u110 Z2496 110)⟩,⟨Z3454,(R Z7241 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R (R Z7583 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z972,(R (R Z4918 u76 76) u120 120),Z972,Z972⟩,⟨(R u100 Z1800 100),(R Z5699 u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2745 113),(R (R Z6824 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z272,(R (R Z4062 u76 76) u87 87),Z7752,Z272⟩,⟨(R Z1126 u88 88),(R Z5095 u87 87),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2024,(R Z5832 u120 120),Z2024,Z2024⟩,⟨(R u127 Z3057 127),(R (R Z7011 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z503,(R (R Z4519 u96 96) u102 102),Z503,Z503⟩,⟨(R u26 Z1312 26),(R Z5263 u96 96),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2229,(R (R Z6151 u44 44) u108 108),Z2229,Z2229⟩,⟨(R u127 Z3255 127),(R (R Z7140 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u110 Z716 110),(R Z4773 u96 96),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1502,(R (R Z5432 u87 87) u96 96),Z1502,Z1502⟩,⟨(R u113 Z2532 113),(R Z6566 u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3506,(R (R Z7271 u82 82) u122 122),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,(R Z7631 u122 122),(R u65 Z118 65)⟩,⟨(R u24 Z988 24),(R (R (R Z4955 u76 76) u87 87) u96 96),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R (R u100 Z1869 100) u108 108),(R Z5734 u96 96),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2797,(R Z6883 u122 122),Z2797,Z2797⟩⟩,⟨⟨(R u15 Z308 15),(R Z4156 u102 102),(R (R (R Z7790 u44 44) u108 108) u122 122),(R u15 Z308 15)⟩,⟨(R u24 Z1192 24),(R Z5142 u96 96),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2051 u36 36),(R Z5860 u120 120),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R Z3119 u122 122),(R Z7042 u82 82),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4550 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1387,Z5303,Z1387,Z1387⟩,⟨(R u110 Z2375 110),(R Z6211 u82 82),(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨(R u63 Z3273 63),(R Z7176 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4810 u87 87) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1524,(R (R Z5475 u87 87) u102 102),Z1524,Z1524⟩,⟨(R u49 Z2549 49),Z6648,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3614,Z7340,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3862,Z7667,(R u100 Z177 100)⟩,⟨Z1048,(R (R (R Z5009 u76 76) u96 96) u120 120),Z1048,Z1048⟩,⟨(R Z1918 u102 102),(R Z5794 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u24 Z2875 24),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z375,(R Z4242 u120 120),(R Z7831 u122 122),Z375⟩,⟨(R u26 Z1242 26),Z5179,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2108,(R (R Z6010 u44 44) u108 108),Z2108,Z2108⟩,⟨(R u127 Z3166 127),Z7071,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4664 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1406 26),(R Z5349 u120 120),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6343,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3352,(R Z7217 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z763 15),(R Z4857 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u24 Z1617 24),(R Z5495 u87 87),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2632 113),Z6713,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3649,(R (R Z7378 u44 44) u108 108),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31999 ok31999)
