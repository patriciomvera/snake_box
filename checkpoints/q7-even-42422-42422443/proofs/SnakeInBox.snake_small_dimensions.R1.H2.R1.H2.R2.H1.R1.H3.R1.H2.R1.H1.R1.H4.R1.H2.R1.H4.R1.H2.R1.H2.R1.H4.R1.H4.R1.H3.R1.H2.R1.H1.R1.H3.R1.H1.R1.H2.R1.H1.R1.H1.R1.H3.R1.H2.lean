import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s34063 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 9002857885863061717048) (lf 57349)) (node (lf 6715398561535624495238) (lf 1008892084880998428) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047028745) (lf 9298240000213807661152) (lf 7047028745) (lf 7047028745)) (node (lf 16846250155) (lf 81368424153108) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171595) (lf 10939170840) (lf 990907373990936658) (lf 1171595)) (node (lf 59927477723179) (lf 981879282806980652) (lf 59927477723179) (lf 59927477723179)) (node (lf 120410819158163) (lf 120959097602084) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664576213) (lf 828753594659684388) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 83418980840614172431630340) (lf 774698305577123856) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538930286613) (lf 14630469684) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956382669815962) (lf 990895278490615868) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 1044956066809085988) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14832607389) (lf 94562832187416) (lf 14832607389) (lf 14832607389)) (node (lf 7010609527555859234970) (lf 131955623329876) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925315) (lf 828737101985251336) (lf 1925315) (lf 1925315)) (node (lf 3490055) (lf 1098976173398310960) (lf 3490055) (lf 3490055)))) (node (node (node (lf 1335435) (lf 3440987) (lf 9003002001051137835064) (lf 1335435)) (node (lf 31339370061861) (lf 783718697629237288) (lf 31339370061861) (lf 31339370061861)) (node (lf 7315480645) (lf 747672311309844488) (lf 7315480645) (lf 7315480645)) (node (lf 16175194319) (lf 828743699055116308) (lf 16175194319) (lf 16175194319))) (node (node (lf 85771571773572) (lf 981884785264377910) (lf 85771571773572) (lf 85771571773572)) (node (lf 131403384971407) (lf 138550008840236) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995510293) (lf 860288695306485802) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130775) (lf 101158828245028) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642899) (lf 9150404794865009737744) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123407855638) (lf 1080980466318344244) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820701) (lf 7248535620) (lf 6241820701) (lf 6241820701)) (node (lf 141304224719037) (lf 8560118003799113007142) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1564827) (lf 14630469656) (lf 1564827) (lf 1564827)) (node (lf 11658900734477227950124) (lf 1080977167783411784) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 16443580645) (lf 765686708007419912) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 1098981670956531760) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764803079) (lf 3309933) (lf 990895279363031100) (lf 4764803079)) (node (lf 127554691580040) (lf 8264979106917989695528) (lf 127554691580040) (lf 127554691580040)) (node (lf 8781650092016033906830) (lf 74774039224328) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17181843694) (lf 828743699860488212) (lf 17181843694) (lf 17181843694))) (node (node (lf 7600842263877932630150) (lf 16913031292) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695639569) (lf 954858784151732270) (lf 62125695639569) (lf 62125695639569)) (node (lf 14430134471) (lf 120959097602096) (lf 14430134471) (lf 14430134471)) (node (lf 136905775554793) (lf 1098976173398310948) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361555) (lf 7896134284241535614992) (lf 10537361555) (lf 10537361555)) (node (lf 31339772813353) (lf 8265096208204882935862) (lf 31339772813353) (lf 31339772813353)) (node (lf 1135028616763703452) (lf 111063493083210) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105595) (lf 801734195516145706) (lf 2105595) (lf 2105595))) (node (node (lf 123156108116112) (lf 1135026961187029016) (lf 123156108116112) (lf 123156108116112)) (node (lf 1564847) (lf 1117024657037197384) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 7305739390291907379208) (lf 16577781927) (lf 16577781927)) (node (lf 3326251) (lf 1044956066809086000) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40134926016521) (lf 3391869) (lf 115455969345604) (lf 40134926016521)) (node (lf 102815948431499) (lf 7822347321140702724136) (lf 102815948431499) (lf 102815948431499)) (node (lf 925713) (lf 990896931314827284) (lf 925713) (lf 925713)) (node (lf 9224480056519836713138) (lf 1044916484390289428) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 9663873040) (lf 12013707411) (lf 12013707411)) (node (lf 837769598262853778) (lf 131953073193006) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16644833494) (lf 1098983324385181746) (lf 16644833494) (lf 16644833494)) (node (lf 9445854497302812360888) (lf 111055641018404) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10478164998020038606868) (lf 774704900767711256) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16644513960) (lf 13825065032) (lf 16644513960) (lf 16644513960)) (node (lf 843877) (lf 127550597431391) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 828755797172748330) (lf 8658067553) (lf 8658067553))) (node (node (lf 30239321546759) (lf 1008892084880834588) (lf 30239321546759) (lf 30239321546759)) (node (lf 127008023109831) (lf 8855401042256591503444) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789388457) (lf 8117459179931387346952) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359035) (lf 990889780730953778) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155655) (lf 3211601) (lf 990893079265837112) (lf 155655)) (node (lf 8486322024707295297670) (lf 8265096193911231774748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 105014769737770) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8389501035) (lf 81371108507668) (lf 8389501035) (lf 8389501035))) (node (node (lf 11476787339) (lf 11275624488) (lf 9003056064037875679324) (lf 11476787339)) (node (lf 59927477723173) (lf 100067101294636) (lf 59927477723173) (lf 59927477723173)) (node (lf 8043744303020015894674) (lf 134153237332004) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664461525) (lf 1044926379994693668) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117108525670533) (lf 8855211853688846254096) (lf 117108525670533) (lf 117108525670533)) (node (lf 64325255864341) (lf 16912449588) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332555816989) (lf 108864469516356) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366077) (lf 1099005860212703268) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 778273) (lf 1116987273641295896) (lf 778273) (lf 778273)) (node (lf 9224227823600260169882) (lf 131955757547606) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 990866690986508296) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 909828284765110320) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3408225) (lf 909830483788464188) (lf 1089541)) (node (lf 57728185999397) (lf 783718698971414568) (lf 57728185999397) (lf 57728185999397)) (node (lf 893021) (lf 860285394489851912) (lf 893021) (lf 893021)) (node (lf 16040911055) (lf 990873288056373268) (lf 16040911055) (lf 16040911055))) (node (node (lf 94568470151300) (lf 1597512) (lf 94568470151300) (lf 94568470151300)) (node (lf 1071961176664260750) (lf 1116987273641525292) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308438262509764628) (lf 945860936517435434) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577781975) (lf 111055640854564) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870385950048390) (lf 116557896908816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802102669491) (lf 1080987063388209204) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218715) (lf 909835989198389318) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606975676) (lf 945847186716393510) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1564815) (lf 113254932742168) (lf 1564815) (lf 1564815)) (node (lf 139100906021021) (lf 1008922871206674504) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274567) (lf 846751500763267080) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 120952453627952) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3277173) (lf 909835981346619460) (lf 10134560903)) (node (lf 1400875) (lf 117659019165736) (lf 1400875) (lf 1400875)) (node (lf 647185) (lf 860280997248581652) (lf 647185) (lf 647185)) (node (lf 7852679251) (lf 8560117993903508357140) (lf 7852679251) (lf 7852679251))) (node (node (lf 3288473609) (lf 1008919577168183374) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914660876304) (lf 7822239238048180518958) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430036119) (lf 7248535600) (lf 14430036119) (lf 14430036119)) (node (lf 136905775456441) (lf 945857082320945188) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550627475) (lf 8265096187314162008080) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136297) (lf 9298167919530025418806) (lf 66524279136297) (lf 66524279136297)) (node (lf 778331) (lf 990907379560972370) (lf 778331) (lf 778331)) (node (lf 2105535) (lf 891806189405732906) (lf 2105535) (lf 2105535))) (node (node (lf 417827) (lf 6420223628153316507676) (lf 417827) (lf 417827)) (node (lf 680003) (lf 8855392031758801862734) (lf 680003) (lf 680003)) (node (lf 66528037642313) (lf 846751501300236296) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211569) (lf 134148204101680) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760605869319544422404) (lf 3539325) (lf 1098999263142838340) (lf 79791760605869319544422404)) (node (lf 129205167022219) (lf 9298113868637915480104) (lf 129205167022219) (lf 129205167022219)) (node (lf 7584096273) (lf 81371108990996) (lf 7584096273) (lf 7584096273)) (node (lf 68727597867093) (lf 9002902902068126203924) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013756563) (lf 6420169578360718196752) (lf 12013756563) (lf 12013756563)) (node (lf 8929061901273685835922) (lf 8265123225404600696878) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 891817741928415288) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 7248314404) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230805) (lf 1008892084880637976) (lf 121506572230805) (lf 121506572230805)) (node (lf 67623924949035) (lf 15033172040) (lf 67623924949035) (lf 67623924949035)) (node (lf 942187) (lf 666607514057605128) (lf 942187) (lf 942187)) (node (lf 17249050873) (lf 1044928579018194986) (lf 17249050873) (lf 17249050873))) (node (node (lf 88858040197222780681601030) (lf 102265050841116) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035941177349128326) (lf 9298239993616737894484) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9150666052579048063144) (lf 909801898767892488) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3277117) (lf 8117459203021131530290) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1204357) (lf 3277139) (lf 8560181064089500958776) (lf 1204357)) (node (lf 22542605918217) (lf 8855401011470265925660) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982089117834) (lf 105015977697340) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8389500973) (lf 747678909252026388) (lf 8389500973) (lf 8389500973))) (node (node (lf 10537279627) (lf 13087653934) (lf 10537279627) (lf 10537279627)) (node (lf 26941189349415) (lf 102266124582956) (lf 26941189349415) (lf 26941189349415)) (node (lf 1744981) (lf 105014501081126) (lf 1744981) (lf 1744981)) (node (lf 1117027414004498644) (lf 846770192460890148) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 116558232961156) (lf 9664102416) (lf 116558232961156) (lf 116558232961156)) (node (lf 64324987297813) (lf 123151745351732) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241869853) (lf 122609103093828) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658288700) (lf 91264028901414) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778263) (lf 119852807651352) (lf 778263) (lf 778263)) (node (lf 68723570860085) (lf 136354475212896) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047258181) (lf 747672308155727880) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 101162317971504) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3195235) (lf 1098981670956597308) (lf 2483200005)) (node (lf 57727649128457) (lf 11274715176) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405532717255) (lf 891817738707189768) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 6789203541226405904404) (lf 1974385) (lf 1974385))) (node (node (lf 9731956871) (lf 14631067738) (lf 9731956871) (lf 9731956871)) (node (lf 26941189365777) (lf 8855364991469339918380) (lf 26941189365777) (lf 26941189365777)) (node (lf 134705007206611) (lf 1098983323848310826) (lf 134705007206611) (lf 134705007206611)) (node (lf 2039929) (lf 134148203610148) (lf 2039929) (lf 2039929))) (node (node (lf 10330428896601853558792) (lf 136349106503696) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135801968418983) (lf 113261912113206) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766813) (lf 1044943972181205062) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609204125884) (lf 1098969576328691750) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 2214830097) (lf 131948912115736) (lf 2214830097) (lf 2214830097)) (node (lf 138551150198940) (lf 1117010363385823304) (lf 138551150198940) (lf 138551150198940)) (node (lf 6912794663) (lf 74774038839304) (lf 6912794663) (lf 6912794663)) (node (lf 3260709) (lf 1044943972181000240) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355835527) (lf 3375481) (lf 108858899480644) (lf 13355835527)) (node (lf 32438747488267) (lf 136350717116456) (lf 32438747488267) (lf 32438747488267)) (node (lf 7584096335) (lf 860290892853379092) (lf 7584096335) (lf 7584096335)) (node (lf 16846332147) (lf 8117414150532183326740) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970662170760) (lf 1008923975214694486) (lf 87970662170760) (lf 87970662170760)) (node (lf 63225878470707) (lf 8855274920576303972398) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798001593970114710) (lf 105015306387506) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283577) (lf 103358656905252) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698373275) (lf 9150548910053085855760) (lf 14698373275) (lf 14698373275)) (node (lf 66524279119897) (lf 116560715481146) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827035) (lf 115455969452114) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 1044928579018031146) (lf 2023663) (lf 2023663))) (node (node (lf 29140078370853) (lf 8855193845887406506012) (lf 29140078370853) (lf 29140078370853)) (node (lf 5704851525) (lf 9150548944137946316878) (lf 5704851525) (lf 5704851525)) (node (lf 108807751488355205487820872) (lf 846751503984590856) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326259) (lf 828760195219259442) (lf 3326259) (lf 3326259)))) (node (node (node (lf 79174032212100) (lf 3441023) (lf 909835983628353606) (lf 79174032212100)) (node (lf 8633913990596238000266) (lf 9298239969427482083368) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102158438020456222141603906) (lf 12818186276) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676557187077582389332) (lf 8560235087493820203028) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1220629) (lf 7895909104260166680592) (lf 1220629) (lf 1220629)) (node (lf 64325255864371) (lf 981884780365135924) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733373595) (lf 1044940129259290680) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980598971) (lf 108858899480612) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805813397) (lf 783718697226534936) (lf 10805813397) (lf 10805813397)) (node (lf 103916399648939) (lf 116562057658446) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 7305577260705321746440) (lf 1990885) (lf 1990885)) (node (lf 17249018081) (lf 990885383758381098) (lf 17249018081) (lf 17249018081))) (node (node (lf 100617059377319) (lf 119857237147676) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259987013) (lf 8855446079352376918102) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621449384) (lf 9003001974662858768392) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3178821) (lf 9003001997752602951730) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 909828287046959160) (lf 1204359)) (node (lf 57727649128487) (lf 9150593952646429409308) (lf 57727649128487) (lf 57727649128487)) (node (lf 614469) (lf 12818677855) (lf 614469) (lf 614469)) (node (lf 7584210991) (lf 765693305077186580) (lf 7584210991) (lf 7584210991))) (node (node (lf 11611021445) (lf 548916) (lf 11611021445) (lf 11611021445)) (node (lf 91277957943850287122169870) (lf 116559775957036) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135158341) (lf 91266713640998) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147447) (lf 1044928579017981988) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691192343) (lf 1008885487811067920) (lf 3691192343) (lf 3691192343)) (node (lf 31339772796967) (lf 1008919572671742004) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389402717) (lf 120952655151172) (lf 8389402717) (lf 8389402717)) (node (lf 139105067245789) (lf 801731997700866086) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319055) (lf 1080963973643681816) (lf 1319055) (lf 1319055)) (node (lf 33538661785629) (lf 954876376337989704) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315693605) (lf 7453232278088559411208) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 909830483788398640) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 8117477222917199183932) (lf 10000343173)) (node (lf 128104447402121) (lf 1080956277062271016) (lf 128104447402121) (lf 128104447402121)) (node (lf 1071978770998051014) (lf 990896930509520904) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584161841) (lf 8560090972305744085012) (lf 7584161841) (lf 7584161841))) (node (node (lf 13892706443) (lf 16107462768) (lf 13892706443) (lf 13892706443)) (node (lf 62125695688721) (lf 8855446056262632734764) (lf 62125695688721) (lf 62125695688721)) (node (lf 16443416725) (lf 12818350128) (lf 16443416725) (lf 16443416725)) (node (lf 13872528070710259515448) (lf 891810587452260388) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1946378259) (lf 981863889644355600) (lf 1946378259) (lf 1946378259)) (node (lf 9076653869361651925142) (lf 136351656640566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053717661) (lf 945866978798223434) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007735) (lf 8560235097389424853030) (lf 1007735) (lf 1007735))) (node (node (lf 6509830161) (lf 1135023662652096536) (lf 6509830161) (lf 6509830161)) (node (lf 516151) (lf 1117012562409111624) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 8560090965708674318344) (lf 15638257831) (lf 15638257831)) (node (lf 3211559) (lf 990907372917112880) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7305658333200028598407) (lf 3506553) (lf 1044946171204288580) (lf 7305658333200028598407)) (node (lf 90068884532266470469812234) (lf 1008898681950765096) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 925769) (lf 909832138022010900) (lf 925769) (lf 925769)) (node (lf 16577880243) (lf 891794094777991188) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 1135030262339436640) (lf 5570207763) (lf 5570207763)) (node (lf 102816619585683) (lf 116559910174766) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711950549) (lf 945860937054306354) (lf 16711950549) (lf 16711950549)) (node (lf 17249018089) (lf 1044938474622779428) (lf 17249018089) (lf 17249018089))) (node (node (lf 10478020867438799962132) (lf 9150566924451595370512) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12416630952) (lf 136351925076026) (lf 12416630952) (lf 12416630952)) (node (lf 12987084341976450695200) (lf 120959097733212) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445859000902036996286) (lf 8560090984400371990570) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88255274414891845003001860) (lf 95667980976156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821735768226848834) (lf 8855446074954330406990) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136905372803303) (lf 990866690986770440) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408183) (lf 8560136024794692288562) (lf 3408183) (lf 3408183)))) (node (node (node (lf 92368641532036) (lf 89619861930000) (lf 1044943972449714246) (lf 92368641532036)) (node (lf 33538393350187) (lf 11543150636) (lf 33538393350187) (lf 33538393350187)) (node (lf 120410953392339) (lf 6375899172) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676543674628493180980) (lf 1044916484659019796) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 46732801155093) (lf 7600815242275805528080) (lf 46732801155093) (lf 46732801155093)) (node (lf 29140480991253) (lf 954865381221548084) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675210) (lf 105015977476156) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 111057922768932) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719763613) (lf 1008898681950502936) (lf 121508719763613) (lf 121508719763613)) (node (lf 138001394393259) (lf 131955220676686) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990887) (lf 747672307484622856) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 846774590507466800) (lf 3187075) (lf 3187075))) (node (node (lf 127005875314855) (lf 138548935098396) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259986953) (lf 9150593986731289870426) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181262891) (lf 81367081975828) (lf 7181262891) (lf 7181262891)) (node (lf 3342661) (lf 846777889579302968) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 891813885987291192) (lf 90117)) (node (lf 8486322024707362447522) (lf 7896134290838605381660) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663051) (lf 9298276029010826690656) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 891794094777729044) (lf 15772246187) (lf 15772246187))) (node (node (lf 1269899) (lf 100066497314840) (lf 9003002015344788996178) (lf 1269899)) (node (lf 33538393350181) (lf 1008900880973856812) (lf 33538393350181) (lf 33538393350181)) (node (lf 133605361377491) (lf 127556167467044) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028069) (lf 846767993437601828) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 83418980840616371454885892) (lf 7600833256674315042832) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64325524332597) (lf 15033172020) (lf 64325524332597) (lf 64325524332597)) (node (lf 1810525) (lf 105015977803836) (lf 1810525) (lf 1810525)) (node (lf 68727732019293) (lf 120953527566372) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8117414157133615939732) (lf 954857684640038936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9224227824150620029098) (lf 136353669906516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925283) (lf 846751500763168776) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 846777889042399280) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3490139) (lf 1044936275868319800) (lf 1597579)) (node (lf 26940786647049) (lf 6715398561528040243240) (lf 26940786647049) (lf 26940786647049)) (node (lf 7315628107) (lf 860280996443275272) (lf 7315628107) (lf 7315628107)) (node (lf 16175194287) (lf 846758097833033748) (lf 16175194287) (lf 16175194287))) (node (node (lf 94567664795780) (lf 12483584058) (lf 94567664795780) (lf 94567664795780)) (node (lf 131403384938639) (lf 954857684640268332) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045589) (lf 105014769516586) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 103358119936036) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159239) (lf 102264245534736) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730989123407757334) (lf 1135023662652096564) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556701) (lf 14966161476) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224522429) (lf 828753598149492774) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1826971) (lf 15033171992) (lf 1826971) (lf 1826971)) (node (lf 11658900734476825231388) (lf 1135020364117164104) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 16376463589) (lf 8560054936911655288840) (lf 16376463589) (lf 16376463589)) (node (lf 3490077) (lf 108856349327408) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3342701) (lf 9003002003250161090620) (lf 4765048839)) (node (lf 1044936279962468488) (lf 11274879016) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 647241) (lf 1098983321566609416) (lf 647241) (lf 647241)) (node (lf 140753663541480) (lf 7453313349478921994260) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1187857) (lf 113260637044808) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 1080959575597154350) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16577650899) (lf 127556167467056) (lf 16577650899) (lf 16577650899)) (node (lf 16712130805) (lf 846777889042399268) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537361547) (lf 8265069165716397735952) (lf 10537361547) (lf 10537361547)) (node (lf 31339772813337) (lf 8265123229802647207990) (lf 31339772813337) (lf 31339772813337)) (node (lf 1135030266232471708) (lf 111057922941002) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105591) (lf 828755793683021866) (lf 2105591) (lf 2105591))) (node (node (lf 303139) (lf 1080987063388209176) (lf 303139) (lf 303139)) (node (lf 565315) (lf 1135039055815114824) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 8560117987306438590472) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 120953527566384) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 1098993765584617540) (lf 40134926082057)) (node (lf 129204227498123) (lf 8265069178910537269288) (lf 129204227498123) (lf 129204227498123)) (node (lf 7584096329) (lf 1044940126843371540) (lf 7584096329) (lf 7584096329)) (node (lf 2007157) (lf 81371108769812) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 954842291477086224) (lf 14161191059) (lf 14161191059)) (node (lf 1089973376620322978) (lf 136351119769646) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16644833492) (lf 860290895269298232) (lf 16644833492) (lf 16644833492)) (node (lf 8389615723) (lf 115454224400420) (lf 8389615723) (lf 8389615723))) (node (node (lf 10478164998020239958036) (lf 10469212184) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1531963) (lf 14227767368) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 1099005865245966440) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 9002839863767970807850) (lf 8658034801) (lf 8658034801))) (node (node (lf 56628540153895) (lf 1080949679992504348) (lf 56628540153895) (lf 56628540153895)) (node (lf 118211393151111) (lf 8265123246295321624660) (lf 118211393151111) (lf 118211393151111)) (node (lf 136904835899561) (lf 8560181037701221892104) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391803) (lf 1044932977064706098) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 1044936275599589432) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 8855392004271011168284) (lf 1384489) (lf 1384489)) (node (lf 129207314800843) (lf 12818571312) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389533805) (lf 1098959680723779604) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476885643) (lf 11544059948) (lf 1098999263142969436) (lf 11476885643)) (node (lf 12684992683) (lf 819749695013699628) (lf 12684992683) (lf 12684992683)) (node (lf 8929188018558074372242) (lf 860285396503117862) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618513108) (lf 91266713174052) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 85771907383428) (lf 95667175669776) (lf 85771907383428) (lf 85771907383428)) (node (lf 33538661720085) (lf 113254932742196) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241869909) (lf 108858027065412) (lf 6241869909) (lf 6241869909)) (node (lf 68727329235005) (lf 134148204101668) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 221207) (lf 11677319192) (lf 221207) (lf 221207)) (node (lf 1548349) (lf 123159932829786) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 1044909887320260616) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 945857082320945200) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 990895278289092668) (lf 1409359877)) (node (lf 57727112224777) (lf 7600842277067709333544) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315628101) (lf 860288693024784392) (lf 7315628101) (lf 7315628101)) (node (lf 16040911023) (lf 1044916484390125588) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 13825761358) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664227982) (lf 1135001672419442732) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832804051) (lf 990896932791222314) (lf 14832804051) (lf 14832804051)) (node (lf 16577781943) (lf 120952453464100) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759285257) (lf 117657408552976) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107859607) (lf 1135030259721961524) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890977949) (lf 945864786217418822) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345000124) (lf 990883183661187110) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191210140627507527822) (lf 116553870278680) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 139100905906333) (lf 1080980466318344264) (lf 139100905906333) (lf 139100905906333)) (node (lf 7047274535) (lf 74771354484744) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 127550328700976) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3309941) (lf 945864778902454340) (lf 11208302727)) (node (lf 32438747504683) (lf 119858042454056) (lf 32438747504683) (lf 32438747504683)) (node (lf 6510207049) (lf 105013292957716) (lf 6510207049) (lf 6510207049)) (node (lf 7852679219) (lf 828743702544842772) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035244966473436872712) (lf 1008919579315667022) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1466419) (lf 8855256906177794457646) (lf 1466419) (lf 1466419)) (node (lf 16577650839) (lf 134153237332016) (lf 16577650839) (lf 16577650839)) (node (lf 16712130745) (lf 1044936275599491108) (lf 16712130745) (lf 16712130745))) (node (node (lf 14698111123) (lf 8855391997673941401616) (lf 14698111123) (lf 14698111123)) (node (lf 66524279136281) (lf 9150666024534118629430) (lf 66524279136281) (lf 66524279136281)) (node (lf 778327) (lf 1044950575089516626) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 909820588183650346) (lf 2056439) (lf 2056439))) (node (node (lf 1368227) (lf 92369446043676) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 8043744299713359953998) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 7305757404690416893960) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244337) (lf 6936804531906789441586) (lf 3244337) (lf 3244337)))) (node (node (node (lf 92918464454791) (lf 3359103) (lf 127550597431364) (lf 92918464454791)) (node (lf 6862972516324592599178) (lf 8265123222106065813544) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396716473472877395984) (lf 1098983322371915796) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 68727597867061) (lf 8117477200926966628372) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161240211) (lf 702640710196887568) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286643) (lf 12214255668) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510733439179) (lf 909832140437930040) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 134148203773988) (lf 16980599027) (lf 16980599027))) (node (node (lf 12684861595) (lf 1080949679992307736) (lf 12684861595) (lf 12684861595)) (node (lf 94905178124558541550665770) (lf 16107044936) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 106994141370981130044981282) (lf 6567707497755597504520) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 93465736675370) (lf 17249050865) (lf 17249050865))) (node (node (lf 88859811120685952419553314) (lf 10469572636) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1035945575395639430) (lf 8265123247394833252438) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992019110461608) (lf 9002956938666584981512) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326269) (lf 9002902918560800620594) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1335429) (lf 3293523) (lf 891813888537444408) (lf 1335429)) (node (lf 57727112241189) (lf 8265123215508996046876) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053955576127045770) (lf 12818571332) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 110016824881924623630630956) (lf 9002758786880050085908) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11611021451) (lf 100066497314868) (lf 11611021451) (lf 11611021451)) (node (lf 26941189349391) (lf 7822257251347178405932) (lf 26941189349391) (lf 26941189349391)) (node (lf 51132995625029) (lf 945860936248999974) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135041812513980628) (lf 93463052107812) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954848892909928580) (lf 79169669464080) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93091568025198314593337380) (lf 131948912115764) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725718605853) (lf 115461539381316) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 1044926379994775590) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86441664369572614215221262) (lf 131948911951896) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 33539064438813) (lf 138553498501216) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047258149) (lf 6789149491433807593480) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 1098979471933243440) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 8117459208518689669180) (lf 4630683653)) (node (lf 57728185999369) (lf 92363808997416) (lf 57728185999369) (lf 57728185999369)) (node (lf 113813078204559) (lf 891787499385962504) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194665) (lf 6936777493816350752788) (lf 7584194665) (lf 7584194665))) (node (node (lf 11745239183) (lf 14631329882) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688749) (lf 8265096202707324796972) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510330785941) (lf 105015306240048) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528306077753) (lf 828760191729549348) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330428900450345598984) (lf 138548129792016) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 135801968418967) (lf 119858981978166) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103322218709) (lf 108864469827654) (lf 139103322218709) (lf 139103322218709)) (node (lf 1056891) (lf 8560181054193896308774) (lf 1056891) (lf 1056891))) (node (node (lf 6509830173) (lf 963883575726948376) (lf 6509830173) (lf 6509830173)) (node (lf 138551150084252) (lf 1135024762163740744) (lf 138551150084252) (lf 138551150084252)) (node (lf 16040927463) (lf 6789203534629336137736) (lf 16040927463) (lf 16040927463)) (node (lf 3309861) (lf 108858899480624) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3408249) (lf 1098987168514752580) (lf 11208417415)) (node (lf 58827831894059) (lf 138549740404776) (lf 58827831894059) (lf 58827831894059)) (node (lf 6510206993) (lf 105013293121556) (lf 6510206993) (lf 6510206993)) (node (lf 16443662547) (lf 8560136008302017871892) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 1008923977362178134) (lf 1204243) (lf 1204243)) (node (lf 92484965266054652776169490) (lf 9297996778346138517550) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 15101255893) (lf 97862910771250) (lf 15101255893) (lf 15101255893)) (node (lf 16712114409) (lf 891816085010481188) (lf 16712114409) (lf 16712114409))) (node (node (lf 8043618171440365453450) (lf 9298122862643030704144) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 66524279021593) (lf 119859250413626) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827031) (lf 1098993770618060882) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 93465736511530) (lf 2023615) (lf 2023615))) (node (node (lf 88253503491431971867082756) (lf 774704901304713244) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115941660810297348) (lf 9298122896727891165262) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205487820840) (lf 891787497708224520) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424565) (lf 9002839868166017318962) (lf 3424565) (lf 3424565)))) (node (node (node (lf 756683911430455428) (lf 3506559) (lf 8560280150977884684358) (lf 756683911430455428)) (node (lf 8633913991695749628042) (lf 9298275998224501112872) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438002440724053245970) (lf 105015708942372) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582389300) (lf 9002956945263654748180) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 15944596496389) (lf 6346436645261274316816) (lf 15944596496389) (lf 15944596496389)) (node (lf 33538661834789) (lf 1080963973643681844) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003407855819) (lf 1044936275599810616) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 1098987168514752548) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914654638229) (lf 92362466721816) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399648923) (lf 117661569302606) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876163) (lf 7748299118475156291592) (lf 1876163) (lf 1876163)) (node (lf 17248952545) (lf 1044928579286925354) (lf 17248952545) (lf 17248952545))) (node (node (lf 96218610196615) (lf 123155772080156) (lf 96218610196615) (lf 96218610196615)) (node (lf 40136939708425) (lf 9150593984532266614870) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 1044909887589253128) (lf 1925227) (lf 1925227)) (node (lf 3195205) (lf 1044932977333436466) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 8560235107285029503032) (lf 1335431)) (node (lf 31338833174537) (lf 94569274638376) (lf 31338833174537) (lf 31338833174537)) (node (lf 761931) (lf 860268901815189512) (lf 761931) (lf 761931)) (node (lf 7449731119) (lf 765693307761541140) (lf 7449731119) (lf 7449731119))) (node (node (lf 11611119761) (lf 1597492) (lf 11611119761) (lf 11611119761)) (node (lf 91277957943849737030778894) (lf 123156845821996) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 46734814781461) (lf 1098983323579875366) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 93465736462372) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838675991) (lf 1080943082922737680) (lf 5838675991) (lf 5838675991)) (node (lf 30239992635415) (lf 1080977167783411764) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321693) (lf 127556167467076) (lf 6510321693) (lf 6510321693)) (node (lf 139105067245757) (lf 8560090982201348735014) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1564833) (lf 589848) (lf 1564833) (lf 1564833)) (node (lf 68723570810925) (lf 963883575726948424) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852564549) (lf 8560036922513145774088) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 990895278289027120) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1220741) (lf 3309929) (lf 909830486070214716) (lf 1220741)) (node (lf 128105521160329) (lf 100066832859176) (lf 128105521160329) (lf 128105521160329)) (node (lf 999912930287337614) (lf 1044940126038065160) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663541480) (lf 801722104780570644) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745222791) (lf 16107724912) (lf 11745222791) (lf 11745222791)) (node (lf 26941055115281) (lf 819750793317351470) (lf 26941055115281) (lf 26941055115281)) (node (lf 1098999269653364884) (lf 6375899184) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13872496543863466164280) (lf 990889780730806308) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3959660571) (lf 1008885487811231760) (lf 3959660571) (lf 3959660571)) (node (lf 9076653869361651826838) (lf 981884780365283382) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232520916) (lf 990902981514461258) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1007711) (lf 9002956955159259398182) (lf 1007711) (lf 1007711))) (node (node (lf 10805813393) (lf 1080981565829988376) (lf 10805813393) (lf 10805813393)) (node (lf 516143) (lf 1135026961187029064) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 9002812823478508863496) (lf 16040911047) (lf 16040911047)) (node (lf 3227943) (lf 1044950569250865200) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3187075) (lf 111057922768964) (lf 1122313)) (node (lf 102816082665643) (lf 1080956277062434856) (lf 102816082665643) (lf 102816082665643)) (node (lf 598033) (lf 909808494965243924) (lf 598033) (lf 598033)) (node (lf 16846315731) (lf 909808493555908628) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 702640708586242064) (lf 5570453523) (lf 5570453523)) (node (lf 133603213631667) (lf 117659421818926) (lf 133603213631667) (lf 133603213631667)) (node (lf 15034138836) (lf 990896933328093234) (lf 15034138836) (lf 15034138836)) (node (lf 141303956185273) (lf 103361341259812) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10478164982626875818004) (lf 9298140877041540218896) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 136351858475176) (lf 138550948364346) (lf 136351858475176) (lf 136351858475176)) (node (lf 17248821469) (lf 120953527591004) (lf 17248821469) (lf 17248821469)) (node (lf 2105473) (lf 6936804527508742930474) (lf 2105473) (lf 2105473))) (node (node (lf 88255274414894044026257412) (lf 10469408796) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98530627489893313900199942) (lf 9150593980134220103758) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404841) (lf 1044909887320522760) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506487) (lf 846774593728774194) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1138699) (lf 927831143100301328) (lf 9003056051943247773766) (lf 1138699)) (node (lf 59926672416811) (lf 94562832252972) (lf 59926672416811) (lf 59926672416811)) (node (lf 133605092925651) (lf 108864469516324) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434676557187076642734132) (lf 9003056024455457079316) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 46732801187861) (lf 8264898028930557345808) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412517) (lf 589876) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191345281055680184474) (lf 103360468910140) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 990907372917112868) (lf 16846119099) (lf 16846119099))) (node (node (lf 12684861589) (lf 1080956277062172696) (lf 12684861589) (lf 12684861589)) (node (lf 138001394393243) (lf 136353267253326) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892547) (lf 765686706262540296) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 97861098684464) (lf 3219847) (lf 3219847))) (node (node (lf 127004935774343) (lf 954848888547246108) (lf 127004935774343) (lf 127004935774343)) (node (lf 7047028805) (lf 9150666044325327929434) (lf 7047028805) (lf 7047028805)) (node (lf 16040943819) (lf 801722100888141844) (lf 16040943819) (lf 16040943819)) (node (lf 3162439) (lf 7305757431078695960632) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 909828284765208632) (lf 155653)) (node (lf 8486285992611741450374) (lf 8265069172313467502620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107553867) (lf 105012488036360) (lf 6107553867) (lf 6107553867)) (node (lf 1126030764498567338) (lf 945837291111481364) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1400971) (lf 1335320) (lf 1044950569519480914) (lf 1400971)) (node (lf 59926672416805) (lf 1080958476085526572) (lf 59926672416805) (lf 59926672416805)) (node (lf 133605092909203) (lf 12818677796) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028053) (lf 91264028819492) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 83418980840616371656237060) (lf 7822194185559232315408) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339638464533) (lf 16107044916) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510321755) (lf 103361341546556) (lf 6510321755) (lf 6510321755)) (node (lf 70926889558125) (lf 1098999263142838308) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 270363) (lf 981879282806915096) (lf 270363) (lf 270363)) (node (lf 9224227824150620029082) (lf 138552693194836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990851) (lf 74771354386440) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 101159633616944) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3318163) (lf 1098979471933669432) (lf 1335443)) (node (lf 57727649128485) (lf 6862972514117985091624) (lf 57727649128485) (lf 57727649128485)) (node (lf 761925) (lf 765686709819359240) (lf 761925) (lf 761925)) (node (lf 16040943823) (lf 81368424251412) (lf 16040943823) (lf 16040943823))) (node (node (lf 94568470151306) (lf 13087752250) (lf 94568470151306) (lf 94568470151306)) (node (lf 855780147877691534) (lf 981879282807144492) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 891817740988891178) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 4563796004) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642887) (lf 9664266256) (lf 14429642887) (lf 14429642887)) (node (lf 101717107957927) (lf 1008923970718318644) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369885) (lf 134153237332036) (lf 8389369885) (lf 8389369885)) (node (lf 139104664395965) (lf 9002839861568947552294) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1237135) (lf 16107044888) (lf 1237135) (lf 1237135)) (node (lf 103916399599773) (lf 963886874261880904) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892455) (lf 765686710691774472) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 111055641018416) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79187223900077411688054791) (lf 3285391) (lf 1044938474891575356) (lf 79187223900077411688054791)) (node (lf 1044936279962468488) (lf 113260972589096) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 794703) (lf 105013292859412) (lf 794703) (lf 794703)) (node (lf 17181843688) (lf 7748461254658811691028) (lf 17181843688) (lf 17181843688))) (node (node (lf 26939175854089) (lf 123156241842248) (lf 26939175854089) (lf 26939175854089)) (node (lf 11216124826914795126824) (lf 1135002771930906670) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14430134423) (lf 127550328922160) (lf 14430134423) (lf 14430134423)) (node (lf 136905775554745) (lf 101159633616932) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550643867) (lf 8855364976076177129488) (lf 12550643867) (lf 12550643867)) (node (lf 66524279136309) (lf 8855419040162426601526) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826911) (lf 122609103372362) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 846770192460939306) (lf 2105583) (lf 2105583))) (node (node (lf 319523) (lf 1135030259721961496) (lf 319523) (lf 319523)) (node (lf 581699) (lf 7896161339924160348238) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 828737105475076104) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408175) (lf 1098999263142838320) (lf 3408175) (lf 3408175)))) (node (node (node (lf 79790579942186610048679940) (lf 3441021) (lf 1044956066809086020) (lf 79790579942186610048679940)) (node (lf 102816082649227) (lf 8855364989270316662824) (lf 102816082649227) (lf 102816082649227)) (node (lf 6510157841) (lf 1044916484390510612) (lf 6510157841) (lf 6510157841)) (node (lf 66528306159701) (lf 1098959680724041748) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12013723795) (lf 963849490866044944) (lf 12013723795) (lf 12013723795)) (node (lf 1089971177395601554) (lf 138550143057966) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1794139) (lf 105015709040696) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 120952453627940) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361557) (lf 85766739034136) (lf 10537361557) (lf 10537361557)) (node (lf 33539064487979) (lf 14362001480) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 134153237332076) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 846770195682263082) (lf 8658034785) (lf 8658034785))) (node (node (lf 30239724199943) (lf 1134992876326256668) (lf 30239724199943) (lf 30239724199943)) (node (lf 1035945575865442498) (lf 8855446078252865290324) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136905372803241) (lf 891787500258377736) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440955) (lf 97863783186482) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 101162318069816) (lf 1106053)) (node (lf 26940786663461) (lf 9298113862040845713436) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416439435) (lf 105015306608690) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584194605) (lf 747678906567671828) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624369291) (lf 11678277678) (lf 1099005860212736104) (lf 13624369291)) (node (lf 12617883818) (lf 7822239236948668891180) (lf 12617883818) (lf 12617883818)) (node (lf 8929206032956583854226) (lf 860288695038050342) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863588) (lf 93461709930532) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 954848892909928580) (lf 7895990169053459496976) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 64325524299813) (lf 116553870278708) (lf 64325524299813) (lf 64325524299813)) (node (lf 51133398294557) (lf 111063492804676) (lf 51133398294557) (lf 51133398294557)) (node (lf 68726792364093) (lf 765703199339659302) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 778267) (lf 426008) (lf 778267) (lf 778267)) (node (lf 33539064504365) (lf 131956025983066) (lf 33539064504365) (lf 33539064504365)) (node (lf 7315726437) (lf 74774038741000) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 990893079265738800) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 1044938474622844988) (lf 2483101701)) (node (lf 31339370061833) (lf 7822203205952626606120) (lf 31339370061833) (lf 31339370061833)) (node (lf 1695823) (lf 105012487815176) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 81371108605972) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301985295) (lf 13826023502) (lf 5301985295) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 7822347323339725979692) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443416787) (lf 105014769844266) (lf 16443416787) (lf 16443416787)) (node (lf 16577650871) (lf 127550328537124) (lf 16577650871) (lf 16577650871))) (node (node (lf 84626873552489231146975240) (lf 123154966773776) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 135802102669479) (lf 7822257256844736544822) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766869) (lf 990900782491205702) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153060609606779068) (lf 1044926379994939430) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1318945) (lf 117653516124184) (lf 1318945) (lf 1318945)) (node (lf 103916332482716) (lf 981902372551442504) (lf 103916332482716) (lf 103916332482716)) (node (lf 7449927719) (lf 891787497708060680) (lf 7449927719) (lf 7449927719)) (node (lf 3195173) (lf 7248314416) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3342709) (lf 990900775847247940) (lf 13355786375)) (node (lf 32438613270539) (lf 123156577386536) (lf 32438613270539) (lf 32438613270539)) (node (lf 7583948873) (lf 860285395295158292) (lf 7583948873) (lf 7583948873)) (node (lf 7718199347) (lf 9002839851673342902292) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956873) (lf 1008922875703066708) (lf 9731956873) (lf 9731956873)) (node (lf 32439284441139) (lf 102266258800686) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116164807) (lf 860288695843356722) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283625) (lf 101162317971492) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550627467) (lf 8043744265628499492880) (lf 12550627467) (lf 12550627467)) (node (lf 31339638497305) (lf 12482838586) (lf 31339638497305) (lf 31339638497305)) (node (lf 778319) (lf 1044950569250971730) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 945849385739485226) (lf 2056431) (lf 2056431))) (node (node (lf 1400995) (lf 756690504137375772) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 8265105228598277226574) (lf 1663171) (lf 1663171)) (node (lf 62129453998121) (lf 8117414143935113560072) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162419) (lf 7305739413381651562546) (lf 3162419) (lf 3162419)))) (node (node (node (lf 92918464454789) (lf 3383707) (lf 1099005860212703300) (lf 92918464454789)) (node (lf 8633913991695816810658) (lf 8855446054063609479208) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1728595) (lf 105014500835364) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 909808495837659156) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161436819) (lf 85771570872336) (lf 14161436819) (lf 14161436819)) (node (lf 31339638579237) (lf 100060390408244) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510733439131) (lf 945860937456959544) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599019) (lf 990900775847247908) (lf 16980599019) (lf 16980599019))) (node (node (lf 14832345243) (lf 1134992876326060056) (lf 14832345243) (lf 14832345243)) (node (lf 94905178124558541550665754) (lf 16643981384) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 6789068426640514777096) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 891806191956049962) (lf 17249050849) (lf 17249050849))) (node (node (lf 88859811084653856798556166) (lf 113260167282716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 8855419057754612645974) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020816129425576) (lf 8560280116893024223240) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3350935) (lf 8560280139982768406578) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3342675) (lf 9002902921859335503928) (lf 1597573)) (node (lf 31339370061863) (lf 8855419025868775440412) (lf 31339370061863) (lf 31339370061863)) (node (lf 1053962173196812426) (lf 115461539487826) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1957999) (lf 765693303735009300) (lf 1957999) (lf 1957999))) (node (node (lf 11611119755) (lf 426019) (lf 11611119755) (lf 11611119755)) (node (lf 26941189316623) (lf 11543314476) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327672045651) (lf 990896932522786854) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982748884) (lf 891806189405683748) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 116558702747780) (lf 927820693310439440) (lf 116558702747780) (lf 116558702747780)) (node (lf 93091568025198314593222676) (lf 138546787188788) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510321749) (lf 115455096930372) (lf 6510321749) (lf 6510321749)) (node (lf 114852565098911132447113276) (lf 91266713255974) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1319067) (lf 12214255640) (lf 1319067) (lf 1319067)) (node (lf 68723570860077) (lf 136355548954736) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852630117) (lf 747672309497905160) (lf 7852630117) (lf 7852630117)) (node (lf 3326229) (lf 103358656905264) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630814725) (lf 3342691) (lf 8560181066288524214332) (lf 4630814725)) (node (lf 101716168335497) (lf 927833887449972776) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532717199) (lf 909832137216704520) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722695729) (lf 801722102096216084) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13892722831) (lf 15033720928) (lf 13892722831) (lf 13892722831)) (node (lf 26941189333009) (lf 8855392013067104190508) (lf 26941189333009) (lf 26941189333009)) (node (lf 16443482325) (lf 105015708942384) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710259515496) (lf 846774590507466788) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10330428900450345582600) (lf 927820693310603280) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 7010591510958326464662) (lf 123157516910646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890928797) (lf 108858899685446) (lf 123709890928797) (lf 123709890928797)) (node (lf 1056887) (lf 8560199068592405823526) (lf 1056887) (lf 1056887))) (node (node (lf 2214797329) (lf 1008919572671741976) (lf 2214797329) (lf 2214797329)) (node (lf 1564735) (lf 1008926169741606984) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 801715505026449416) (lf 16577798375) (lf 16577798375)) (node (lf 3326245) (lf 990902974870536240) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3424633) (lf 945866977925742660) (lf 13355901063)) (node (lf 90068884532267570048622626) (lf 927833887450136616) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 7583948817) (lf 81370236354580) (lf 7583948817) (lf 7583948817)) (node (lf 16443662515) (lf 846758101054357524) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 1080987063388209187) (lf 1543675923) (lf 1543675923)) (node (lf 92487031301390908245950482) (lf 11677532206) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16711868629) (lf 891817741525762098) (lf 16711868629) (lf 16711868629)) (node (lf 136905641238713) (lf 909830483788398628) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1286173) (lf 8265123208911926280208) (lf 1286173) (lf 1286173)) (node (lf 11511025036863824265240) (lf 123157785346106) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1827023) (lf 1044956072647655516) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 6789203553321033809962) (lf 1958111) (lf 1958111))) (node (node (lf 88255274414894044227608610) (lf 94568469331996) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630279) (lf 8265123242996786741326) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 909801896486141960) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3506485) (lf 846774591044419634) (lf 3506485) (lf 3506485)))) (node (node (node (lf 92368171745412) (lf 10939924496) (lf 990900776921169990) (lf 92368171745412)) (node (lf 1417261) (lf 95669054717996) (lf 1417261) (lf 1417261)) (node (lf 102158438020455122562727954) (lf 105015977410596) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187077582258228) (lf 990873289130475540) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 29139004497941) (lf 756683905725431824) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538661834773) (lf 12482723892) (lf 33538661834773) (lf 33538661834773)) (node (lf 120410684874907) (lf 105015709368376) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 990902974870536228) (lf 16846315707) (lf 16846315707))) (node (node (lf 12684894365) (lf 11274616856) (lf 12684894365) (lf 12684894365)) (node (lf 138001394393267) (lf 119860592590926) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876131) (lf 8559955857719852957704) (lf 1876131) (lf 1876131)) (node (lf 1157563659344281824) (lf 1098971775352274986) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 127005338443943) (lf 131951865233436) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028807) (lf 9298167937122211463254) (lf 7047028807) (lf 7047028807)) (node (lf 7315742795) (lf 9003056017858387312648) (lf 7315742795) (lf 7315742795)) (node (lf 3260741) (lf 9003056040948131495986) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 9002956965054864048184) (lf 1597575)) (node (lf 57728185999399) (lf 774711499716657192) (lf 57728185999399) (lf 57728185999399)) (node (lf 893003) (lf 105012487553032) (lf 893003) (lf 893003)) (node (lf 16175194347) (lf 9002776801278559600660) (lf 16175194347) (lf 16175194347))) (node (node (lf 11611119749) (lf 116559171977268) (lf 11611119749) (lf 11611119749)) (node (lf 96218744414351) (lf 131952938975276) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 105014769352746) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130803) (lf 1098971775351734308) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691175943) (lf 1134986279256490000) (lf 3691175943) (lf 3691175943)) (node (lf 65424633258023) (lf 981901273039798324) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057693) (lf 127550328922180) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067049149) (lf 828753595465138214) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1269911) (lf 13825064984) (lf 1269911) (lf 1269911)) (node (lf 68723570810909) (lf 981897974504865864) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852564517) (lf 747672312182259720) (lf 7852564517) (lf 7852564517)) (node (lf 3375389) (lf 1044938474622779440) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3342697) (lf 945859283089244220) (lf 1105927)) (node (lf 101166412513416) (lf 819747495990444072) (lf 101166412513416) (lf 101166412513416)) (node (lf 1071978770998050958) (lf 1044909887320743944) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753663541480) (lf 9002812830075578630164) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892706439) (lf 16644333688) (lf 13892706439) (lf 13892706439)) (node (lf 62125695672361) (lf 837765192095268910) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761367) (lf 111063492804656) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259417144) (lf 1044932977064558628) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6107144219) (lf 1080943082922901520) (lf 6107144219) (lf 6107144219)) (node (lf 9076653868811560468630) (lf 1008906378532159542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008927827197329564) (lf 990902975072010314) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 974943) (lf 990883184735125542) (lf 974943) (lf 974943))) (node (node (lf 15100813469) (lf 1008926169741606936) (lf 15100813469) (lf 15100813469)) (node (lf 1564859) (lf 1080987063388209224) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 6936804508817045258248) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 115455969345584) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 1098989367538040900) (lf 22541666230281)) (node (lf 96218878664843) (lf 1116985074618269736) (lf 96218878664843) (lf 96218878664843)) (node (lf 925793) (lf 945860935041040404) (lf 925793) (lf 925793)) (node (lf 16846315699) (lf 945837291111743508) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 774698303697911824) (lf 10134659219) (lf 10134659219)) (node (lf 133602945163411) (lf 119858445107246) (lf 133602945163411) (lf 133602945163411)) (node (lf 136354475983060) (lf 1044940128856637490) (lf 136354475983060) (lf 136354475983060)) (node (lf 17249018041) (lf 1098981670956531748) (lf 17249018041) (lf 17249018041))) (node (node (lf 85837127663781805736280084) (lf 8855446040869469945872) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16644513974) (lf 8265096210403906191418) (lf 16644513974) (lf 16644513974)) (node (lf 15101304993) (lf 1098999268176199772) (lf 15101304993) (lf 15101304993)) (node (lf 8658067577) (lf 828755794488393770) (lf 8658067577) (lf 8658067577))) (node (node (lf 1368103) (lf 85766739230748) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 9298167932724164952142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915945) (lf 74774039003144) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277113) (lf 9002857882564526833714) (lf 3277113) (lf 3277113)))) (node (node (node (lf 5033287691) (lf 954852740864573456) (lf 990902975944425546) (lf 5033287691)) (node (lf 33538124898341) (lf 927836086473228332) (lf 33538124898341) (lf 33538124898341)) (node (lf 118211795902611) (lf 111063492804644) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028083) (lf 1098959680724369428) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 83417800140907063963435012) (lf 8855193839290336739344) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64324987412501) (lf 13825065012) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029675162) (lf 945860937725395004) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 115455969345572) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14832345237) (lf 94561490010136) (lf 14832345237) (lf 14832345237)) (node (lf 102816351084699) (lf 138552290541646) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892515) (lf 74770012209160) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 1044932977064558640) (lf 3285391) (lf 3285391))) (node (node (lf 100617059360903) (lf 963856087936204828) (lf 100617059360903) (lf 100617059360903)) (node (lf 4899512329) (lf 9298239996915272777818) (lf 4899512329) (lf 4899512329)) (node (lf 16040943787) (lf 828743699055018004) (lf 16040943787) (lf 16040943787)) (node (lf 3211591) (lf 7453331383668640809016) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 945857082321043512) (lf 286725)) (node (lf 8486322021408760414342) (lf 8043735265026314502172) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7181295691) (lf 105013293342740) (lf 7181295691) (lf 7181295691)) (node (lf 7584194667) (lf 1044916484390027284) (lf 7584194667) (lf 7584194667))) (node (node (lf 1663115) (lf 1597464) (lf 1044956067077619804) (lf 1663115)) (node (lf 59927477755949) (lf 1135001672419278892) (lf 59927477755949) (lf 59927477755949)) (node (lf 8929206034056162730178) (lf 7248535588) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905641205973) (lf 909818389160312868) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117108525670547) (lf 8264916043329066860560) (lf 117108525670547) (lf 117108525670547)) (node (lf 64325255864357) (lf 16643981364) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725987057755) (lf 1098983325056270396) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366109) (lf 127550597431332) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270359) (lf 1008900880973791256) (lf 270359) (lf 270359)) (node (lf 9224227824150619963546) (lf 123159664394326) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990819) (lf 891787497707962376) (lf 1990819) (lf 1990819)) (node (lf 3227913) (lf 891813885987192880) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 891816085010546748) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 95668786282536) (lf 31338833158153) (lf 31338833158153)) (node (lf 892997) (lf 74773166424072) (lf 892997) (lf 892997)) (node (lf 16040943791) (lf 945837291111579668) (lf 16040943791) (lf 16040943791))) (node (node (lf 94568470102148) (lf 1335368) (lf 94568470102148) (lf 94568470102148)) (node (lf 1071961176664260774) (lf 1080958476085690412) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544308438262509879364) (lf 909832139498405930) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880247) (lf 108856349163556) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429905047) (lf 113259361976336) (lf 14429905047) (lf 14429905047)) (node (lf 101717107957911) (lf 1008926169741606964) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709890978005) (lf 134148203995204) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153060609606975708) (lf 846767996659007526) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1564823) (lf 16643981336) (lf 1564823) (lf 1564823)) (node (lf 139100906021037) (lf 981901273039798344) (lf 139100906021037) (lf 139100906021037)) (node (lf 7986815079) (lf 828737101985349640) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 115454224400432) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3178869) (lf 1098981670956924988) (lf 9597689991)) (node (lf 127555698237576) (lf 116559507521576) (lf 127555698237576) (lf 127555698237576)) (node (lf 925775) (lf 860278798225293332) (lf 925775) (lf 925775)) (node (lf 1990771) (lf 8117396136133673811988) (lf 1990771) (lf 1990771))) (node (node (lf 26940249612297) (lf 131952334995528) (lf 26940249612297) (lf 26940249612297)) (node (lf 91882494582086001678942224) (lf 100067235512366) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16577650887) (lf 12818677808) (lf 16577650887) (lf 16577650887)) (node (lf 16712130793) (lf 891813885987192868) (lf 16712130793) (lf 16712130793))) (node (node (lf 14698127515) (lf 7896161305839299887120) (lf 14698127515) (lf 14698127515)) (node (lf 31339772715033) (lf 8855446061760190873654) (lf 31339772715033) (lf 31339772715033)) (node (lf 794719) (lf 1098989372571549770) (lf 794719) (lf 794719)) (node (lf 2105567) (lf 93463052156970) (lf 2105567) (lf 2105567))) (node (node (lf 352291) (lf 1117024657037197336) (lf 352291) (lf 352291)) (node (lf 614467) (lf 8265096221399022469198) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 9002839845076273135624) (lf 1908841) (lf 1908841)) (node (lf 3178801) (lf 127550597431344) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79791760605864921497911300) (lf 3506557) (lf 120953527566404) (lf 79791760605864921497911300)) (node (lf 129205167055019) (lf 9150539916047970631720) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583899665) (lf 105013293449236) (lf 7583899665) (lf 7583899665)) (node (lf 68727597867109) (lf 8560181044298291658772) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161207443) (lf 1116971880478343184) (lf 14161207443) (lf 14161207443)) (node (lf 1089973376418857106) (lf 8265069182209072152622) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104576584825608357357961242) (lf 101161445654584) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 127550328700964) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186389) (lf 981870486713761816) (lf 103914386186389) (lf 103914386186389)) (node (lf 32439015923739) (lf 14630469704) (lf 32439015923739) (lf 32439015923739)) (node (lf 942183) (lf 134148204101727) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 990885382684442666) (lf 8657969249) (lf 8657969249))) (node (node (lf 56628540203047) (lf 100066027552796) (lf 56628540203047) (lf 56628540203047)) (node (lf 963883583311200390) (lf 9298167936022699835476) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117024664621465828) (lf 9002902895471056437256) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506491) (lf 1098976173398458418) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3195219) (lf 1098979471933341752) (lf 1138821)) (node (lf 31338833174565) (lf 8265105201110486532124) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173398212802) (lf 105015709261880) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8389501029) (lf 7748380189865518874644) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624500363) (lf 11677491246) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 8043600165833586163756) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 860290894061338662) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863572) (lf 828755793682972708) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 116558702747794) (lf 819734300642934800) (lf 116558702747794) (lf 116558702747794)) (node (lf 64325524299797) (lf 119852807815220) (lf 64325524299797) (lf 64325524299797)) (node (lf 8389369947) (lf 111057050353732) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419804) (lf 828753594659766310) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 188431) (lf 4832264216) (lf 188431) (lf 188431)) (node (lf 33539064504349) (lf 131956428636256) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852597349) (lf 1098953083654012936) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 1044936275599491120) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3162467) (lf 103361341325372) (lf 4630585349)) (node (lf 57728186064937) (lf 819747494782468136) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302214727) (lf 74773166587912) (lf 5302214727) (lf 5302214727)) (node (lf 8855513644349823500462) (lf 1098959680723877908) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956875) (lf 14362894422) (lf 9731956875) (lf 9731956875)) (node (lf 26941189365801) (lf 8265069181109560524844) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916693) (lf 93465736896554) (lf 14295916693) (lf 14295916693)) (node (lf 9150697582724241866934) (lf 7248150564) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330428900450345598996) (lf 131951059927056) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 100617327796375) (lf 12214403126) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733455517) (lf 1044943978019749958) (lf 121510733455517) (lf 121510733455517)) (node (lf 1139548161054572732) (lf 91266713419814) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 2214830105) (lf 119852807815192) (lf 2214830105) (lf 2214830105)) (node (lf 138551150198956) (lf 1008923970718318664) (lf 138551150198956) (lf 138551150198956)) (node (lf 7986798631) (lf 1044909887320358920) (lf 7986798631) (lf 7986798631)) (node (lf 3227941) (lf 134148203774000) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 1044943972181000260) (lf 11208351879)) (node (lf 58827831877675) (lf 131952670539816) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302198289) (lf 860288693830090772) (lf 5302198289) (lf 5302198289)) (node (lf 16577896691) (lf 846758098370002964) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805715081) (lf 1008922877850550356) (lf 10805715081) (lf 10805715081)) (node (lf 32439284424723) (lf 7822257252446690033710) (lf 32439284424723) (lf 32439284424723)) (node (lf 118211661586583) (lf 860290894866645042) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249018101) (lf 1098979471933243428) (lf 17249018101) (lf 17249018101))) (node (node (lf 14698111115) (lf 8265105194513416765456) (lf 14698111115) (lf 14698111115)) (node (lf 66524279119913) (lf 113262180548666) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843423) (lf 115461539594322) (lf 1843423) (lf 1843423)) (node (lf 2056383) (lf 990885382684278826) (lf 2056383) (lf 2056383))) (node (node (lf 1466531) (lf 8264898035527627112476) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 8855401038958056620110) (lf 1728707) (lf 1728707)) (node (lf 66527500509225) (lf 8560136001704948105224) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195187) (lf 8117396152626348228658) (lf 3195187) (lf 3195187)))) (node (node (node (lf 756683911430455428) (lf 3408255) (lf 134148204101700) (lf 756683911430455428)) (node (lf 8633859947400709554314) (lf 9298167911833444024360) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033618231379) (lf 105014769303588) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 8117513229723985657876) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7748434236364146507923) (lf 7822122127965194256400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 954863182198259764) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003542139083) (lf 990896933730746424) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599003) (lf 1044943972181000228) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730843) (lf 774711497837576216) (lf 121508719730843) (lf 121508719730843)) (node (lf 94905178124558541550600218) (lf 16912449608) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 666607516205088776) (lf 1925349) (lf 1925349)) (node (lf 17249018097) (lf 909820590465564714) (lf 17249018097) (lf 17249018097))) (node (node (lf 88859811120682653817520134) (lf 116558702215196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899528773) (lf 9150566962934502342742) (lf 4899528773) (lf 4899528773)) (node (lf 1117024664621465768) (lf 990866692060708872) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3547567) (lf 990889781804892210) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3490133) (lf 8117477220718175928376) (lf 1138823)) (node (lf 26940786663433) (lf 9298140883638609985564) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634058124478159274122) (lf 127556167467103) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211047) (lf 6936741465019331723284) (lf 7584211047) (lf 7584211047))) (node (node (lf 10537279621) (lf 1335348) (lf 10537279621) (lf 10537279621)) (node (lf 61026184060967) (lf 113261241024556) (lf 61026184060967) (lf 61026184060967)) (node (lf 51132995624981) (lf 1044940128051331110) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147479) (lf 990885382684229668) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 954842291477315600) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 954876376337989684) (lf 1499191) (lf 1499191)) (node (lf 68725987057749) (lf 120959097602116) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792886373586534460) (lf 6789203551122010554406) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319063) (lf 981884780365135896) (lf 1319063) (lf 1319063)) (node (lf 68723570860061) (lf 138554572243056) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 7305658325498614562824) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 891816085010481200) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122437) (lf 3178857) (lf 891816087560699964) (lf 1122437)) (node (lf 128105521160359) (lf 1008898681950601256) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405532684431) (lf 945860934235734024) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194609) (lf 7305712375291212873748) (lf 7584194609) (lf 7584194609))) (node (node (lf 11745222795) (lf 15033983072) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688745) (lf 8265123224305089069100) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832803989) (lf 105015977410608) (lf 14832803989) (lf 14832803989)) (node (lf 113643749955258445950943288) (lf 97861098684452) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1269787) (lf 954842291477479440) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 131953610063926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218653) (lf 1098987173548294214) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056863) (lf 909818391442309158) (lf 1056863) (lf 1056863))) (node (node (lf 6509830169) (lf 1080977167783411736) (lf 6509830169) (lf 6509830169)) (node (lf 516155) (lf 1080983764853276744) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 8117369107938839773192) (lf 15638257863) (lf 15638257863)) (node (lf 3162407) (lf 111057922768944) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 990902974870536260) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 954855485617012776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 794697) (lf 891817739512496148) (lf 794697) (lf 794697)) (node (lf 16577880275) (lf 9002857866071852417044) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 1080987066810892384) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 113261375242286) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16711950551) (lf 909832140035276850) (lf 16711950551) (lf 16711950551)) (node (lf 16712114361) (lf 990895278289027108) (lf 16712114361) (lf 16712114361))) (node (node (lf 51131384569877) (lf 8855419019271705673744) (lf 51131384569877) (lf 51131384569877)) (node (lf 136901614297257) (lf 131953878499386) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843297) (lf 1044956066809110620) (lf 1843297) (lf 1843297)) (node (lf 1958079) (lf 801734196724121642) (lf 1958079) (lf 1958079))) (node (node (lf 88255274378863047984037892) (lf 7822194192156302082076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47834058006599) (lf 8855419053356566134862) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751456828358694338600) (lf 945830694041976840) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359031) (lf 8117414167024857743410) (lf 3359031) (lf 3359031)))) (node (node (node (lf 92368641532038) (lf 13087408144) (lf 9003002008747719229510) (lf 92368641532038)) (node (lf 26941055131685) (lf 7822203208151649861676) (lf 26941055131685) (lf 26941055131685)) (node (lf 102158438020456222074355730) (lf 12818350116) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434528969722038816768052) (lf 9003001981259928535060) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46731190542357) (lf 92368640737296) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325524299827) (lf 102259413696564) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003407855771) (lf 1098983324787834936) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250203) (lf 1044946171204288548) (lf 16846250203) (lf 16846250203))) (node (node (lf 14832378013) (lf 92363808899096) (lf 14832378013) (lf 14832378013)) (node (lf 103916399583387) (lf 123159127523406) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925351) (lf 9002677715489687502856) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 828760191729549360) (lf 3162371) (lf 3162371))) (node (node (lf 100616656707719) (lf 136349911810076) (lf 100616656707719) (lf 100616656707719)) (node (lf 4899528713) (lf 8855446081551400173658) (lf 4899528713) (lf 4899528713)) (node (lf 7315742763) (lf 765693303332306964) (lf 7315742763) (lf 7315742763)) (node (lf 3293509) (lf 1098976173398786098) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 990893080339775544) (lf 1204363)) (node (lf 57727112241161) (lf 8855211866882985787432) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241738821) (lf 860278797419986952) (lf 6241738821) (lf 6241738821)) (node (lf 16175194343) (lf 801722100888240148) (lf 16175194343) (lf 16175194343))) (node (node (lf 774704907479498884) (lf 12215148598) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 131403384971431) (lf 136350985551916) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045637) (lf 860285396771553322) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130791) (lf 97859890708516) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159251) (lf 100065222246416) (lf 12282159251) (lf 12282159251)) (node (lf 93694038668630720082395158) (lf 1008922871206674484) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389369941) (lf 12818677828) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719069) (lf 7305739406784581795878) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269903) (lf 14227767320) (lf 1269903) (lf 1269903)) (node (lf 68723570745373) (lf 1008919572671742024) (lf 68723570745373) (lf 68723570745373)) (node (lf 6778560549) (lf 765686706665242632) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 103361341259824) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 8560280145480326545468) (lf 2617319431)) (node (lf 127555698237606) (lf 102265856147496) (lf 127555698237606) (lf 127555698237606)) (node (lf 1071978770998018190) (lf 105012488142856) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175186152) (lf 6936804515414115024916) (lf 16175186152) (lf 16175186152))) (node (node (lf 13892968591) (lf 16644595832) (lf 13892968591) (lf 13892968591)) (node (lf 62125695672337) (lf 11677368366) (lf 62125695672337) (lf 62125695672337)) (node (lf 12618104422856248573974) (lf 115461539381296) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710125199416) (lf 97863783039012) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6107389979) (lf 7822347307946563190800) (lf 6107389979) (lf 6107389979)) (node (lf 1515577) (lf 8265069186607118663734) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520860) (lf 1044946171204460618) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138689183988937637950) (lf 1044926380263669798) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15100813457) (lf 1080983764853276696) (lf 15100813457) (lf 15100813457)) (node (lf 1564855) (lf 1135030259721961544) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 828737102790721544) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 1098993765584617520) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40133852274697) (lf 3375485) (lf 990907372917112900) (lf 40133852274697)) (node (lf 129204361732267) (lf 1134999473396187176) (lf 129204361732267) (lf 129204361732267)) (node (lf 794641) (lf 945837291984273428) (lf 794641) (lf 794641)) (node (lf 16309182643) (lf 990873288056537108) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 79168327057424) (lf 10403094675) (lf 10403094675)) (node (lf 133603213598867) (lf 123156980039726) (lf 133603213598867) (lf 133603213598867)) (node (lf 16644751572) (lf 105015306715186) (lf 16644751572) (lf 16644751572)) (node (lf 16712016057) (lf 108856349327396) (lf 16712016057) (lf 16712016057))) (node (node (lf 10478164998020239958042) (lf 9298167898639304491024) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 136351858475176) (lf 8855446063959214129210) (lf 136351858475176) (lf 136351858475176)) (node (lf 1153045214564941984) (lf 127556167499880) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067569) (lf 7453313361573549899818) (lf 8658067569) (lf 8658067569))) (node (node (lf 30239724216359) (lf 981870486713958428) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821732469624815622) (lf 8265105231896812109908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803301) (lf 1098953083654275080) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309881) (lf 945853783786160178) (lf 3309881) (lf 3309881)))) (node (node (node (lf 5033517067) (lf 1008895936393117712) (lf 1044946171472969802) (lf 5033517067)) (node (lf 59926403964965) (lf 954857684640104492) (lf 59926403964965) (lf 59926403964965)) (node (lf 133605361361107) (lf 115461539381284) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641320661) (lf 91262686642212) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 83418980840616371656237074) (lf 94567664025616) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 33538930286629) (lf 14227767348) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029609626) (lf 990896933999181884) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 1098993765584617508) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730837) (lf 11543085080) (lf 121508719730837) (lf 121508719730837)) (node (lf 138001260109979) (lf 119860995244116) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990891) (lf 801715503818375176) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 97863783039024) (lf 3293443) (lf 3293443))) (node (node (lf 127005875364007) (lf 981870486714122268) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 9298276025712291807322) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250187) (lf 846758097832935444) (lf 16846250187) (lf 16846250187)) (node (lf 3227975) (lf 846777892263657528) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p34063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe261de838887070ef41c14381877a0e02103c1cb040d080e0e582028413072c1044271839a09c2170c1cf05c10b960e782e4891f0f3c2474489879e1222100c1cb04010fae1e583ea89a3154c2684335877e0cd219cc3bf06710ba60e782e885c7073c17142e7839e0b9a139c1cd04e50fb61e583ec87d30f2c1f443e587960f921f3c3cb07cd104e1e68412882b0f3420a448d879e1232280c5510a0113f62a884fc89f7154427d44ff8aa213fa2afc3cd2151153e2a7855ea3230f2c8c8515b839a456a889c1cf2225438e1df90e2a183072c86051a78b421a328d2c0d1009e08128d1c82b0f33215c3cc51a181c6044a8cfc03307a546762bc868ca337013c0d54e138c4618f2707ce0f1c25466625b8078a32f1e4c42551958b8216e437051938eb20a8c0d5519180ae170c1f6518f839e1bc437582e8a31b02ec05b802687a70f0c1e950a5829a42928c5c2bb057a24ba8c4c99b165e0d1c521448b879e122a707d1891c1e12947945189893a126470647ef878202cc86447a5893a417a273c7ef0f4911be09f86e908de139a8c3c6f1070546162dc85eca307187c30e8588a30320ac42ac85710a90d261a48975069628ea1a4c35306922652841ce7720d2126c84151798e861d2c393448b8cbe122a79dd179134d3cc63b587289c27384c79d849b1e6145fe7d78e2f09363efa245c0ed091545f61e686030b110e161de8384a2f7012c03747c18fda1f028bcca51068e2ce28bbc0e3091945d68b79170a2e71d1439651718096081a8b7c5c10b7a1d628b6c25b07050b560e482d4a2d70ae457151698de20e1288bc76b222d459e1e7848a907720ec3c4c8250f11459601c8074a2c70cec0918074a2c30f2c2db83e8a2bf072c2dc8202870f0ef41c3515d877a1bc41c3515b8c06023c13851598eba19ac38842ab87820aaa8abc5910bad455615391538c56189c2c4515187fe16441e9514fa15a453c575834b160d453e856898ca29b0ef43288655071109660e3807f04b11fde41287f6a29703640188311093a437c8a4d0db02011e4e4128792a28f1b5c1b051458e4a12d434751438ff21e563f68794a16315dc2bc86fc8c33170c858443d81f6057214cc54f016a10f2055c61907760ae405582988e63026c04a8731009e009a8a0c0070f551e3e3e6878ea27f44ac3b487588db706fc89446c98d921b6c3ac513d80fe095a3e6c85b0f9944ee15b890aa27344e42ce859920dd44e677485951dd544de076848e86430ee419047858f0a1fca89ac3cb00a202fc1f65133804e42d416e8338a263021c208512f8aa642dc013814103551f0e43687c2a25b20a43cfc8630f3d44ae37686eb0b1144a605980d0815317ec31740a5814a003c054420583960812893c087082542c60e590b0a24b17fc209840f00421bcc2c451238dde14c439650bd8aaa02fc85e5121810e105288fc6f308fe13f288ec53107561cba88dc03b0f7e009a88cc6e9027e0db288bc61d0eb144562a883bd0df61d62889c65f01da0b92888c64f0b121a7c348510f85fa129406b8102a21b164c0ec510b8b62010c1ef51098422441e0eb910580ce440e3d6878590ba1e12880c6230c8143fe0e187ab0fe220dc0ec83d30cda175a87ec181014d43ee3b58726a1f309d405350f78456075a87ac22504ee075a879c707094619e2878c155020543be04f816502e206aa876c049008e003487490eb86ee06aa41fc84f107d43a60ba80cf013d439e0ba816b0355439638486788efb1df44248678a1c71ab40938338a1c3127406c8102a1bf167418881daa1bb040c86dc7b10f2321143c850d98d821b343ac50d782361a5c86ac13321a71af4868c79b105a2162867c4b900f143363108640a19706640cb82ab0ea20cea864c623055504561dc81190d320c8c35e87d710da2142087c6ef09f901e608a8011021d01de03c800d00ed431e2f390c58d8e430e36c8758a17f0f3485f50c18b7208dc1958053040d19163df810a8c7f18fc3a28644a17f180c04784128f7f037c06e81aa800709ec00147b78f7e1eda85ec62d08790aa61e082a8a1231554316844085030a0474b473182ca05c404a81ab01ba4242397c72f0e821cc2848c1cb0142009c0b28171212142ae0e790aa9073108c7d248078aaa10f2401c82510051fee42d88068ef31de43fd47bf90b620da003c85b0f7d000e00380030bee095a408c77d10211ff62d483dc8ef71dec41c47cf8ef61ff23dcc7b910ba1f3a152c3c1054942ee42d87b6a173038c2578112a16f04840928026a16b048c08f8026a1671bbc0a384fca163015c10350af81c20b9234ac06b00da009a347c6950ae21a3a856d0ad06a20d144ca50ad96720d0c4d350238c7218dc81150ab81c2195417250a98286051c20a50a7839600742bd8208a1470c941ae41d78386075a84fc1cb0af20b6c1044fd39fa6427c8518edd05da3f72852c7490e8209841c34fd39fa60c0c17582ff1d814286850830305fe3ac2851c2f1060e3ad2448c8bb10ee0ae4448509fa13e3f4e7e982f7061a3aca7e9cecf05e63f4a850cea1061a3e4a84fcec31f960bec800509da13a18dc3198f9ca13b3e7c31c9044a137425484b9099977a117c49e509788ae116c2218942a12b116422e8447173d1d1e3a487472127013c848c0530355423e01d81129d1b0a0414382891d19) (ReplayFast.packedGroup 6 0x1342283c50712d949a634b86b8a4cf03ac07381aaa4cb11e42704a178a32146c2828a16941b146428d85151419498e007801700e949860068017014d497e2f0863ea4bb0ef40a281aaa4b714ac2a75259828a0e1a8fec7410c8147ee02f91fca13f427c8fd521584de189490a52578c5a02fc21f5255a47a3f4a5e0c45d08ae2f02929c08504dd47e61d491f8a4a3111422f84571269480e0a291688be31954348443d827a143421e40ab8dd202aa2f7c5ef0ada17c21dbc1452405056605d81fd055504b609d83b7036205643d0879d0f321dfc062812ca49349240a582e0a49f00fc0f747c58c5a1f12926c05f02654926889924905c5492e30082708e271b9438951c7a38e058a915d22b02b9286628c85251431492632e84fca48f00e40384335823e0cd2132c2a504ca42d2922d13b00e1490e16c918ca4830b3488c523f8a2e06dc8a8523d81c20b828a8d18722a21c42247c48f097548ee8c682aa8f8b02fc15540ab849602ac3e2836ea47342f48ad9154a46f006408547978f2e056291ac14b035548ce3a08745246313fc917c19f100d488e3a18745244548b6434815ea4571e8c3f347c58fc61f128e1c13b0dce470c0af52298076027a913c25d055148960cf84fea44307c415382a50ea24882911c1f1055648860d2833aa43f077c1a08f0ea43b096c8aac0bf22a9482e905823ca3bb06f48ee521b8f7e044290cc0392276009a90bc19f01a148563018806a427015426485bf07d548460d780f7026a1e5c0ad520f81c20442906c56f0afe1a42905c0d1048e02c42ed82090b121a9c876414384c2050a904d1d907a546ee3b691baa40f1dcc88052058ed644028e4c74d2391050e16c8026828305040a18694a407096c8ae5201812e44ba8efc2490276477a8ffc1410286009a8efc39723bd47f608c8132a3f70cbc17251f9828a45728fbc141020e060a8fac7430e961cb28f9c4b9022147be3b691eea3e3038c2578110a3df1bc439651ed8d4a1d6232cc6590eb147ae3bd87aca3d31bbc294872ca3cf07c415351e584b647240cf915ca3c7096c3a08745070e067c8e451e18276477e373836ea3bb1dcc2a751db854a0aac3138270a3b31ed43fc51d7a16a0cea8eac6fb0a01474e04c91d18126009a34dc50109fe11e42a146178f9a1ea416a869b0c2e20ba8e7c03b0141472e37a91caa39b02c406851cb82920b7c1c451c984b60aa28d9c60b0ebe149409e86e5080a1c4c8d984e8a38f1e843cc812ea38b207c3ce51c38e2621a62738868a38302d406851bf809608128dec5b9040946ee0de85370a9d46e60a384fea36f170c1f551b5827a144c37284e8a3671fb443351b182a21bec27f51af8aa611e485751ad81660aa2896d12d02bd458e0599162a35716842f651a98276057a8c9c037010e029a3cbc79f0f2d45d689d8072a2db02cc12d91638c460aa28aac62d05511fd640887f4a2a32114414514b843e3ab289ec7f70f011f063e087a6a277011c02481aa8017002c3c05133832620ca892c621087d01be00b806ea22f1884321510f89323892886c623054d4426076865f05cd43fe006801902251cc601d8730a1eb166c87f50f38782464a877c03b21dd43b61df9132a1d3005c87650df877e458a865c3c122a93cee0e5917490e700b488445598eca1562438c59521e504561a5811488df1524237486f805e4542436c6ed222d21ae1e0916c86930d2479d4863858244ea430c1c3229521762fc913c90b7066c86547fd878a1ff242bc03121bd213e0e1910c909300dc874482d879a4492412c033221d208e2c990f485a7072416941d38386074a12ac1c704a9095e0e3825688130f1c20443d9878a0f621efc3c507bd0c8e1dc832283df07140f741eb838a07aa0f6c1c503d907a60e281e8863f0ee418f436b876e0daa14dc3bb053507660e181d883ab070c0ea41db8386076a16bc1c905ad11ce1e4847287b70f141ed43dd878a0f72238c3c908e111de1e4847689d315242744193905a064a022c82d0089205e41688168f4720b43d147ed905a208a3c6c82d0f191e6e416879a8fd71fb43f547b58fda1ed23c5c7ed0f151f463f687d0801720940054813904a204a3e9c8570fa5207642b881c908b218c43047e390c61f8a417c86d105d1dfe436877e903f21b440f481b90da206a3f0c86d0fc11f5e43687d6906b211442447e9908a1fa23eec8450fb9202e427880a8f97213c3e5480990ba20223e4c85d0f911ea642d87a88eef216c3bb480d90b6203239fc86f0e7d20ce439873e906321c439f482f90d61cfa2b5c8310ad51ea6417856a8f4f20d42b54781906615aa0c9c7a903251dfe3d38192808b1e04022400b8efe002a3bbc77700150db61db836c86df0edc1b744bf8a9612fa23ac3c908e9461e2a38558a2fb0ef48c3410f8aa2043a8b9c74d22e545c60e59170a2ef07348be5169877a45a289bc3cf22ed09662fc8258a2630f3489851278cbe44da890c3cd224144661db9118a23f0f34893510b878a442a864c551223d42ce1e090c8a15f14c485942a787820a9a156c3c1055911062aa844084d70734135426f839a09ba136c1cd04d913e62a884f8882f0f3420b4411879a1042207c3cd081d42a60e790ae8877155421d44398aaa10e221fc555087d0cde1df833686770efc19d433d877e0cf2243c3cf090d)) (q (ReplayFast.packedGroup 6 0x357e17182e10af200641044d29877a0efc6928c6d19a13296139828c8ffb1ff46118d1a992302141394c3583020a32611c4271abd1ff61df83c119224bb497c87fd1a4a30b468f929d046a012c1058cb919ca0824142863505da15b42bc81d50f561eb43e6877b0ba61ac43488491095a12e46898c530c9a036c01892b706960b523fed2d3077e0f0401a87fd187e3594699929d046a012c1f8820b19ea0824176856d0af2213c3d987ad0fee1dec1e9915709221ac434847fd806a4be49698421186a4b9c3fe85f30bee4bd4611929d046a3274650863505da32941f8820b25be076a3fec421186a1ff4323864d25d530d601a92f925a630d469492f7253a0fc410592e2a5d70efc1e092eb04160804101929d002e15dc61b841509d610ac61c52eba5ce00d496983bf07824bec6188c23186e0fc413f81d70f661fdc1e9842b09224bac61c52fb806a4be496983bf0782012c104856d0aee4bd40eb87af0f5a20fc3bd92fb0c6a32fc21592c319814bee2ea85d30c260fc435886ff1a6e34ac256868a8ffb108401a83c325f207241de856b0f4e1f3c3da87fd0416213c0eb82ed04ea09fc97b915b194208d461147fda5a60efc1e0820104064a7401e80170aee30c461a841307e210b43fe52f9a5a60efc1e085a50b5208240258c30a5ef1d3c1de8757077e0f0413a92f50aee1814104801704d54bd61de83c104ea0a1413f826d19394bb664892d3077e0f0463b8c1d18f6322464283f1253a012c2d4820b18e2082431a85790baa20dc976842118f94bb61e181c925ce31bc2fb92ed0f5132460e492d3077a0efc1e08c91041608ac100820318ee31ec6448c85007a005c2bb85790b4a0f0c1ff827318de17dc2108c7d082610b43fe87cf25da15aa648d2d319223424979c4271a65324664892f198ee4bbe2138c84a5db193463f83bf078210ac64084b125d713ac043848d082a00642bb8208992316a41fc8041005a4bac64887ab0f661eb43bc87890ef61ff403384550ba932461de884f03ae0be4179827518a6324467c47f3805a16a41fc8041077e1fe43f9878b0f6a1dec033884f03ae17542eb82ed057e1ac41ae8cb4a5d7109c01683f900824ba43bc87fd25d61ecc3c4844900cd4bae1de884f03ae0be4179827518ce324468152e9805a16a41fc8041077e1e0c3d5883700d2213c2eb83510d620d7467a52e7877a0f04972c603011e09ca971c1d70f5a32f43bd86350ba94b862d483c50ef21ea43fe85f90bee10b42098d40a5bf47ac2ea52dd8eee1eac0ec52db8af20ba296cc5f3223d4b5e2a680ad03254ade06b82f9256d4b563d587790ff9494632687a8a12f494484b8b9f089224ea969c3bf07824b462e1805704114b3e018830502564ada966c3bf0782103c20892cb8aee005c10452c980e24b1e00b80a0a58b1bfc2a143d98b520f62961c4eb22414b0602683eaa55718d430952a78fb61e6c09746738f6220d4339529f8ca61a2a8cbc3bd077e03b432f82e8993720fc3094c97972a0d2c59b4c95877a0f0495c4c93a32e19da648c17b075932360c0872698db19541714aed95da31b2645c01f02212bb69538c8b15da0bb464682fb257e326a576d2ab15da323e1df8c478dbe0d7260fc5a10d212bb695592a719164a7c10583bf192e164c6488035109e1ecc3d887f7106a2bb41ff8c1f06ba1ac436b8c9b0c9619dc25284910932311c6498039255d2bb61de83bf07a62bb457b849105a24afc64d84a5093e311c64a807906ba05fc3588c8f253619ca95fc3bf257b1b5c1ae52bb82fa423a95cc08504d54ade08090db109d4ad6358835c87bf0fe42d4804107bd4ace018810121b607628abc3f10b52455a958c4c10b6e0faa956c64d01b611ca955cc8d077e453c95586d325594abe0718110a55b08fc94f52aba55600d464852ab991a326c1df914f2556311c94f92a71916192c2ce86b1041607643d888350cee124495680391922044424c80e319254ab611e929ea5570efc8a7929f254e322c325859d0d62082c01881d90f6220d433b84a519214a9e94f820b077a0efc1719113247a19546498c471936127418880310b3a07643d88835254e1ac41ae914f19194aa60ed8677254b20d43d8529f98da4a7c1df92a515d54a9e1de83bf05c6191c32a867719354a961df8359254a3234951ca31068e263294fd29f19160efc95152a5a53e322c1df8c6d25470bb417d8c8d19364a8636b835aa53f0ef41df82e3247a19546238c9b062231b294ec3bf0782012c100529b95f60e445a64b1593ba2c541cb8af6a3b347640eb44858af20fa42425299839a072c1534485890a134294bc76f0bca18f232cc65d0cb1489e013918d244d4a5601881d2a5271dcc948c1bf0a9d4a3e15482ab04be07d42c4528d8e861d4431e528b8d2e046c25f528980d2440e88181d8a50f054437d84fca2a31d848a85285815e02c4013528382761b9c1b65281874e457293fc6ab06791d1e3a28747055549f61cf824b23c149ee76d8dd104463e7a39fc7e30e7d49e61138eaca4ef167c1e951c3872e470a93ad275045e088478352759d5e08a47e35273a4e649d476582231f1d49d6118822b1d4149ce6d38dc3044a3602938c4ad09a1446e04281cd223549be04280a6a4db1a641a586b6a25b06cc09e8509225a461a935c34b02321a64191496d824e) (ReplayFast.packedGroup 6 0xd4034821325a6213c3d987f723e6129497051f3806a01a4109884f0f661fdc8f992e3077a0efc974c3c1010a09cc2bf82e2a5c7465c654849b25c30fec1e951f3806a01a410991f3109d4b6e6368d52a3e701a42d583bd077e0b8c323865523e54b4e69b803500d216ac1de83bf07820c4417082e3003e191c2bf865504e632c48f98823199547ce1e18069038a1eac3d485f71ac934de16583bd077e34dc91e8d290622314a69bd1971a260f2403485ab042607141de83bf07820b8491e82e3003e314c323857f006209cc4278ca30f561ea42fb8d1e9a67328c696c291197130760208c1c999b16a431983f50ba931ee142827f193930fe033883b0ba930a631c85d4983b10bc1ee4aed85622b823e0c5a90ba91e1e15c898a8f0b03640804407860e0c4462740fd8c82179a034caed077e0f04203915f04721f0403480fd0f0a1e1c01a802f18391e1e1df83c10b72082400b800d185232243c380c3187e02823c3c3bf0782457c11c85b9041230749698c7b07e600f410580670f0e1f2c1df83c122be168463885b90412005c006820b187e029c13a82c90c6221ba61fc17d190210ac6424c29877e0f042dc82090032003461482ff05da4adc6678ce102f612e40894c298b3e0efc1e0915f041630a40ec4c3182f6029a614c7b30fee0efc1e085b904120064006915f047230a48f98c4298530efc1e085b90412006400692d3185234dc1f98ccd07a530a61df83c10b72082400c800d23e5306e597834b16d91e1607e8069077e0f042dc8209003200348f98d2481fb01a43e0878501f921be36985e681fb34941df80fc8fd7036460d4785877e0f048af82390b72082400c8017007a003410592d30f0a1fac07e8c6a8fd700d42cf830503b21ecc3c987890fee21bc1e98c310202041406b80d902aa306c3f58c28986304ac1f78c3098370ef41df919705d219546a9486f8b3e0c1443783d10fe521be1df80fd18851fae03280c301411e161df8c8901fb1b4c8a740698f820efc1e085b90412005c01e800d22be082c11c92d30fd603f42cd806918f6307462283f3005e04ac25287fd0f0a0f4a034c59b060e00d40ec87b30fee01a4437812b18ae0fcc57d486f8b3630c460d84a510dd30e6358867680d3166c01a830703b21ecc3c4879300d2030c0328c1b094a040406b80d91852465c61b40698b3600d418381d90f661e243c98069183612940828155014101a603483f30142315c0aa84a5020903f663b8c2d18a61674183802d025607643d987930f12019406180a3014209d40aa886101fa344c06b919719a11fae3e083bf078216e41048019001a457c10582390fd631dc96d859d185a00b418381d90f621fa441a87b30f1232e400c8017007a003468b8c3900ca030c05180a104ea05540bd8d2d19f130e668b83070b3a30e461f817b19f20a0c6964c3f821a12441df810d095e344c32486770696279a61ccd1702aa043424884af1a26192429286788fd70efc1e085b90412006400b803d001a457c105823704724b4c9708ccd0b3630e40178c3f07a64b343fc80c30f6a1fac33183bd077e028c050827502aa05ec0eb925518ea3204696c70b074530fe1f98d2d085634ca61ccc39085630fa970c3bf078216e41048019001a4b6e0be84b702254b3601783d30f0a019a666c49102211f061df83c10b72082400b803d001a457c105823704724b4c6398cb519ca30ac674859f006a0fcc66681d70f661e2403380c301420efc1e0915f046e1f040be8cef085633d2666c27504ee455c65047c1877e0f048af8237047230ac9698ce907e631cc01a859f196a16e4104803d0416313c3e087b303b20be495b8ccc8f831e24064806684b317e43e08258a5970d2c54452a3877e453a944cd65093e35628abc3bd077e0f0413692cb04d5101e20391570b26164463b51579a36167c6414407880e2bb287ac0db0eed34be08d92691a1343440974cdd85722b62517d2a3145d33561df835898470efc1ae47fd808201a23f9c0310256089c94446b38afe1a32303c00d00320442203c7fd080e4adc30392ef256e0bec96f460798ee0bec66844078ffa4b4c2038d091a3631dc68f85a90c0e30b41fc822b005a4bb40ec4607a5a634242d4929d046a082c65c8ce5050a18d435981d523d6174a203c7fd25a6181c9798c23084e321401a8407187e4a7411a820b19ea076435987ad0ef6455a203c03507e216a432581c90786010411592e90fe61de43d483d307ba127c24c842d080e35646a78d4109d64b32303c7fd25a6181c6978c8319ba00d48cb90f51a96082c24c81d90f661fdc437c3ef07a5181e1e192d30c0e31ec66a8d33038600d48cb90f51a56082c324849903b21eac3d987b10fee20d4437867925f218243d4460787e24bac8cb90f50416181c6428d4f006a126489ed20903b1181e87a820b232e0fc42d483c3077a0efc1e0860718fe192424c92db041215dc2bc82e9003e03841398c4518de00cc0e385f7227a0f4a96dc3f107860ef41df83c1007a005c00c804b05d230742bf886f04e61fc463781c725c143d61de83bf07820804101801925b5181e01a81c307e216a41e181d921ea1ecc3d687f70ef60f4c8ab85d50cca181c3d447fd8ffa4b8a976c7ad0ef6175431a8cb8a5d74b7c66852e39a524adc96fc42719bd4ade1de83bf0782))) (q (q (ReplayFast.packedGroup 6 0x1a40e283bd077e0f045778af915820b4497b484b80d207641068cb68fd701a40e283bd07820b4455f81e703ca1e9c3bb85f300f609ca1d0d2f107461fac62983a10fd309d413e8c9519450e861d18cd105e601a41de83c10742328c1b28d2d15790e8606b803105e61d3c3a492e725d6343468f85f30ade15fc65c83c70b3221043d587af0f6a1f3441f87e90dfe1ca430983a10c6a1b4c68d47e980d207141e086931a4a192c38487a705aa079c56243a180620bcc2cc828910821ec43d787e9107e0e8465192eb0be615dc65c86130c6a18c42f38d1a87430d941d0484180d207640ed820d04ea09f464a8c9c8ff30a4462547eb877a1fac4208c4d05e62be41b287f890830c2c57f47eba5be01a41df82f30fd61fe424d84a50942210418c8aea9083212c2108d6519ea353c65686530dae2104975484b90964b9c9758d4719d615bc2bf86d70d21212e6588ca9194232ac653865325861b5c420c56f0d21207636b868e8ff331243f6d2e718b2108463347eb85e60d941de83d115ed0a5e16b87d10f4d0a5603483b5052a0a5c89944e9877e2baa203c1eb0ace0b521d1c3a3080e465c63f8c77077a0efc1e082e1247a0b8c069801f188a15e4323857f0ae219541398c8918de13a43f683b1075e06043f58c810e0e32123f6cc8918fe31dc622874f077a1d2437f87eb191a0eb23f5c49b04ea32142fb87eb078601a40e2884110961e0430986710b5618c435885e719051fae24d881308ea1394210912118f913a61de857f078209cc6378c89188a01a463a830f09d20a4463844e987822afa203c4070b36165468f4407877a0efc97d859718da35921d1c2cb0746167c2ce8d2887471fe497c84e90fda465c03483a3080e352c3f5881d041a330a40ec3110936036460b803503b24bf43d987930202040c0958155254630ea3f5cc0b1ac5101e03484070d62207462387eb041a2182623c3bd077e0c2c1708c0b191e341c0c092e31ac91fae8cb8c470fd600d41de83bf03b21ecc3c981010206055464792a305d21954621812b0dbe33da40ec035232e0ef41df84a5062220740ec87b30f621e4c41a86770c8e0ba406990f1191d207618884a5006a01a40e2820d041e324c13a881d10ad324e0528cbf02aa192464990e0988f126c3698d52880f465c203849b094a302c6a94407806a465c1df8c23080e311c18881d90f661e4c8f9815521c2453c67652c9802e028a8f9c3bd077e323c1704c47880e00d403481dd077a0efc3f58c4703b21ecc3c9810302aa323c17485790ae247cc951c0372591323e008801f0141311e1de83bf060a4c02203d2ef00d10e8e1de83bf18c60b8c1d18c4f0dbe312c2bf92eb189215c42bc803500d2083413b81d70f5e1f2c2f3863125d90e8e8cb8c5d006a01a41de83bf041e101c62882ff03b21ec43d788350f960e8c63584990c920b8417186770022007c2bc857f0ae21ac497580a30bce312413a863125da312a1d1c069041e00d462882ff03b21ec43f483bd077e19541748011003e312c14186d318a21684050819b034205540c183a3096a1bfc3454407a32e0ef41df8c6d00d2083c19f8c5d006a31ac20384990c9207643d887af106a1f2c33c8c4b00d2083c1e08c47192a02946248181052209dc25d8a76988f01a413a828b1892319c148860b05891fb6274803525f2465c03487ed067e083c6238c5d181631ac20384990c9207643d88835191d33a61de83af01360ec2623c0690fda083c2748035232e0ef41df830503b21ec441a8ce9188e126c96d4c4780d200d4107830503b21ecc3d787cb0fee311c1e947eb81a61faa623c069041e311c06180690afe19549758ccb196211641488277058d33a62528c470c8e323e33b86b12545311e1de83bf05c51fb627492f90ff21fb40618035232e0efc64792ff19d24c0c2529305188e352a982c31103b21eac40680d925fa19242a58472a607302c1df8c471ac533a601a806903ba33c46078ced1856126c97e803f259a33dc1f985a119d21b4c2db91f2a5ff323c01a9197077a0efc97f8c0f19da4bf4980cc6d19ed4bfe01a919718164bd460b8d4b1ac64bf6188807d03b1323e6318c8f189d4bd611d83bf25d31b7c1af50e587fa4b32605c3bd077e31b2430c3bd077e31b4665481d997e302c03e47ed80d2083410583bf06b232d2274d2f9103a314a0c9c20d197101f6324849d01b20f2403481c5076a1eac3d987b1101a1e4c41a847308ea438408086770cf21a5c08d86e50a2604f40d7875d0d7a435c42c803f0fda064c3bb807d09d120761de83bf103a4ba46514821893a1924872481d80d232e41068031232e344c97a827503ae1ec441a87b30f261eac406800701b207143ab81a90522217468692fb06221274324886121c219dc33c847308ea04f434b811b09ca1b9428984e91042207489884bf07aa10fa97dc2cb1a514bd603483c1192a328c13b92f4a5f30ef41df923ca5ef079c12987a8a5eb0a4453a52f383b24bbe106820f19694bb614882c4a5d70ef41e08c90a5c710ac6ae51f3847a17b269bc49919d91fe61de83bf247a1fe2411c4990ced1fe669b9197077a0efc8f98c5d0ff212646368c6a8ff300d41de83bf07820b84171801f0afe09cc62483fb07a61fe43da882318954b8601a8069109f084c42787b325a71fdc97051f39a6e) (ReplayFast.packedGroup 6 0xd7467141df81ae192c2cf803510821eac3d987b10f9a1e4c41a82d7104a01f61cb8678807b064c00592f1074601f401e831b0716167c01a849100d207840f287b30f26093c281818125be077c6568c6719ea359412682ce83bf01a42748319189e077c67b424f8e9e0ef43a482950e4e0ec40aa82c5020500f601e8af7049d00f601e8af7052900f60f281e1007a337c21582d3896a336a0f5c491020603642568cd883cb167c01a92f300d100f606b8035092201a43d587b321761f3440687930206071418c820f007a0b520e2c491095a12d46768cef034f1444562403d8c9a159c06b806903d60b4c0f7803d007e010c0aa81a70e9e06841df84ad096a03bc27e8d49195230dc6958511049600dc95183cb151e22848e8407da5e2064c00583a303c20cfc2cf80350786124403481c5076a079418d807d189a301c6248c6718d609fc2fb864b03b62cb43d587b10f5220d42d785ad0cf219dc3808705105e078e42886bc80fb079418d81e1067e124403e81e3084e35920f1c1e10716167c01a806903c632b41ad81db0f664b4c167435b83c231f465641e383c20e2c2cf803500d2077c63d81da83bf192c06b83c3038a1eac3d987b10f9a1e4c41a88250cf218243d485ab059e078a03ec31b0b3e00d42488069038a303464f8cdf19c2077c13f885700fa3364215831d8956336a18dcac9189a0c4467041e595ee0794127c24f18ce0be466f424f852a0be460541e58b3e00d412787b30f260a540f282c581ae302c66f429598c210ac633424f877a0efc0ed81d904ea082c1d7868506b5079624883bd077e040c0aa82c48327002c24892f1074601a41de83bf19a2314c01882f901ae064c18c831b063a33940f281e11946093c68f827f03b61ecc3c9810302aa0a5469282c587621a141ae429580620e8c66880d705f20784651827f03b61ecc3c98103020206bc3d787cb0f6220d43d587cd0bee0e2c6098069038a0ed41e0864b05ae19e4438836706d21c140af8cb9052a223c3ce820d0c2e0b120f2ccd100d2314c0c9831919ca0be40188cf903ca2104127c5991a3d079667c8cd118a6035c17c803109220efc3d987b10f2620d408181571a2e12d4692835d0b3a192c61c419380d2064c06b82f900620b4469281e519f2093c3f481d2849f035c24887ab0f661f343c982d5020619340ab8d130962345a0f2c03105f2035c03481e503d5002e1d0800b049e314a203c01f01450b462ce864b03b20b543e687aa83d70b443d581d90ac6158416a87b903d50b4685d87cd080d093e97883a319a20be41e08abf00d207960f08d3280170e8497883a3001501fe36b91448017002c03f8c4d0942129466d8af719c101fe00581e5049e01fc250849f0926318c635840918b901fe00581e5049e0b4424d84a500fe35746aa8d490813168432986d30d2101fe252849b01ae0be40f2859f006a0f0c03481c50eae06a420481d90f562bdc6b18d53085a4bd4621803f0eee01fc6a384eb258644c42bf8487098210fa216c069077e0f0467b831915760a44665440980d2083457b8cca85a301a46308af7159231ac168820d18950b4624c8c5d0b3e00d403481d90bf21eac2b285a50b621fec62b84c107ca0fac2168019091213942758c5900fe1022127c069042616ac12782d118c217e457b8c6a8bf3167c01a83c300d2071432582fb0932076462e87ab0f5217cc2fc92c318b1093603485ab0426167c01a831905da07643d590bb0f9a07bc00482d50c960932168c0690b56084c2cf8035093e31ac95f8c4f06320bb40ec87ab21761fe40f5424f80d2084c2cf8035077e0be425084a503b21eac85d824d0302357495e80690b5633bc18c8aef03d5093603482130b3e00d40ec87af107e1eac85d80070f6a0f0c1de83ad00d216ac0e28275049a359466585f705221e9c12a82d103d509361de8af70762356466086ff0bee4aaa0f2c1e1189212842528cab15ee32c2005c1e1001631240f08c9f05f22bfa0f1c64b05aa0b5c33c867706320c748f087050d7a21543f241e185163252005c00b00d221846268ce106220f0465982911581077e6268ce106222cb2005c8610b3e00d40348ac9109e21840f28ac90716002c4308ac90b3e00d41e18c3b04ee332a005c0d70b3e00d41e18069038a0ef41e0864b059e215c0ec8275151a07840f181df159e0934127800a859f192c06b87ab0f661ec43e68793106a0b5416b8825020219e433b8319063a0d9c0d785250eba057c35e88550f410796564859f006a0f0c62381e504ee312a0f2ca8d00d20ef41e08a9314ee0b3c12881e4965b167c9704ac985f60be4635486190c22b2457b841f18c12b2603f80690782108466f82f901ae31bc5468ac103cb167c01a83c3038a077c0f292dc951b0ef41df83c1165a2b241258a8c90c321842cf80350786335c62c82f91a8209fc61d4861988a319c66f859f006a0be443081db18fb09dc663486187862182637c59f006a0f0c623c2751875311613f8c45189a311c3d5880d085631840c087250a8213942758c5d158b036c5624c478b3e00d403483bf03b6075c176820b0426313c1ad86d518c5311613f859f006a0f0c57b8c0b05f230ee0ed886190c21eaa605c42b19b52bde1de81810e4a0ec2577c29119812b16326847487430e8467c84271a0520ce96b883290c3)) (q (ReplayFast.packedGroup 6 0x3c1c66bc6df0bdd21ce2b785c710e6436c31a8cd7050e09ec7618e91010a08bc137829f047e40e289ecb95160a0d444d25133972e2e543358b04a1b721cc2e3856f21b63b6c7668279045e3a6c042826f053e08fc31c8a4ea24f2e54892c2b315c543de1818a78a1e329e4548ca9107222a82439c56f10e6335c143827b1d220214137862d217e43b620e8ed4a1d302cc6e9c1bb01a1335e31a8a9c90e7374c2e3856f0eae436c76d82791d360214137862d053e42fc1208ef919ae345c778863910e5437604280a2a1b718e454e50af82fa055a84fc01700e1413e07282e49ba7374c31a903904322a74143827b1d06376c7485039943e0a1c7fac4271da1374e2b78edb0c72374c13c8e9b010a09bc774862d083242fc77c49c5805e0ffc01f81ed138a019a7f5c037014529c650f861114e13cee02683e89ba73b6c50f82190462374c7454e698c96035c16b4e37972e0e6c5824ddb8ade15b46ed4dd38ade15b46c6804b237e098414f8dd31d7e3a6c1b28a909bc70ae42ea4ddb853e081400b826e9ba71d341c18385053e35ae045826e8e6315c42b6832504c2006417443c783961cc212cc3c704b1358e94c92269aab454c9474d538e9a47f26a7c58521d92086187882085a30bec16845178eba145a3f9c3050fe5352e029909e9a8f1d8491f4d33836a47ea696d29d1e75302e0188c0a8e8f02ec3a34c7f824631fa4b6c6ad12d91fb601687ec849f087c1274d2b872e4a0a1dbc3a7076d34a60de925a90bb071c42e48578386215a692c0b5224915462a890ae915722ac22188a69a2f0fd41fd8ede9a272224157888a99fb073c0e68cf9875e33ae1d98145071133860098015230533669398221045e362a66bc5750ae615b401b804d014e028c1f680cf019a44ba12bc5f704ad33362758414999702141458047009643a4661d1db04d5044e3df8112997f00e40884cb78b6616d43ac4ca98a5e32a2190c699064132ce0428cb181020aa2654c4791943051c27e4c9f860a0c246c74c938ea21d343309182991b15ec2b985e6991301541f34485803204842424c838b760fa2640c0510355257622b845b08b2257263fc1f7067508ce116823324f131f60dd80b10355318615f8a9498bb318463e8c5d07ea376a63ecc7d18c30ff46304c7d98ba374a63dc3ef07f641ea637c0d7186d31ae63582fb05f239a2635ce3706223faa633cc671fea0c4471c4c6785f60be473d4c63a0a2414c383904c98c310041fb904e98bb0fec1f78de298b319641734c578aaa02d40d54c5383960f2c2e1912a92db12b44b64c5198a210ac210903898a340ac211902897e7151c2a58bf293df27bc6288aff01ea267a628c0fb01ee26324f7c96313b603e44f74c4f8c06023c2988414989b18942c44c4b8a9e06540cc84ff0e9a201a624c6550d15311e04684f108293116042827098871d143a687269877154491a4c398caa1a3261bc03121ba0762614d269183b206c4284c0b860a0762603c76522592ffe5e48be508a6252a5f4c1c310ae450442e4b2d84b64a0257bc0e102252bbe86d8a8c959f08ac2c98305259e00243f94ac982f648a255eca6d08962992549c593044a22848f581d8951f4a940ec4a8d8062040253bc23522e1271685d8782938300d489e496982f6042a4b3c17b211d20163c588049143164c1128c28911f12dc29e4873885e2e82430c17f00f1213e2828bfe909719b45f44841803e044a3fdc03f10e51fe6070810a87bb10bc1ee41ed8b5600fc10f81ec8fdb164c87b47eb807208d43f4c04b00e91f9607082e683b7167c0ed43dd808616c41ee47bb8922136a3dcc1b70eca461c8c086bc8f4f0604394477787120ec239fc65505cd1c1619e835c8a0f141c38289bd0a3a2702382c5090a262712380c5510aaa44c2374c3ab0e59185e374873f248117e614881ec8b5f0f3c89345ad862207622b3c04d07cd159628c86b92302461a2b0c1cb047d156602b91b68a2f151c28b86690ab2460435c450792ce141c4b444e9808607b2258c5eb0bda1884364442da50e13f40a383b08813102417d82fd1ad110266b583111afd0f0e37784f8876b1aa42c443a18af2081a1b4c26f0aee08121b3c60308290d6e2c68ccd23d6075a18ec4e3059e0c6e3b7875885a7051c28042cf89c61a8426d42c58d62138a14ac5a907f23072130c325040d093e2d5924e849b16a41fc85d683d70c9417241e18d62137a0efc6ad12d9076e01a81da838b09840a68380832707b416387cb0f75055e01d811300fb007c053403d841a075a005d2f10746002c0c9803d00fa055c0e282f305f231420e2c1570b3e00d424881c518a2212c06b87ab0f6620343c98103092212b425a8cfd034e33fa0e2c1570b3e00d42488069077e21043d587b3101a1e4c274831903be035c08192bd0389077e03483bd078207820abc59f006a3134667830b10821ecc3c981eb02ae0b4a03ec59f006a0c6c0ef8ccf19c221043d987b10f2620d46678c4d0922093c1268cd921c2192403e424d999e3134126819b0342276c2558182849f0ef457a424d82ae0c720efc59f006a0f0c24883bd03be31ac68380d710821eac3da8af509d20d943f58cb083bf01a41de83c103be31440f0c7ed18920d943fc8abc83bf192c2cf803500d20efc06b81df10961eac3d887cd106a0b5433b83190d62) (q (ReplayFast.packedGroup 6 0x494c9938e9907f63a4a74ac23f0c5a0a7c1f48e991d2a4c4e1fa8b6aa48b21cc9229144a5b70afc4945221857e24c2875c27b1d1d376e0a48694999706041d94b4b8ae615bc8759220924325d451d834314610dde8a292d310e600dc87b92f512420334067837725ea18b46ed8e93261a460496d49c79d9a109c762492190e64b4c5d0914525be24844e38a4f15e708bc10a8e88938f376c74c8e9307f64c32490c0370eae1d54766827b1d1e332c03a48e791ce243e470834b06a2243a473c921160e0d0c473499993322c1c579834b132526664e38351068a26624e3cb4b0686271a47ec8fd11f24b8e22888faa28b2e849699145047a4c4c2b7862d053e3a4c213841925c52bb657682bf0566242a892d13d056644944c58351157d4bde522845114992e365c789f5180e2e32955c053040d45169698ba1263a4bdc3a8930d25ea18b42b692ab228a4bd431690f70c6e4c6297bd30d264a4bdc99486371af2293a994cec507fa36026bcc22d042a35e297bcddb0c323a4c96dc3ef1d293ae67838d8d07fe3ba25d0cba125ee3ae2875c26518893bce22b8b8e9d7321cc5d0932d25be0334067932900da01ac11a92d30ade15b43ab8eb90c5e4c9c9298e9907ea3a5492192da9d7315cc2b7856d0eae1d54316929d228243ac0d58c45010a446c85b83710e8a2dac75c90fd0a9d3ae62b784e10dae2c1488f8e0307ea3c1c20e8ef69c073bcc70182fd1d713a4e7498ee89d2b3a5413d8ef0a6632dac15f8924813f020c04f532d97424ca4439932d25a54cbe04380a2a65b08d49965245a13e00dc04f9244a65b4b7c576929d248b427c3ab8755006e2124922532b809213428c5c96d09c143de87b918b057e23da994d32910e62e8496992f50166033c01b87e906ed4ca603b8ba1a5a62e84989c56f24a64c4c993932507fa3a4e13d8e92a64f2dac985c2b315a92e86439930b1742335c11b85e30ade1d4491f53259dd20ff46c652f5a5ea0acc15e8a26a61b2dac15e8a4297434c2c9698873263a15bc12092df0ada1d345d0862f24a602d406881950376168c36b83ad21460e225d0d24f0c5a4c345d0844517794c8e0a88388978718445e15321a36e3be4774841f1e054c7696f930b263a4b4a74cce991e0d4c7698e92f4a63f015c102531d8c5a4c6298dcd790432362a98cd24f262f2dac98acb7908962e3a55ecabd14b54c2e98592d2a1a71a648698d329d3309ec74c528181461ede05b92808bab16ac0f687b70ba94c4e6c68d7b84f635ea988c4091b1d4c2e985930f95da18b45b58945a61e110c4a2530f889e2de2986c62d048207cc14f8c83251f4a3c13d8e99080235ea985c2b3057e242c31689252613113449350f38e9a1d1487953078cd649a2425c66b10954a760cf929d05494c166f38df507e2377a921c05509920faa89ac37305cd099689a81a504c944d63ab87550ea206ac921833c95db2bb449750eba1d644d297aca4f055e2b8287bd0f7231623f289ac62d0eae1d541f69135002e4bd2875c62d0eae1d542648c83002e02ec8754e798c7218dc73c431581f219b418a5303891a1342980c75d0cd61ae297fc04b00920cf2969d2d315394b6e9758c56a5a74b6c96f92ff25a54bf608f82e6a5a729e44bf92fd25a54bfe2f191fd25a54bf61a68a1aa59f3b149678d80a5f7286c53c834d12fd4be61b88c44813f05ac04f52f78476335a8a2cee9228a363297ac05521d7476c87582a4a217003497548038f7a200c885437780ea1d5c3aa801722760ddc8a052f38dae168a977c60b15554b6e96f92db19ae18dc11b85e30476082c2d080c30b163ba46c68f0b1d1600fc1fe8a7b155219b496652df8c6e4b7a976c05707d14bae041816b014d0dde1bb91daa5c7447c77c52dba5b618dc81c823b25bf18e478352db9c6e18b453c92db0c6e4b7a970c1c103554b7e81c92d70bc62a7c2d0856d1dd2363484d8f0b07e619b47788a9925bb134c1f252db9c6e40e412081f30c5a320c96b8637251f3c1c9478d8ca5af3184480509f801e427a969c6371d994b3e1f98ec6a55745841f284c903fa0cea927c1bf0ade15b436d924ea1cb032487252a58056361294ec3770116476a947c3f91de14a0e07281aaa5030214152527994360adc53a525b82f601e2927c0d1016a18ba920c3f907fe414291fc0b3228203446228371032e1c1291ac83b00cd43ce2998726a0fb0a7c3a687550e8a1d441d783b3028a05d483e90f2a38f06bc8e3507da09e0e2271bca75057223fa6e9c40520f921ce4398e371ba5489e0f8833aa3fb2a7c53c835112fd38de71b85a11db20a1c8fdc6371539275e07c89d6a3e712d427151e18dae138a71bc74d0e8a1ca471b8ff4a3a31a6435e51b7a36e3b942118ee0a36f10842158ef49c6f0a1c54e82871c6d465e0a88500a30301348b050f78576293a86dc453156140e647f82c1143538de3058aa09ba721cc2b7874d0e8a3b6c81c87291ba63b34785830321b609e474d808504de18b457d8afd089a38da86dcecd21ee3c2a81cc5a11e0d374e439874d0e8a1ca481c90db1db638dc76d82791d3615bc042826f05423c1c11d82bf1ba545161f98ef0a1b721cc3a687450e5240e47858f070bc6436a8a0c0b30549436e5508a9f0cd629e26e9d0db161224cc1cc8dd313f1436e1cf839b13b6374c488503990e6) (ReplayFast.packedGroup 6 0x282c4f14e0381ea03dc5904a0b81f2282a4ebce0313ae274a701c0f501ee29fa30bc3b90c2d240e23484511205201611882231009319e63388059c064c3c78443df80820f7c4028066881310249884e7b9cf60fec732530f85fa0c4475e52fd87de3b9a401c80309d14bce3cd885923a14a0e09d8796a4f305249418384a49f06ec62b51038236440a8d4c1b3072646a291fc35114611e5e08c80f50f2d440e1eb8697097d43de42288529c07319c7034c6b98d6380a3cbc1af0f2e04ba70ece1d04ee382a71bc52909fd26de12081f106ba091a4d8c5c9261d243e5768e3715390dde97a927915390b0e1ff83f91dbd099607a8160830b48fc2b6890f0aea43dc0c291030c5a3cec059806d04ca0ddc1618277050a15cc2b787570eaa033c4d88085188a1a540a481ab216e266c142924f136e26ec1eb907907f64142927c44d133926c67b98f6d0c720fd44d8523f921e15d487b8185220618b41328377058609dc142823b26822674226899aa2070994161907d934a0acc4c54e3ba2060192487c265134a43dc1618265249e4cec4d14265a5fa15d41bb818521ee0b0c141828504ee243c989907d046a4504036806b016615d42b9856f0eae1d343aa80cf010a311488d8695029206ac13280e5070a0d7458286d71c7541f631680c30416162c91f824103ba07cc14f92f319063dcc83e802d1eda48d602092350f8148fe11b856f0bc62dac3a8923f1ba24cf61fe902ea5fb4c4c161857506ee0614142827725fa4c9c11d856f24a63dcc1fd8f6aa5fb15d41bb82c304ee0a1497e9326a627243c2ba8377058609dc14290f7030a15b499e93130e8a15d487b8377058609dc1428283030a15bc2b687570c5e4c9c5c792fd037e153c03692531e7e43f47b2533d8aea43dc4878377058609dc14281850ada4cf4989c62d267e3cec9a0823f053e3dcc9898f6ca6834cfc11c91410b4201ac05985750ae615bc3ab874d0eaa033c3db8c4522361a540a481ab01ca0e1471d8b04a67f08f414f907d16d54cf61618457264d4bf62b7925320fb4bf46d2490f921e074483e52458f7e04a283ed07d121e0b0c1598575030a43dc9a0933f248a0d748a080b3048201b42ba85730ade033c3db8c45216a4cda922c2c30aea0ddc13b82850ade4cf4922533f85860acc2ba90f7030a08d489a933ea68308ec99f862d249e2da499cc44d16ed4cde3ab87550ea20cf496bc37d035549169298f72a0fb4cec161490f85860acc2ba837721ee06142b887450ea2243c2f186e1048e08fc341907d2676491283ec277050a0a0c14f81f120fa3d92487c2c3056615d41bb8277050a0a0c87b81852676243c11f92d7047e091c159924595be06fc99b490f8ae615bc2b687570eaa1684922806b0472243c99c862d0166450479d914f1ffe403480980cf22360fbc71d8afaa67315bc5718ac70696494c7b0490f80da15d43a8833b033a243c2b7856d0c5e4ce456f52458186082c2c5823d03ba4cfc31681f3053e07c49798c831ec249147b590ad1eda076402083f322094cfe9278adea67b0acc99385c915c54cee2318451261618b45b05339837e01b42ba85730ada1d5c3aa8751016a3cfc34a90b521a20cf2161c2c315394cde066806d00d615d42b9856f0ada1d5c3aa87510c5e082479f8695216a0ce4868c0e903553cfe05a933c85870b0c54a4133a1a204ca161d3390aea061499b8235047643dc035820b06ee118c54d81bf058618e479f42c3818615cc2c5828f0166450416187c90f5a075c01887570eaa446c73c4f3f8ade29d492986371e7e0a447b95337952a15d40c2933b0bc6408c99d8575030a178c3a887450dc21a1c1bb823f21ee15bc2b687570eaa25fc53c830506862a240f8862f016a4cdc0df854f1cf21efc95d533ba67647f4811533d8106021c62b924308754cee54a8575030a4ce411c856f23fa18dc2268f23152e18b453a925305223d8299cd3391539499693284e2a67343dc9278a95266f118c54d485d8522217299ac15102921232999c02d0fda0fe40209104a65b04cc86886b8a65320dc85d84e8927b032449e531d824e0cea98cc4b710c14c3e3b18114a613006403852fd87fa3daa97cc91b25ef113c58d52f39b4a0a7c6ce52d7853e18e47b952d39be641ac1f99078a53b0ea43965245805a00d46d04c9b99361eba87bd0f7261e43dc576862d26620afc98444e98b6213a287bca9d25ae38dc31690f6a28b0604621513583e20d7287bc467089a240a81cc0e922693dd6933848c83a31b7c979418586ee06147ba82bd03a13dd67ba8a4e8e2704f491687129eeb061497a862d088e29120e8c1d116092af697b8abc881310246bb82f91b75061654e92790c5a2a5c2268a9482c305840c281628d6f19ac3af87a10f46215443391590e2e1ce435b41878062075a09ac6bf10b21e6c098c135030e04c20aec18b02b938ee71d831105f23dd497c8ff69c7739f470d82fb188a0dc471d46b78c6a1ada779d0f720722a7274cc3e901760a9274ad31f00ae18b46414e939636246c2298b28974312f42704b4b9de64c9a4e3c4e309c212ac268490f8ae615c43a8885b0676099497e833690e7266415f890f24410dde1bb914517424b4c4398037248a033c74985e30472271c892929d1696453a749d145248a0ddc03592d3174215bc2b692df1d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x92c4fc93c717462e4a1b7c6210eae1d543a89183216e1214915424b95ae079c9a491a9015a0dbc9df824b0dca4f1c157935b080a28c2372cad703764efc30e925303ce4f1c30f8621269206143a687510c7e1b9428e83511eb613841ae8237272d1b961d7814507124dc4372817b09751b968a6868c84972b5c0f380ad06de4efc1254667896a12ac649424ba78e187431093490a3a0d441cd8503096a092a28ed35916050dbe310836e880b0e6c1a8934686df27b422189ea849719ac31f85c71065079e3108667015a1874310934923522b5c9df81850e9a1d14271929324a6140c34781e71a52060492c840504960dbc9b041e783ce0e6c4ed436f872a18fc2e3862109be0dbc334847f96e2110c5b1436f8dce1d7430e861f0c421c44432885f10aa1f8435d926d06de0cfc09f93af166510162078b51169e2d4c3088405169a0f4482d40ada3522b5c05692930a0611fc29384d30c424d249e5851d0ccf2df42218b6e8a3b06bc0aa8621269218543ae86e50c221c4c2218b7488ff05549a493cb08fe2e1407b8b8516120ecc34780790cda395a23fd349279605540f3c3b30d1e27bc03c8e570cd64ef2056c1af02aa18743109349030a1d3427180ad172622d445b875d0a4a460c30891c316aa079c23f81510a0242fc1d9838683cf2ddc29f8b8b081e374a056c62117461d942a3818526924efc8d493cb035e055430e86210e9a18543f3851d230e209c60388b1114a460c32388b3271e22641d9889515fa2bd42b280ad1ad6199c0f38aea91671d3445888a5230618741a893cc914b0f3c1e688b3232e2292458c1cd039e22c499188a2a79b0ecc8a78d6b15e94f2e1cc93c9873e2c228d4d1a926164efc57053c78a6a4a4a9b1c537252549f62999292a35318849df93628fcf147493e87e70f4646a2158c8e10562262a56bd3bf26922bb456b82b1278b18849e1c9270886249256bc90b26922bb4310844915ad4e163b2839901ea4e129cfc0f5035e1d74335939ea6df120c9b74b3d8c422cfc2218b3c8e7319ac3b28738a78337dc13d8e08a6174d249df8459261509b62fe826ca77f4efc311862d16d6110c5bc53bf8c5a111c22c8b60a3672d848d98b66a77b19a457f53bb8eba06bc07b8669273d34260d78d08a77303d4335813492fb25f42684f5b9eb60a1c13c8f609eb73d6c13d8ffea76f09ec7484e1b850a09dc70d4ca18a5e32829dac28705063b329d9c1cf06794ec62f2863ea75f1d4463f90e3024e320c9b884d0a75b16cc2f553ab80360fa29d4c40907ee31aa9bbc1cb04794d269a49376a74f15e42bf862ea74b1a0487953a3832e153a9d0c12709bd4dde9bb8a9c83c71d740f141e78d3204641dd875d035e1f5c3bf882f24d60c8409c81e6a73f046434c9312a73b0ce419b8123040935ae16d83831ad60e129cdc14d04dd4e3e3b080f5271d4e660d280d09a1303d468453938e9a1d4416d939306794e5e093833d26e2077c1f48f3b00a203420aec75d02b94e56104823c82bb06cc0ae45818b0218ba8d1d1a3230d4e4e0ce8388a7231a04393538f8a3a04ba9c6c03b02154e2e29a854ea713072c0e78336a70f17f492953858a3604ba9c1c74d0e8a1ca20aec39d270504be0d79187105620a43cc879f02ba04ba9c1c51d0cd61ce639c9186a4574a140d54d2b9a560e5c09d922aa70316cc2f34c4d8c5231329bfc0150046029a9bec7570eaa044a9bdc39d13a9328623f8ca0a6f314cc2a7537788b22a52881c4850d29078e0f19102a6eb03e43369312a6e707c412052cba5962a7a9b8c1cf079e197c2c4536f85c219824ebc16d014d20164028408930700dc03a481b9dde0fcc77341e38d2e206c0f1497d88f6138a39ac1cd0396450235fc9d712fa260c07d89608d771afc39a86baa6db1c94347536b8d2e1af266cccd9045a49ca9b4cad5056224929b3c92d05622b7a9b2cabf056224428acc0c1035529a6336866b14d11ce6415882910aa211435c873922b14d2e1d48728a67702241374ba388ae11145d150f78a0206742684833906643da0c2c18526961884311933b0bc2366c9b182af1d3b110c5224833850a3a72372c75d077627ac5b38b6516c206bc2a486e5027a046c34b8832a6c72b5c2218ad4a6c30abc5188a5106c20e6c3ae866b06a221a4800818113954d7e3378b06a1ef1d7487b86be945728ac2218a289353111422b89a8a6bb003400b81bb014d4d6e56f82af14994d66222845716c14d5e0ee823e86d71b9c1b54e9d84f6494c74e53558a3e0f4407c866f26a612a440b8866a6a7147c3378716a6a325d4157898aa69f12ac280534d94a20abc57153478cd615926cdca43055e2b52371c4e1268e138a14bc225041a366a0f3c6e303ce0a5a63dcc7b20da0fd4829534b830a4d263109151952e110c54a45658eba14640db91510e7215929a3c47903bd46968df91a4a68b1f243d64e898462085c1118e88a68709dc6d2534198ba4bb4120533f809601c299dc63f0309351e34490f28a2f06dc28b86690e72351a8dcc531237143de87b8716a627342435c486981ea21a2988c37104d9185e34c85490c2d21a6308852502c221a438b530fa61e4c4447f82af12154c4647b930fa61e0aec15a8a74a61f286c1588a26a3b7049c19e4f098a0212ac2a14e0398ce31ac1fc840894171edc8ed49e39c06) (ReplayFast.packedGroup 6 0x1d4487b4d2b8c421d448819182978315ec5e081ad015a4a4c0df84df24be1884035824b1156199c0668b8523a5324e8f581d48f830fc43e04c0387e231aa5e0c57b174718841b7497da16e25f20c9c04303252e2e1c78b4c970b1d5c3aa80e521a11ba63a687450a6e1ba250cc14d1bb527de5c7845716d5279e19c8235067921a604589a8909f47cc396479f824e1382382c637210d185e4278a188af706b42bd80ad012601ac30b879f033a20ac38287510672184411f4705835a02b4049857b0f3e20ac0ce8751046a1c12415c1cf01d21a523cfc0ad035a024c06780cd0af61e7c1458617013601b43ab874d0eaa1d140d588691056153c1ae8127064e137c1c48533076120ae0d6806d015a024c2bd86170eae03343aa80cf035620ac434462f8afa160c31748698ac208fc85a8afc90571d5c0d680cd0eaa033c0d5882989c2049c1ae479f851a2e140e686948c2f06b42bd80cd019e02b4049809b00da1d5c3a687550e8a1d4465b9381047608e444c86170ade15d42a786950f7e2e143cf81ab067630ec0a491210762453c6a389ef1c861074725479fa16e490c26f843b0a4e44822bdc3cb0af5185e0d680cd019e02b4049809b0eae1d5430a87510b8e4e0411d8239191a22cc2ba8695170a0e2c5c581ab067630ec09b81490762310c28188690f3e2e445b48459169e185a3cfd14f036627dc3b29187105620a442a879f23a2057c4f34b8b824213825c2c7570e9a1d54146927913512d564f98b55072e2e4a50cca191805213e50c884e96fb12b427e431f82320c7a5bbc6910e4d2d7e2dd83ec96b33c2c70482fd1d7d22c60a188b113512ce631c86371be527de8a78b07134e27dc5ac928316712d5e32a82e48af70f342bd8b53816a10ea5a8cb0516ae0e3c4fa4b4f8eca2e3a5a3c0b100b12cf63a6828b070a26a2599c02d220d2bf6029861082bb0d440ae41b3836606dc4b149f1846e1c124d4c5fd04e523068518240916716849c0486990d22c1a458c01f05cd22563b3812e90bf16ec1f248278162048c02c41e38ada22520d6c1e3015a1d5c3a281ad037e275c13280d10a9e026c62b80b11132320c62e919913d62bec5b58e7901ea266a0f3cb9713ea0e5c5ab41ad815a1d4427084e30126079c31280b5035a275c21d84d108f210520d6c1e7016a189431480ad0126026404d84e309c2078c3a683cb0862490c1f184c104ca034428081ad10be4e042d08575004e209c3a68745051a1ca4139853f11620e12413d3810b421d3428084e3015a0a2c41383a7071214fc458c0e10975209e1c5874d0e8a0ec43938503233203bc165882716d211645c7482797821d948c3882710521f843cf88b3116122fe5c88b0306a2268a458c9e9223227c242fc74d0ea2090412381cb0c22009c19280ef219e19842d18c4c83cf02b4049809b09c6078c3a68751113222c443282410aee17f44eb8265051a4d041c588af03ce271c62184ff10bd22be02b8c82913731fc6a741e3815a188430e8093013218fc2f089a913ae2bf40df81e3047a072c125920a910f226c45f8351110d078e056863f0bc226a44eb8afd037e0344058819f0b8e08dc0f1424b9152110c45641e3867e06fc310861d0126026430f875106ba0cf40e7824b09be49f458088a9110e22b445788bf03c62302580c1cf0b120b748e94afd8ea227b40e581cf0e0a08f256bcdbd1ffe3fe47fd90010082165487249ed92fa13824ebc197273125f63a884d112fa0f3c8c149a98c42187c02880d1037e0dba4d0cffd1ffe10847fc48f9835e03d469548b7934606bc4f948b38eca0584896886901ea2682458c62f113222c242fc85f16d516060708580916316f412048a5a12a4c5a44cc7570e9a1d543a28cb7270222562b7862e90d32c0c5808c0713b516062c092848b0b1a2462145818b0a0b922bdc57b0b0118463ab874d0eaa1d1430848658bf6104a42fcb6f236627aa419d07307e6419230bcb4717ee185c5af424b8ea2092a3f3c083010206aa3e9c45f088a23e2028c05107d11f0e04189d68f434d0c6c647998bfa09ba389d28f04ee0a147b98f6d07f23692372c08b035518468b78208880b0a147b2429b82ca029a056d349277e02b483e80ad0c420a6a18ac9a913450a6e4cd8443133909960ca9216815b02b49df8377015a4c2c9df826505362d2c9a4429ba3761012132c0ad26924c2c9df8265172a2c1489289f5270a2e3a132c265080a2b5c3a281bf26f1099698580ad13c64d248d493bf0c2a2e54582912513ea2e041cc866d0a4209948e387a10f3a063c3cc87d310aa1f0c09883150d76016c13b85c70482077414d4405815a4d249858ad7277e1d145cb8b95160a4494899839b080a18443728565171d1b960dd938a8c232c145cb839b172a1d745c0861126aa4c9a202cb9707362e543ae913310d227d20f3d27109c102b6056862116f6110c5b640ad815a079c3108ad726c60dbe9ac8b7708862da20f3cad7015a079c93e84e1030a18849a4874d0e8a4dfc1b788ab0a3a460c1a880f507321a0423d87270e52324c28183ad238e0b6c08c8b2f08ae2cf20f3cad703ce4a4c271436f93da11144f941e780f227bc9df861d24a618849a481e706de09e41418df686df385c13d8e54849713441e7836e83cf4db470e847f0cda2bf42218afa815b188456b80ad03ce)) (q (ReplayFast.packedGroup 6 0x452e915914b1cfd48ae11582111e25485e6d782291af9482e8bf849d094a3e9a03ec01100f947ce11582131b21477e3248678a3a33b8c700849d1dd53e8e6d88d9f9afa09fc6cf4dad9b5a3e8c6d54dad9f460fbc6d64fa387ee0ff47d151c7971e0adc56f51b383be13828d4d1a907f610046d551a99b5e0ff47d5519b93ae09940688c5700a1295652d844714a9465e7fe88c508ba231a7fec45708b2235a6d1c62522422d4a6d0cffd1b420fec6d14ffd88023ff28c3d1871b9e0fec6e4518788020ff4816516b807e44128a6c29f0f314416016910503b122460e7889093db197c4f65133806235ba896c59903b1448e2cb91389e8b3eb47d983f31b613a367468f44a2333ab47a8827f1f8d443e20e84271f49441e7a3827f1d493a9e753827f1e91440e4f58a9507262d32812d0251f560fbc7d850f78982136a746ce8d1ea609f47574f459e8a3e7c13f8ea2a1e74b2c4bf49f793ee439e22e845916d122de1fd83f5200506ce0d988b6a1a7499c2444f758026008405347558eae1d547ba4e6f9cde126472f50a793c62692839d31508c64ce2168c0d705a141968878e26a04b0fd41fd8fa29ffb0ff47b44f6da2fa4e6c8b44f5b89c611f42704ebf84b605141d283869ba7096c1d3828c9b671d340a48b85071121a65c282e8832716c40c9436d8756448a190c7570eaa17f41398869011206aa0c5c32103160db26d2c52d0e4d35ae038824083df44240ef4043808607ba099c11b026649a26a3c4b709c534ce3f091de9a1323b41cb892299c30e3c1c889f899bb32441464c97806e02820d6c5251725005600a863f035915ee2998d470af6460a0d6c1ad08b637ca0d6c1ad125e06b422c8924991b03d473c4b15810a0a3257eccdd17012b5e0d788ec93e3214498048af88ba24ba448cb85004d221e3ab875515fa466c104482f806e4cfa381c0e127191856647938c82c705d40e0401d96da36944cd4015905e18743a880ad002a007463f85e12712058c10581ad0b6618544578891110e460c26f89f10e06195416d90f3192222661d8828c912325f431083e908b622a43a893892306137c24889f10e06323c32a82db271a43cc1d880c915ae371c6b6830f162920be30a80150ea2007463f81ad015a1d5c3aa88911c2e22cc6f986b712fa1e1c11e835100be371c6c0831105f635b46d980e1078e4e3230ac1ad278a1852381c75127121d1419c8667274518560d68023035a24444598e171122058c00a8751003a31fc2e380ad0eae1d544be8787047a185487184d3125219b407c8e4d00f203841e3461592160eec4978e170f0e226448886151c3a137c2a58697023643cc35e8d091266214429a866b105e4094381902093db03b424646e98a521c9a291cdc707e6403a0b1c015003a3d6c45784e080472444498835111c100762d980150046058c310861d035a02b43aa8751003a148c04e8095037a477429a818102da137c14681cd19222cf485b911309a2014492e4163804600540d68162804700542d985c7035a02b43c38f5b00461ba429140239c2e008c4f6892497132e5c15c8ae4803b0074853897d0479148e69592a32729008e0118df31d7e0ae429149ed88b224ba011c34b0046325a4bec03700e122be2d985e10c3a18849d7416389c216cc2f0862102c608f484f80371e7601c400e801b12f9058e31081cb115e2bf44f6402385722b1a00ac01502c6008c27084df13e314d48ee402386ba00540b186210c3a17842d980ad0eae1d543a889f10046049c02890e7051900560b181ad191a0052011c5b30ea2374c1e589f0802b34cc0b185e1046e06b405684df002a0a345c48ce11bb6460c01180a097134e946b54015810a00545c44e43832a153a699c163035a1384646c6210c3a17842d9875113e234ac1f44b898bc2374a4f8c35d024e077c9b889f0916315042a748998ec624ba0b1c899191a16cc2f3857502c622c40de8745015a025404e82370ea20d7485a89f117120a340c0854e971318946488143017a4cda458c163113232342d985e70aea15c4459823b046e02b404a809d0ea20d7427184e1216a2e244f880271162041c076828d030212ea5c4c0bd216e212e1f180588d6f2c1415c8abe82c7171c11d8237116616cc2f385711eb6058c6f981ad1c2e0cfc056874d0e8a1d443c3835d00be1adc6a3872909be323c1d3812705ce27c235bc1b50d6e2c146998b8909a627bc03c884b1aed34ce86b875d172d1ade15c876313b22b949dc8abe8a472e5c6998b3682c70cfc0d680ad0e9a1d143a88e170f0e390c269835d024e0cf40b18729191e0e9c1734163925e23b4488892913de24cc0d78523073a1adc0b14f5b835a3d6c6fb84651be53d6e0d6895d12493afe75f8ae097d30a445f44015802a0282699cd330eba4bca6f9cdf316d53afe3b18ad521a62b1a721c1ad1c2e0cfc4958697023624bc684c76311da244468486bc9c3b2e244954df79bee24b25c4cadb05722e226fbcdf7171d385e498916b17291e1e4d2878711c137de15c8ade9be70ae456a4ddb802600840504dd386ba1d143ab87550e9a32dc3a881cd0bfa02144d4858905b62cf40ce89f09b4b0d4457d4d6b87624e4c1ae4d2b801a4b1a5e0cc8f05cd15ee3a68745272106b62bd8bc1035a02b492f8621012635ac4558d2a9ad718841254d4f8e9a) (q (ReplayFast.packedGroup 6 0x30c2b58d151a1e021ca07456b8b1e12ac68784eb258627b45d385f319a619940e4856a8967321c6908d270b1e171c25984990fea00cc6348cc90c7e109431c8d5b096e2eaa259c4b30832350a259c425080635446ad93ff09d615fc259913718d1316e2528d3d1a72452c62d53478c420a626b3c03b12d1321e1fd8d2097e715342a58547179a2fcc31093468f0b15342a380c927de1fb22b9c56f1a4e15342a38573190e5034690841d1a1e4b0c68a8477102a203c40687950f6a20244238c790f0a359c235540f904211c4050849d281d1e16061856f0b16021c9618d15104202840528029006e1e1413a81d700ba30baa09c55b0c7550462148d18a81f00ec62a540d990e3464a05c4291a4150260bd8702a80f20342385405884e356aa01c03b191e043289bc4a509562e9a643cd270ae6321a5d3c549174d12ce2599136a803126423847f589321fd2643cc87093e126421384192801321e2c58425084e106464394010feb0f4c3fa8470a80315bc9ffcd5b1a864b0c6a844718a92152c3248470990f00d464353fd884e35829fbc0cf18ad33ee01b91210866021c27881ab019e02822b9c56f0ae63484214841d1a32343c9618d1508ee203442393f7104305f40c08c55104233ea9fbc56f2586345423b88150f6a348463c93f710ad44b6188912c90af215c8cc8c548f0b00a401d8c55093a0c443c244778c9215242a5847708e2034c06c8491257631529fdc17d23314fe60438026a7ef0a1465d53f5810a009a6b3c637197515ce1fe83ef0aea15cc2b7856d084e106460c8d351882350c88f8433006e01349219121010e009c61d80cf00e1349e6b38d26a7e70204043880687b315342a583d8a7e3038c01353ef88d6202c3d74d67884e359a16ac64d05a900f62cf803ca7db1c242ca8612a7d711a422a8b18a7d309b49728806a7cf19f43418c4ca7cb0efc351875886cf023c1b353e380ae4f929eec5df0bb21622849c7730c42153c0cc843e855f0abc51844078022101a010c0130042028a71ad0930411206e9ee831105f638d2161d3e30586206a4b9c8f500be25ca489c98f00ba244a9f2c5c307d14f8e6c58d8507e2361a9f0c06300c2237a9efc37924954f7670082fd1d6d4f469e882a6a7b715dc2b785eca7b3196417152a98b3a4aa2736ce751cc6107c73640b7802e02dc10390b2a6bf19a49af53d7a17e32c4209465b8516029232bc65b0cae1d629eac6a50eb2196c26853d3892a3b8a77dc4991df54f4605b8270a79f45842db805100ae42ca9e6c5b9040d1946328864f0eb14f2e11b9184a78f1bc41c453c5820e04248c653bf8ede44029dec69f0d3a16229dcc1a5087d4ebe31087730c8549360da924ca7471da439353398042105299bc76b0c81133e267805507d52bf69d18a4e84532bf4494421da66e4ce4114821d1cfd4eae1f2885f274b16fc3ac4b77996e179a534c56f0afe2dda533ca6914cd405694d8b6e9be737cc49245238a46405235bc6b712214e8e51382b911ed4e6e2ac82ab0c5a217a5bbc6ed16ed29ce94c8027231a012c1554a67960e299c3378a729e4308341108f20a5f34be49cc8913089a24529ccc46708aa2c2a97cd2f916254e5e3a8833aa72b16dc2f34c61a66224046308aa6a5b72a6496d8b80a4432a7c9108b94a72715f49d55391952a2bec1cd8b6ea71f2c1415f8910a71715e40285279a4f23ea47e284a51c514e162508fa6a6ff01cc023804d087d4cde7c793371d414df67dd8fab093638aa9bccfa91f72126c714536d8a721cba9b1c74d0e8218f29b0c74d0e824d5431e535ba37611744aa53598bbe176489553558bb6178489553478ede190a082c59f093603fe06c92b2800b041400280fea68708dc66b4c3f808218d42c682310b520fe461f4fdf81b2035c7ef53418b6621ba98bc3cb262d1d9e4e58a53072e28fa3b0c7670ec22e5a8e3d1c714994cfe25281da916f22dc80583ef202120862ca88209a9703946a5526d8b3e49b28a5c17d22954c7e3b6937895af06d456b4b4f8ec62d3a71bc6ef1c6d1216352848499431bcc65051b98dde46e298ec6ad2639480e2e1931e8aab0ea490144b18aaa12c2995c04d26554c6e01b931aa6733c4c1078eac9d2b16f474a533784263c3a98dd1bb014d4c5e2dd8588a62b1074802530b8022006403a441b884a106c7d252f38bf6103a52cca5b08ba2962965c013003601d2963c04d19054a3e5218b6b056e2b52941c45917c949f61f783fb206948ae2dd84311e75482e0258deaa2ff144428d8be29c0b38149158e0a9c0b12642528e04a0cb482c832917ea4f349e4717849f1c4949e625184a11f5d49c625b937c9b5f16f41014297852e36ba904c5f50bee3d7a882c59307f201048824d9d9b3a3b349048d8c9b3b49c4904820f1b3949c66e282111e454826113821b1d1541ee1ff83f320f53a260e6828c852f3a2414b931a83b7076c2cf8035241139167208e4d093239126c8c2271b2137a620c84271bd149b62cb85911e0d49a620c84271df149662c985990b3e41aa80ec4191e6d37ae2de8204938b3f242528e2c843f087c4e24d779aee129424d901c9aef403c24e90069ae737ac6b78d73093235da6f5d259094a126c6f552599bbe12746eb522b89363bfa8b5c21122d547ce3258678a29700ec25991a09b5f452c6d791f31af9) (ReplayFast.packedGroup 6 0x3cc18d84eb0a4e11c469384ef0ab614a4295855d0a961a9431084350f2a1f3e5d2845917c11e563ca84271a2a127462a803b24e11e5669084991aa11a962a2854b087e06a405a87590d8e183c338845b176619a45d8467192a619a44a8460f974a116c4a3447187b2349c2a58d4d1a62347424c83ef17490c6e07983cd0a9a152c2a3860f09d613bc33886a5179a2ebc218847106361e1622c8bf08637152c2a388d10ae6151427093bd063511c61ec8d270e921e0496084708d4b13c427784eb01e60f6469385450aba156c352843308621e0492192c1035611c66098471005e30123c0c5450b6e16fc60b87588d4b15141f293ab0b6e305a338c57708160f92307c0f30a9a15242a5854717962fac5d684310ab611643208bec8b2b11645fb453b8b6e10fa259c08d08290ed618a8351164d0c5639e818903221cdc86a42c58ea210c426840fd899210cc0d540f381fa03cc89040fd81e60f64693854509d613bc27880fd0b36165420682c509a615742ad84d70a560c5460b8d4d0ce20f646a68c17079a15cc2a283db096642dc0d58433086a13449ea83b48967349c2cd83d9005200e43fa846b87fa30f218ac3cd0ae6349c2a2846b07b612cc18a8029007211c45bb86210eb111c62cd8c15180a0ff43fa431587b612cc85b810d09a203842db831488d7349c2cd83cd0ae61514213846b0a76129401983d308b630645bb86210eb2132c2598c5710f911ae3f8880d08d6500462f446b8fe2203425284711aa10b1607e82c5096e11ac29dc42718d111ae1e680f301fa349c2ca82c5096e1354307846b0a5e166c27880330fea109c1f783fd0a7634949518c328a77002c26484c70a8a14ec9fb8c408ce3319401987f507de0ff46988c3d099233ea235c3d90ae6151c23b93fd0bce4e04259846a8c1f03f4275860e88d716dc235453b8c4214ec23542c59a4e03f427582c50932183e2138d50858b03f421384eb1aa203f4693842708e220543ca82c50a8605540c0817d1a0a31a4019830f21c10b16238880d108e19242cd86ff058a19c22e8cbe508b22ea22cac0f3223d0c56330858881fb13bc27580f3079a0f642b98d270a8a03f42488d1d1826345424e8c55062a156c26b852b16ee0c7420986210eb212cc1edc013004a043218ec00f10810c5618a831d062a349c2b983d909d603f468a849d18aa304c68e84ef01e615142a3840d08ee00ec1ed44779ffa23121edc3cd096642dc26885b70862430c2f3431d8a9a151c84a8bd8862b03f424884ef01e6447c60985450c420c7207ec0f3223e13bc07e83150a5a151c23b8bbf07b62ef43058d2087b715cc1e680f307b213bc27880fd062a34742a38477118a12cc609852f09aa151431083db08d6030c29dc4c908664b82259c5b50d4a162223bcd2709d613bc07e83151a2a11c4409864907920f6468e852d09aa15cc2a3845b08b20f6c2f388d518021694690860f0c121e021edcd2709d613bc07e83151a2a11c440a87b5096e315460983d91a3a14bc26a80f3079a15cc2a2862107b61d0c690846b0b6e132467d85ed185e082c015912d18f111ae9dc89c687b718842a28547196e1d6435284c70b12349443f431587b215342a28547178e138c3508ba91a3a304c22c86d90eb218845f240fd89de03cc1ec85730a8a156c26b8d1d18262ddc866911e81e70f642b985770bfe17ec23584eb08160f6c213847701fa349c213859507b215342a38bc7096e13542978d1d1a2a315418a8a0527b611c407980f5041620543da81d918f111de2bb83db084e0f642b9854d0a8a151c2488477173e41cc609831c88ef15dc07ec55b09ae03f468e43db87b2349c2a6854b1ac23544690859b093211c440787cf08ee1fd4000802f07b6310479d8d3488ef0fbc1fe8d3523023102235c5fb0c0615dc1ec85730a92151c2358d61195e348423b84d509a6179c9ed8bb508b60ff44aa8c4122c608e45748cc90522326223bc57307b2358469085771a4e11dc2a4854717c614f4252817d18d111ae2bb846b0c620f642b984b30a76135c2f383ec8a7715242a3853b0a7a1834230935b01362ada259c5490a8e134c22c8bb488d717fc693854d0a9215142a3846b17ee2f542138c13096612442558d15176a11c422d880d12aa211c6928821098e21b429f44b38a7614f43b587a688d711ac2fd85770ae611de2ad84d701f911ae1ec83ed884e34721eccd270a9215142a385c7096618cc21383d90ba2304c20e8d0f010e11dc68a846b07da131c3c285ff0bf61d642ad9097081620065da87ff88b625523c2c4c91826151488f9121086613c40d58177014a33ec13a8c2f18f210043c28cba87db343c04384771a2a152c2a383ed223e448421887ff0a4e18fc5f847ff8a96151c3ff8bdf17e22fcc31d86690ed62fd23ffc54b0ab614aca01863b18aa12745f043ed8a9a152c2a385770bf61ffc20583ed179a14ac69547ff8a92152c2a38beb28262fb223bc4c1095613ac666857f090d11ae213863308d605f44108c55108e1274a03446b818615342a38477102a203c3da880908d61004617919304ea215c63c4665809a25f22e8c4b3084e50421ecc4b3084e5044259842707b215ae1fa8d0a87b312cc2138d0b096618cc20e8d27084e163c2a68547078a16a41ec88010ffe1de43e788351022202c41b846b0ba2)))) (q (q (ReplayFast.packedGroup 6 0x20243874573887e1894890456b8c520f8421f40fd8b2a11c421f83e101f911c60798621086222cc0b4c47107f615aa07ec847092219a42ca80f30a8a10fc2b983bf01fa307c68e8d4d07fa05a207ec43f098e15141df87590bfe0f8c42383fb080234546178795096603f22b9c43f07c6211c2ca857307f6100468a8c2f0dfa1e562ae81bf1a3201c424b803918a91bf621f84c70a8a0fec60987590bfe171c264866901e615242a780fd0e3218ec69086fd0c6649741bf89bf17f628545a28bfd0f2a4eea2b9c43f098e19a4079854510fa304c68e85730eb121f621f84c7108e1244334859501e615141fe887d0eb215cc6a68169987a126c2498c651aae00e42ae80fd0f7e05a408645738bfe0f342d0857290fb305c2d090cd0bcd211e24884e30b2b03cc2a485470dae135c36989bd176a211c31d859490af33cc1fd8ce6908f2ed421881df116e2d0c1a18b268cd3211c33447958f2a0d2c1a88af0908f15fc8904795867e438c4cb8345132119a607986550e7a15240c481910e6e151c40386210cd22ed426b89af17721e54420d375161d1e5619f834b21c62cea334c79501e615c49a08c870cd1202621386331a391ffe3ca8d43083234823cac41d084e343a3c2c14b004d1a960cf84330a0115ce99c85888907116c4ac43ed89060fb45db448388b611644ab43158a9a152418a8459173a02d41f6c46112710c562a6854917ae2edc05a845b12ad03ce07983ed0a9a15242a3831517aa2ed424188070a7702d43ff44838a8e0c541f685490a9a2f545da86210b290f660d284d0862b0f6407983ed090614ec31083cf0ae6151c18a86a508ee1e1218ac3ed09060c5424890f68a77152c2a38807087202d4260894f08b62eba241c48307b20fb407985730a8e202437b83cb0a76201c40a819f11b21bbc280453b87b203cc1f6848310121bdc29d83151a4e1d3421b82d30a0206543ca48098a96151c5fa8baf0dde14040cf8459100e18845f84483862a0fb4693854b0a8e19bc59280f3090615cc1f683d90a8e1bdc1e58809100e205405a880a90130fb418a83d91a4e03cc40484830e9a0b4c24892c48907349c2b980f307da0c541ec866f0a8e0f3c42084c1090610e45a98621189a231443f846711ad21062a5854716492026337854b0a8e14ec40484c11649202621c843b0e9a489229dc4f909f61d3491743d99a4e151c2a683ed062a0f645ee866f0a9a151c58c447982a247521ecc3ed062a03cc69391b90dde0f64280814b0a8e15345028491136a210407b908f18a90f662a6854707da15cc18a86ef0a962f342618483078715342a388cb119215145cf907307a21dac8c18c130eb10c561f680f30a9a152c2a38847062a0f645e68bc717ba11e429683c287b314ec18a83ed01e615cc40443b5919a2ea446788150c424a0a18ac3ed01e60f642b9854d0a9215142a5854717d62f545f190bd09aa2ed44de8bf9062a0ed453588070e8a1d343ab8621002a2ddc662484787da349c2a485470a76211c5f184d517f219ac59343b58a8e15242a68bd5016a255402f83b4908f0fb429d8d270a9a151c4238bc709aa2f6c3358b18908f15cc07983ed0a7620262a38809100e10e405a83cb102a202e462845b10fd20262b980f30a760f642a287450e9a1d5c310880909aa2ddc33448098c420fb42a385d08f0b120c626453b8a96151c1f680f30a9a2f345d7853b100e02d422d894e8a77152c2a3854d179a18843c243ed81e615342a5853b07da13644048bc5174a1164307934717c12026404853b01e615342a5880b032a06642ae84ff0e9a201c5b9480b8a7603cc2a6854b101626b44d9845908b626ec9a388e490170fb43b8854f01e614ec4048d29101615342a589fd1406116422d8a11268e23c2405c3ed1012349c3b88d2901e603dc8cc884118a9202629d80f3101519c63b688468cd334fc20c8d1c87db14ec079854d0a9620242ad880b0a52149c3348bc50c1e0fb414c466990ae349c334867090af15342a58bd117620fb422d829912a119c6693854d0a962ecc5e9845b07da0a64338480b8a92152c5d6854b0a9215345e5845908b62fb49a3894c901314ec2a4854b10122eb422c845b17da4a4c4a6480981e620249198c4a9013202429dc80b0a75211e2948e431c6d202e0798d271016210621284990832316a405c0f31015205621c880709820f840cf86f30a01202e687841d1a411bde6a784388a77134c29d8b628de71bcc37b85888a77134c2a68b7101e6134c26b853b0ab6116c1f6829912510fb61ec85730a8a1d343ab862116ee0fb46b0453b89a6135c5b180f307b215cc2a6845908b62054405853b0a9e4a440cc894b104318844034815927e4a4c5e4453b8e8a1dcc4a585e7016a14ea079c0f310271094a0548118b3a1254385830d23bd03ce079880fa80a3462405cd57084a34720f0c49103c120262a6854b1736152c2a3854d179a116422d8bcf252625023fac54916fd11c669883ef1a390c560318314863702d421f431586a60c52079c0f30a9a15242a5831b0d4a11c45e58bad08b2116c5f68d2512991a962a6854b0a8e2f345d7845908b62fc4692894e88e313c4275831b01e6349c2a685450a96149c2ae852908e21a945e28b9b17a611641e88669179e304c6858d1517a20fdc24e85e5185e315489d91648d4b) (ReplayFast.packedGroup 6 0x152c11d85491449152e63b85450746334465c84f900d20efc1e08ce506320bb455d45498a8a0e8c6688cb909f20efc1e08a23059a28822a3ccb900d2083463b45459a3e0f041de92e5083a343229dcc951a3e32e465184f904f60f0453a450d803e003c08544f980d20a4465144cd8da646aa263c4bb09b5129e22e8aae88eb167454791de88e300ec618446f81b21274324847488d7164c11587ed23d6093221ec97b13a203d451c418b868a0b3434c86e713e21f5c3f0818a881b480c05f93e2828f051c0de852b03050f662aa8145030600ec90743c38a1a10f48e2846e858b1a1c33f858883130f04315875881e7460c321407f8a92153403f80f316e905a62db83e481e710340c4807f01e615342a582c509ae1b4c5cd81690ace11aa162c1890a52149c2b9414f829e1e120c8c03727f1062616283d90a96151c2a6807f179a03cc331873d0312064439b8b9f27c613041e184b509aa26d45ed847108d6016c996833f06964c7459f44718a9a15242a38bd5250e4f8c5cf88cb119246042db86f30bce13f427c8265279e250c57392e500be30946108291184d0f0e07983c308db1b4c27143c380fe0b142a3854d173e11ac79d8579178e152c5e684c707b215245ea80f308da1a2c37783c288db0b1403f85470a9a2e7c9f1854b179a03cc36b931d10ae26d459f834316310b162a3807f0a9a2e7c2a58bcd01e6198c39e818903221cdc4da846d17b6138c4b68669058a2cfa236c54700fe15345cf80f30da605a21ecc0f30b4215b403f854d0a8e2e7c0b48f3b08d50f3e2d085e6876b0d449cf407f80fe103218ac7710eda1a3a03fc0f3096a01fa0c6c4390d4a201a03fc07f01e61b3c2ad84e281fb0f6421f407f81e6151c07e8315031a10341e7857100fe11c425a83b480ff03cc206831501fa15242a3846d01e6103425a80f3079e103418a80fd0a8e01fc31085d080ff193c32a85450a8e194488a83bf00d24b9c6048c0d16ba2d041b28319182201fc60743cf881a063418a80fd01e6151c25383cf096a23342668c4d102a102c2c486a90b2a15aa266c547062a03f4079840d096a168488b85d0879f0f3c1e683cb0ded129e206831501fa11c607985490a8e11b625a8be2831b0c5407e80f30a9215142a5854717d6234c4688bdf031a11b45fa86810dde1a24626923108161624238843f0b7e1e045d7875907f6304a238c5470a960c5407e8bdf01e611b45fa854917d60634377819f16f911b618a85470a9611b45f885470a9611c2236c18d01fa0c542a3854b17be15245f580f3094e283c46988d10c4211b46508147099a1bfc34685d90c8513363798589081613fa253c6ff031a0c542a3854b02aa133425383b10a4a340206bd2950062035c8a444a78a8e152c07983150a922fac37f862102aa129c236818d11a2234c8d8911508164ef4346418d81fa0c542a3854b17be15245f5852d0a5e2fd4507818d099b0e74592418d81e60c5407e85470a962f7c2a48beb0a5a14bc5078bf50a06198c39d818d03121cdc9168710894f152c2a38a0f17ea15245f585450c9e19445929115073a0ec4608431581e6103425a831501fa152c3e7831501fa152c2538947016a06fc69291170b6e4b0406844a78a9603f418a80c30c1d0c5620680f3096a03f43fa84d7081a133407940fd862a03f40f044838922137a23bc1510df60e12238c459175d0c5618a80fd0a96151c5c3431581fa0c5423880fd01e612442a284df0d861b4c0b4846b258215b42bc86290d261bbc29487590336153a238c54b16c90fb62db92c0862b03f42a4854b17de2eb42a480fd0a9603cc369911708b22fb207ec54901fa02d423b831507da135c2418bb887db15242a38800862b151c2a48477062a2ed423b80fd062a0fb2236c5a10c750fb62a485470a750c561f680fd0332153c28186b108ee02f405a81a9034a03cc331873d0e6e0c542e386b510b2205c238866908da0fbc4be8c3288db16843318545094e11b4268874b219a2dda334c3fd07ee342a238c73d0a9206240c88737135e1bf4420431581fa11dc88b831487db03f40cc854f0d6211dc05a81a9092203cc2a48545086e131c32887590e321a2c2d0863b07d911ae238846b1a3911de07e8199092203cc23b84d70a9e1336294868e88ef11dc07e8595099a10e420583cd0d5206a42a280f30ca202d40798547101616242d081690c7624ec2308bbc899b1d2c26686a48b2b06a40d285450eb2165421987fe8b2b1344279843888ef03f421a87fe88e30fec2008c2e881b204c40742c586964cb207ec47101fa03cc3ff86690d861b4c1628545102616543ac84ef101d0b1620683cd0a8e1884218847702d22ef44098809058919a6248847109c51656609842718310b166ad84eb058a42dc6a88d21093600ec634447189ae1244079868f01fa135c29486710a9e4a440ca810f098210fc8498471124a11845b545738d1e03ca07ec7ff079a19a424880f30a92151c07e848d0982009421f8621189a16840b48bb5176e135c4d78bb90dfa1ae207ec0f3092219a4331873d0a9206240c887370b2a211c07e8bb9135e15cc21886fd26261ae407b8bb713fe18ec8dd870f8b421a2a37ec351161d1ae62a48bb9092203cc331873d0e7606240c8873726261ae407b885313fe21140de91bb0a9e1a2c5dd85030b42)) (q (ReplayFast.packedGroup 6 0x2f163778da4807b00d401e4bbf8b424d0244dc085113516062c38580977b33f409f4b7d82922df243bc03510ed0f8e05e83e28e2303a43884bbb9a26008255dc08515752e1e125828f004246323cbc3430f2d2cf66d1831a91372cf49c345818d4e226a1efc1cf0b0109661fc83de838f071c12c48a38a4245fa443c22b220916f62de8886911b193c73f8ea1043635f209fc88d11462e1a055c13f01552ee60108875057222e25dbc0b5100d228e4518e8911160e3444b4bb58036072c0098d6a848701c41214bb38eda47a25d8c8bd175a227a5d7c81509c1228e45181cf039a0e040a2888d04ea3dd25d6c1cf03960d5c19b4bab88463762446ce891115008644680210e6a21d2010c02108ca229a010c02111692ea60e581cd22192e9e9e383ac974b205426f4b9f89b20d825cec575039615f42f58b9b8dbe08f2010c1cd03962234152929903321cd46ed8745039a153c61a8020970f07347468b87080b09dc2024b87839a2bce9db8eda93cf03d402e81309057410c76b82fb1fad1cce0a88af28e2f092c1df81270d5a279c62b808310551c5638b87330e292dfe46e914096fb0b641c44b758c5a21925b9c5b9047245c25b8c4c10ab12d761c2838116a718049294b45a6d630749454b438d861b3c3ac4b4182fa2cfe04391ce94032efc50085131769084e2d585930426175a59dc59f0b223ab258fcb1f08d2245a34fc69f0b892c9620d8fb508323ea2587c24b0dea1be49ee4afd85f64aa21cbc39716112bce0e781cd0df60e22578c86315f924a609386ad138d23665c088d9125125ee4bd89a495d32ba46e483f920592ba61f983f11b9d2b9e2cd83d295a30fe48014acb8a96300c6334ac38ede384a55dc28b27bd2ade6e083f11b852a3e1f983ff2021193e334864e8fa30bc43e84a758d460cea536c6f1074e3cc2535c3d111e12896628903b205e107c82048bb9bb237841f88dec915b14e425d48a99e863a8413f8f9090fb0d341a98b068f9f02cc3e7484d8ee61902411cf851f1210847c841a383461d623e8c59b0c960b543e8884d10450cde351833687730ee41aa48778b3e075a3fac59b2599010e2d88042879b1b841e5c74b0e51087643e821c84971fd445d824b07960f3451247f587960f3423088770fea2d4c45647f5889a22a23f0c7f50fc1299624d908094b306740cb8182850329641408f0294b309f41448f70944b188421c4a1d87f2413250ac0bf212128462b685790bb203ca507c6190f89281e52688f708ca290a502c40d0551280e2ac87c50acd27fe4ae8a5893fb395476d8311208d27c64f8830d0fc127c64f88e0b05ee37ea4f8c2f5061e3b024f4c7c519060aaa4f1c75909e627024e8ce492016126c80d49c18cae12324dfc5bf0d5a4b024deca45089a293a4ddc5050a36145450349b58ed21b8434284da936720541ac487f8b7e1a84960487d90fa2bcc43f49af809a260a4d6c44b1651206e31092c68a97206c2a54997868628ea4c8c99106ed264e3f3915891e7167c47949919de602b4423496f92de2c124bdc975058223824b7c911058228c24b5c32f25ad25664f1896b01f6264a4abd1ff037606ac04890b492a7242486d8ab892a3109c20e8ee0929b1f14432894c8d6715bc359494f94ca114c536494da17e0a9a4a5cb37134a0d0c58249478ca612324a1d25924da3ba42c68ee6928319f4341858891e700d447949399652117c48d48f18c7223c2479d1d907a523c631b906a91cb29445ca82c1126123763e290be91b30b0452348d7873a2d6a46ac26f04d6234e300838491a3073402683cb006e4fd2467c427083a4162466cad9056a24a2465ce0705ea3af210cc8cb1d0a086477348cb844a083479648c9919208941068f3491933bdc10c8e8690c7218c57082b5125d23162248a62916702d4057841290ff21f474082191d95190e3b5864290fb089479048578c460052429c59f1381211e05982aa908b02d441048418ed6384a40bc817108223cc03188dc9083018402f896e902f2874480805d1301205635691da90273e0417c8e2e8a97152c775480f8df20e22277c5ff09de1052405c36722aa1042404c5790ae2179a400c20722be013c15447ff809608e403a47f585f60c341888e328fc31f8417c830b1fb91f8672b82f31c791f3e0f882aa8f2b14943ca879d1a660a323cac13b072e057a1f1c62107c610fa0f7c1ef21c51e1613580b927d11e0611593328e7b294c16089328e77276c67089e88e6f0b347e545538aa647b2240c5790ae217b20a5c14b090213ea388c37305d11bf60df808705321d5c3148f3e8def06ec0c146e580724fc235cc2fd1d610e462b685790d25062e1c8818a8d6b09ac04486e48cd3083c1088da68c9f364478746359aee3912307c9ed03bd17461b0833a85ab036c16a45978b2607522cad02d07ea409a2b9c5dd0bc616222b5d245035515362be85750bcd152e40d8fe705f239922a4c59f0b26402a2a3c5970b22166c84645458aee15bc2f4453b8aee15bc2f344f9877e047c86882558d460ce20f4ccb900d215242a38c2d042e00fc1d18cd11a3e151465185f709f214ec13a83c118ee166401681d70f56001c85d825503d20b3455f45498746334465c854509f2347c1de87570e920efc1e08d1b0c7a18d45688acb059a2b0a2a3c5471972151427c83bd0782) (q (ReplayFast.packedGroup 6 0xabe513934d26a20d44157422f91be088410a822d045e3a0c6c18ca11db1237e76182851ffd204e383870d1f411ae640986b891b7238c47588df01f6236a475c0f701f223aa471c8e3122e03d44774d518ed2353e5eb87269a9b0c141848eb084d30b64134802695df2bbc94a48bd9a8a0cea44fcbd309a1221645e88850696227a69fc01317aa0cec69f8d458e861d443204d4381ca04a269fcd3f009201c269fca75067616d42f34d3d856a2afa69cc6d506c1204e18888129a6b3a9c7d94d339d563d3c13f8fc29a633b1c78f820d1f0d2ec626a84d10e861d2c3a887530c822dda2d6c59d006216b258dcbb111092c665b0845516d5112e53d8a83089629f2588c65905c926b65888b19089a26b258ccb111636118c58c44f789ee068a696c6f309fd2b6e15a8ada961f0ef458787589a4f0c2c1868e2e9a471d6439383bd07612c465898b0b08a22c42690c14d0292009a63ecc7d24c1347e8878fb708323eb2675d19b1b5930ce08f80ee870733ac1c147e18fc230cc6ff473786861cda68ec31b26fd0ab65c382ac9a37014c02781aa83b31294018859d03b2041423a87ab0eba20345a2887a952703b432f81ea90f7192443d43d39db60f4c17c8fdb064a2a4a1e9c03307a61fc43e68a93062e0c9416a8fda9a33411c4fe84a510a5129e22384a6952703c45b99045046a186481b8a770b4a40bc1f8803315264a844fe4a939db62a4c7cf4d158b36467a573c4a5104a450c5734a059d2a28149014d07822605940d54ccf9a0e0bec6674d1380721912688cd11092a39cc24f8e5c892b124c24a8e649a2339bc73b4d0f811606aa5e1cbc325de2a9a686c311267d2f0e3068bc29a17104c20885ff09f9341606780cd194606aa380c7510b7e2edc1f440558e0201525dcc701177125a63808968982b1c0460a49578e02255a60bc701182d2f3e3808bce96871c045a14d018e024f624c9c7011325278e38089e293831c044e0496b8e0225aa125c701049515ae380856a99fb1c0490d4cfb8e02431235ac7010d690626380818889f31c0427c4cf38e02434a673c70127a931663808c5896ef1c045bb47e78e021f9a32bc7010cad1946380865099cb1c0471a4cd38e024f92089c701022531f63808c7c996f1c0465b46598e021962668c70124b92fbe3808bee999b1c049334beb8e022faa664c7012275331638090ee90db1c044364cbb8e0245ba65cc7011a590f1e38083c68d931c043644bdd8e022f72658c70121b132be38090c68c8b1c0432247bf8e021efa3acc7010eb106ae38081aa84670cfc1198cd9242d24ae15a892a99471c040b2864499071c0402a83e88e03320c21384190e023512650c04b047246f2531c46914c532662bc85710bd5321e2d887a899071c04688841d1a4517a62b885e8990315e43484c798f0e03e41144c77801a48da634c21721c92cd61a18b3498cb290c1a6899a98bf16e42f54bc78b3a0bec8f9445388a62f1a62dc6df06c121d643a8b2a98ab00349644c4ba4be2f843204be58a524a425e6c00f00dd114e229845517c92ee601b9174976b46949ae820492d300dc4be8027019e1f9a43dc0d9093611ca43cc5a10daa30e243ac9e10a262c9a121cf0d1cfe09fc78a40138026225a00dc021039e072c43c887b05223a0479282fb1e2d004e00d801300e2229c121887512d2017c4424969827e073c012801312d210225d8c35106862ec2461c3111c6121ee0e781cd1eaa3a3c17d8f6290f3073c2bacf931d420bec7bb42438aea2ee443a857510f2090c625487990f2188443d457590f215d431088c3048621ea461c1cf039622245e68bcb0daa0cdc461889e8aeb2ed44448bb50aea15f42f58bcc976b090c2ba857d0bce2ed2121c01b0396004c36b86d30485230e01081cb243d21ee2c38575266e1a3243cc8790892116c461487990f6110c43c4c4d9c5e387c17d8df89897008415a88888d271684349405580aa3202620c08f0c0609ba61ec4150bfe1cb2619cedd05fa3ad2618c0bd004d30be04e809517a530b690190bd27c5309e22a92e280030004004810080b315f42dc85b700b2009a612c6ef0e510a6e041829a9843447c23c4c1d83de4f8c98e4c198ea21d143704c178b1221b42f34c158b72072c2d086cd21b21944300858892af16ec9d2424b8496255a4a0c24b128128461258a109827092c91d46e584961b922b9c24b0ae50b1612582c48323092c0c846f384961bca079c24b01e5053e125814e94e7092c5394c1184964d82607c24b2789303612592009813092c8ff4c0584964d52601c24b26b1300612593bc97fb092c8eb4bfb84964f9a5fcc24b27b9224612588908af7092c2bd41438496050a50cc24b1431050612581409603092c5804bf784963132333c24b0ccd2fd61258d6297e7092c9424bf1849635525f7c24b22352fb6125915297d7092c90c4be38496474a5f0c24b23052f7e12590ca878f092c1e34bdd849644fa5edc24b225d2f66125911097af092c8954bd5849642d25e9c24b216d1a561258694804f092c0134589849616225e8d0bf10164bcc6584bcf8496436430082c48d731ae474f4bcd83960a5c10592ca95fb00c4449c64b15f9220e08783b091032204441834d112522061a383411101068e0d081a2979715d42be85ec97930e9c8f249f1871627c2334c20d0cd1) (ReplayFast.packedGroup 6 0x84c24182871db20fec76844839e0e0fec774443d84d2084c5b582bd25be08e452142698fe60214109800104ea09a43e2843d090618fc6a9893d1aae4f3c92f85db15e60f4c6c186c9019224d2241c213106d10f60008269042609d405987ef04ca43a41558483030a02b49c687bd087a2e6c9d6443d852e090496f843c84d3084c49e826915e62b3c6c14af3850e3634567c0c9124924f6109893c84d3000487487f304d20a7c320876b04260e7c7fa8eda84d3084c1348837927a4cc2134c001042643a41348837127b4c941438b7b1b0523ae26a8558906f1fcc1098001027e20dc76d863716d520de986823703e209d4143839f22063b34133899b04f6178c60d426984264b7c5b58eb9050e09a476c4183833e06640c1482f8e961d043704803900636142008ee690070fec1fe8d8a873f0e7c4f5441782ee05b40d543d38c06105c1e984f50c06456c1e9937107091fce10987f315e51fde0158c3e8f7b084c70482871bfd199658f8b208bab13048c84483827e282c155874d030a0e1416f8bec87a70214301915b1842105a141c04d27c627a2109c00104ea0a0c13b82851eca0214109848301660f4c3f782ab1986061405693ad1736157e3a6813f006e033c0358a1911220e121e9c213050a0a0c1e9902f0abe08e44d783ef206d0f4e000848304260a1414182771eca09d481783d324f616e414f80b3010a099406881bb0baa48e44038267014e448401d86fb198a0e142d0865522ed175620c90bf20750f4e2cf829f016602141e080370096033c5398bef199a395481e8d19093608841e98ffe89070a1414182771eca09d4241902f11d6157e1fe8dd08907084c142828304ee3d94000828f04ea157c3e28f27041a40bc01a8c610c464f3c81b84e91006355c3de84bd252e1fdc24192768abf0a7414f85d524f60f04817808508321094052903b208224f4301912122b6157c2778c4f198a14bc1c28c150b4231222eac037047245ea109c285050600041478275208a089441787c51e4e175405982ab015a1ac433290bb106e2b3c109466583da13a46e892c7206d175614182850baa41141fa8401206e19946e845d5850a0a0c000828f105e3c9c1418285208a164c11282771eca09d431c85d511d63742417c283050a41144178acf87f640ba417c82f050a0a0c13b8f65000209d48178d611ba20a748228225010a099406881bb08321094053807d2076410401d860322b613bc9618e55198a0e1481e865509362b3c0f58ffe9ac30a7c14e90450b26089404283c1006e012c53980cf17de333472a903d205e346624d885307a60c147ff482f8c7e20ba662cd191ca924f60428cc502e2014c5f7482f850a0a0c822893d080220bc6e8493d85060a14822863904ee3d9413a90dd006e24f46e84d5b825206aa6abca43057624926aad03507fe372a642d001062238fa4cec04b130509ee1e0829f0b7209ea477c2250446373a13dc5e704f330045ee4001800209d413d8279050e3a6c6208ef908323ba213dc00104ea3b6c13d8e91188243b246fc3f51da51fce13c82871d351f7e11a91be8d933b542178ed2873f0e7c5b742b189920f9a134c4011b0500060008275050609dc142826905623d94681938724a615dc2b786010d924f2c2f685e71e4e082c11d8283050a374413a82771eca3104422933d05060a146e8803f005a09dc7b2827524a615dc620903b1a06030c03387830ef20f7481b919b26ba4582158c269050a09dc141800104ea3d94681938724a615dc2b786010d9217b411d899c84d30a14141827504d20ac4620938724a6411431f8bb70aee4c9c20083f51ba23cec81b42b1850a09dc1418f6484d309d431f890e845f0c94968400184ea00041588c41045e3b5476d84211da108be47780c304ea0ac46208001045e237c1428269192a4e1c9298dd1207615dc2b786010fbe321411e902f0b3e32bc42293e3206e01041f992cd0fe6107c2488e55215e4102642c2751663494c3009387192a33ec9ed47df80020a141348dd1048e41146cd83ff205d09a614288ef04ea0ac46208001045e237c64a938724a61f7c81d8bb70aee180479d9037085e291411f8cfb04d123be00088ef1662360c9b48b7b87fa3b42598c285133b374499e936891df09d415888eb806e43723efc037009609aa202c3091db909ae92980850aee3554135435588323b52158c00115e61014000c28304f20a1c0008e9a855f32ec10440658fce028a000c275050e0a0c642938724a618041578275010a09ac92986010aee4e1c46f8283050e23ac62088ef0562030c134823d1b1a26740068029007608247048ee9062e0c0409583550fbe1e4c3c4806500820004778849b16e23bf24cec28705063be413a8d55016207dc02b84411de210bc5bd8b31069626726aac13f004e08240a482d916b909a6042826b24a604fc01b806b143209a45ae42b184ea02147f582b084d309a48a742b184ea021413592530aee0a1c1418c8511be04fc11e8d8d1aaa0ac40958e09245200ec0b28b5d1a3609a46724d5584ea02141438283190a065c0cc8cc51c120c049b248efa52e2bb494b82870506321446f8cfb027e091c06780cd0d2a4b7c27c894a855f237c141828711d64bd4157876f19f618f2475c215045a49d47458ca11b190abe15788dfa76a237a471c0e1004d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c4a733ce671ec209dc7664e67850a43aa72ec037013e2ee2723c7e7014d390e0a481ab01ca0e22701c4d500f12cde00b8b369b87195c8b34dc196de2bec3358b6c9b432f4c27049998c7e26626bdc76b076532e69098433035518de96f86370c7209dc7b94b8d80aa0faa56ec6510d2215b43574acb9a3608024ccc07325ea09041238aed264e266413a8357015a37049f180b500e609d440193f3242a09dc6d0499980e626624fac577087926669688dc08f4300041c582b30f42449c56f8c0715b925263a5837506791fae4fa87a185662762109c21317011c4e000838b171a449a15ec7a1050a35ea130c71d1b85087e8ab8199267615dc672421385662b62039c9990e26098410f91630c46084c01b807284c3266438989af043e0a3c010800104ea4c3477991ad22821d143a68185015a18ac313804b19722fb415e8e03129225043f5826115951c4e10f89991c86087c4cc8275261a3bcc38991409c87458c6ab821f221a1c4e10f87129c0f1aac3ac4e03875e0b6c1c14b5f87820a9c154804f1c6529c602782068427005c1094a659d9e3acc17e8dfc93231f141f4494389ae01541f3421f8c7e09d44cc8ef3043e06ec1e0800102d6025c4a18cc900e9250e042827513323bcc10f8097051e00840dd83c1016600040b581ab17a6250c3e2930d191237024a1c94304ea2664779821f012e0214147802103760f04059800102d606ac5ea8abb1a3638cc3b4808504ea2664779821f012e0a3c01081bb078202cc000816b03562f4c5ea817b1a36350c15e835919b224844c8860d14e126467668a651c95250e13a89991de6087c0428097051e00840dd83c1016600040b581ab17a62f540bd89910c32346c9558d430ada15dc2bc827107521a3415e8e032619087e723899904ea3bcc061828f004200040428abb014e498401480370076250c7218e5d0ed21a8c7228189030a0a7c316862717da0af41d68941052e0dc4621854b0812319c40a8661043e0ffc5af84ab1c0e27bc3068e109cbb09d404280a7006e266477986db06c23364724ce3d1499391e13a83b30001390e13a89991de602cc721861913d139163b48cd2929318ac4a44e4398ba4c3271fc07d271938f622e8a4e857b28c415e8b049c6f06fc2704e3596de115c5c94e339976081a718ce311dca128c7754e3189421294782487390e6422a59ac4a11a212c0e68884a521051aa65818b351345084e00682128aa7154c35485889c373f9417c8e629c13319c1fd854a933318fc4cc42cf859e12ec26184e086f30de41d74e078812319c91a8c6a9bdb06dc4704de58cae12ea4a4c28f004202b4313893f9282306237cc6f90b11114649f845112911ef63de84ba9bc333348b34dc38e461d622aec1790aba07026c8cd910942128c8074d91a01212948104d75893e391a6b8c95707d10fc61f88e611aea0fcc73343f19b220ffc1f88d709b2335bc1fc8e588d571aac353858894ef386c9e04a038afe0ba2362c769051e0084362818912812666501899914ee08fc0f9897c9b1b17fc3ac4a7784ea26645018037046a4a02501c24103e2091c4cc83c1000209d46308713053e363215fc2bf18c126666c8899914ee01ac059828f00420f040008275019e021455d8bef14061a540b58181181a33340d580e51b8608fc14f8b430976136c6e7c7710a9d370e1478021046a211c3a881851b862fb253bc28f0042000413a9141235a07d40f88a770e9a06145f68c190caa19f467c4a6585f23f42501c08500da43e24ccc275015a211c0f88d9103ea29dc8d6894300d602cc105828f00420f0400080cf010a2fbc34a80d3199a373c6f081550302303450188b7133242b447892df1cf20a1461b84a114c9378613a80ad235a02146c88ddb80da029a6e7cacf20462daa389d15527c61c4a6e5cf5b01dd3706161828515d136466c8862d1b81370e36b86609b831b6c45246d18d8a1b443ac4da59bba221c8284873894a128c83342bf84ea48843f98873057e26c49358119125e1f6c3cd924c8f6f211c3a6875100d601b4059828f00420f043db80cf0d2a22446668660966f007c09442bf923e0afc59b4da388ba24626cdcccd0975364612081f1048e0f0400091ad1b1b2aec1ae8d8b8d961b743ac4d6b9ad6372c1f78dc89ad70fdc1fe90269ac72c141598abe86872bec59783431335358687184e09aab4a5c4874d19980a1cb2662c3fd201931266de8ff907e63fea60dc19b03520342604c0d10352466a5cdc08901812dee0ce8a190d692c7e3a487570c79165693e8594850f0a1c83e4af3827e28641c34ae9a5a649046ee83f11bc92b3e60d899a9417300437049a595d23554813493d9ebe10647ae4935810a235246fcc19252d20de94b914e8fff1dac31e8185015a2f8433e8c188fe7238415f89a48f7b14fc2a186f3269d0a1e4cc912705660a1a21ec1dd00d206ac5ea8ce487a71da4394428786962b1a134c20718122f540d540018fe6021413a8269006e00040514213803229ca000c001087a1f1413487f3010a084c13a80b30fde282c15581850c564b1c2af85eb261a0a1c46f8ed8850f084c13a843d000202cc15581850fde18ac3f98085141609a42af85eb25be1f143a683d3258e0a1c5bc8ef1085e3be221ec269087a18fc364c2391339120e9ed8270887b09a401b843d0ffe) (ReplayFast.packedGroup 6 0xa247c84969a2c2442c64142b180aa0ac40d54849984a150a357c8491f59180e0008fa286bf000469a8f4510920fcc6cf42df80023274663827f18e10a1e2da86ae84d70d240ecc35f057d02b69d880ad0c7d058e71183111f4102b613a80ad046e1fbc0b180011d1a310468f40ad815a091c2ed85e1047a058c105800104ea3a34042914d0c821dac4b481d903ee07c41358c41012e21141cf93e31b590766000896904ea3a34042914d0c821dac6a985c7050e07641cf428784ca077403481bb21d20a1a0ecc26503ba01a4000827519d636b40dd83d527c64b441cc88452472180c8bb838526e20b7c32a914f160e4e347c98ea11f0a38840ec8f8a92d33e7c2138f94815b4ec4056863e8fe73e5420c8f98815b08e43f78163000209d40568e8c87330e641cd89f882c74ec40b1441b942e28020b1c7f302c6354c000827511521dcc3b584e109c60ecc0dd8181195247046999131083522a600090cd110b190430e911f1a3d212600091068fe718fc11d816322c6328406680cf00da01ac00082750fe64a4c0c091931a3d1fce15f827509c24c74442836f0c4243349f9874917b6029a15fc00111510af60198df88577351419c416382c61fbc13a8285220243a46bd4285847218fa0d6c1ad13e5099e067871282c709d40abcc410002347a056c06d039a32549c380852572033c066884d1ce6138204fc119254e49aa039cd7307fa35cc1fb90531cb21274825406f806e01bc15d400180e602b436f8163078202b413a8073013e055c0008ef304ce188c03b8cb31592350c4cc40ad813e0d84000815700e6027c03b8275015a4c3c6598ac904ce266477993db1aae31141b8828521c621342704285813e099c0ab8349050a017c03188f68577212472e426784ce0aec4ba426782ae23820b1c275013e055c987409f80e6099c36f82bd04ea0004039826702ae0f0404f823d02c61fcc7378d6313322b240bd831d09b225a2133c2bd04ea02b403982bf046e0a9c00081630a7631141b8815718c20aac05d87c522c206941e0809f19662b24009938f06ba4ea42d08266857f058c0ab827500020af41e0809f047a07740f882be95db0dc4171857f188925a60ab909a84cf099c1b886ab8d560cf215ec16302ae2bb20b1c969240e25a4039816304720af20b1c969240e058a5ddc5e506b90a166c082851b891ede3288de482c701cc4b48163046e0af63e28157212d058e3db80730bca25a411e81f102ae058c15e8e670192239a0b1c00102d6138c270815702c609d40568cb307822aec14e8ca9035613244058441212d2cc6302858893eb0a1c11e496982ae01cc2f2936904ea02b4320877308ae4d9a3dbc27502ae02920c2c58923962fca0abc18502ae0d840c286df00e506163db80b30782055c13a8bbb00e600044b481bb012205ac04b89f505561fbc0c249f58b72346c13449698f6e02cc1e0815704ea01cc00087eb0bde06141558e6f235906160c293ac8fd735ec88047b784ea00043db817b1c7d1ede0ab80010f6e05ac0dd935104ea01cc0ab800100161fac9298c2327b51fae4cc8cc90fd51ede13a926102ae4d443db87eb930626623dbc15704ea2cc403946bd8ec61af2389c0cd0f7e1a522cdc59b0b3e448c78546f987121bd437c42b38b421944346429b8ade32ba143c5b919c9084e01d829a820b04ac08241578e260acc039827513ea08e40ab8847030a2fb45df87b682af01cc13a8713000241f499382870db2308c22b8c0d09b24a4410981810fd6055c4b44c23992a308a143c9f50e264c9c039823b047209d40568287263a0fb418d8a7693eb345c4fa4e6f957602148a68cfa9ac70f048aa862d1a872aec67d4d178e26331636d89f698472aec9c38cfa93eb27d40df8713183609944eb8c5714ee4c9a5a5c53b24a529de221845916f127d638989f693330af4733812b14ed1b96372800b19990a1e389807304ea02b429d884724a60a1c733496981ee29da455ccc51b891c4e03985e500021c4c0c0929309c205ec005816b0122025c0dd896900d603345ed81ab09923494455496980e61794000871303024a4c0bd800b02d6024404b81bb0bc2176c8e08c8309c61384039827513ae31f45d88f5b1156009a389c27500e6179405680011af61902265c4e1263a453a039c4cb00e618fc97a409f806e027c84f8e7712f918de01b909f0145132e31f84ca8567008415988b8899709d40008073133239e426587130c6e1dc4948818100d608fc4b48725076525a68ca86e10d46082231bc7130ac201cc73c899904ea08fc4fa863716951c4e03984cb1cf24c9c4cc80cd019e000413a83571ac61c4c3b884d725221b5c0c09199075a38240e78968981b2e3c1598ade8e2701cc993871316952dee0488c0c92d301ac1de8a19035615ac6a18e088e2701cc159846315bd132e2658b7b1cf1132e6118d17133239e40358e6f04ea000405684cb09c2266473c80cd019e00dc039835d0496049c3898c3b12d1132e067931b0eda4c7c3f3929109be132c1304e7980e62bb273bc849199139be7378b7b84ea01cc4cc8561047e27d48928e6693eb077403480cd019e00dc5bd9253010a27d2739ca1917a606aa737c999019a01ac01b800104ea33a41ae83b30496345e0e6863711712d2e0398b4a8df71bec99147a19a2e4bf477747138f42)) (q (ReplayFast.packedGroup 6 0x73c270809b07620b645f183e306dd0ba62708f5b03bd0a1608a8e790132024c17482851a8a11ee9c48bfc85d318fc2f282e8883703a45f142e98bb64ddc08a8e790132024c2c085e10b12026c1df84e109c6438c98e86ad0ff207dc60b8be30d1a11f416c84bb183a379429f424586a22e0a08ac2e91cf204543b590cd048a024c6ab9336822b09148a782e917761a6c11e81dd048a18fc2708e79012602649bb8bd309c6026c2f085db0b8e35146a9871327c613444e39265095a11ec770913118962f842c486170836285c283875b0c0a22ac08a828b18922d22389c69b04ca0ba45dd823d048a18fc73c809326ee138c04d85e1016a211469292d122c645b45f8880b0516432428189a70366155e2ab8b548d371a6c45a8457114d1a6e174863f019a033c035824509c6138473c809b0132024c2f08bd30d2a3d6c5d8881b23021904422874903561c4c25986b31b35199e7c884271f09155e71a845715f62db494d8738848b0ba43b785e51c262eec17485e5252e155c75e82448aaf0ba45dd85e50ac21dbc508806b041208fa0c9cf231ec2404c0c98f9085d3155c1a482e90d3617642ef87ef0aae199c44088888ccf0ba434d86d31cf21dac60187270cce026c363915f219a2eec8cc800b10da447c6ce8cae8d371dac5dd8e130c7a187430f8daf127e0874444455797760ba431f92050aae457c34d47b9a19a3a0465745578f7218fc5e58e7905d20264049876b219a46046a28d531b42155a3dcc63f05d217642ef87b90fdf0f0439a862318e209e23dcc63f22be2eec17486670d373a043b590cd195d199e73c82e90c7e1b4c53686c70bbe026c3b590cd019e033499b8d5318862e14965866717c1155e27084e3138e134425690fa85d33b6c1a48e790f72188c63887ef0c3234949eb863f279a00642dc8b7322c60a2c8b68edb01362eec6a98265090217b417485a11fa61384769869b1dc2155c43a4dbd9d863e0c1118dbc8f731ee476d83489477108480b49a79ffe109c7fc40598b6a16dc27184e117a6134423e80588f7339e476f863f1db6026c2e38a53149a269c4ba8a5114761a643dc4ee1a03e109c8044edf8c7e457c5dd8ecd9d1e109c7918ecd041a3e4276ec0e90355367632789511b393b6e3b790cd06dd24f649e8d1f05223c8c2138f1c98e339e412f9162841f01a4107821518e13a4674880689a633a3c1f78d309d1f3a3c7c241ad942e06b21bdc3bd009a0dea6e6cf8f07f63e126abc86519c3215c68f4a35888628d210cc7a1044a083410c83ef1e652326464841904312f9e290852517cd05260a48be2890b0b8424282e28ccf199c26d853d090a4dba1cbc39715e9155e2ab85031aae285a46bcce111ad11ae2358dcc9dab15fc30082870eb1366e0a780270a7e366a598cbe116612c0e11d863e941b04fc60186d51e61052e2818a1702962832045c08b04e51e968418b030f4a3442769cf090a7d11ae81f8ed708d640ca58fc1f10fdd213e3b5884e91bf17942b0876b163e4a3450888df10da250273cce790ee6433405691509d9745848c091cc9d830fdc80141938522064a75ec6110096091a2a9c5530eb13ae6163934503a93ad60ee80690096099468d4eb3846e18fa427c84f1e612eee31f8bbb1d4d1ae607886b89d4f316c31f4e9ba6f62a825c2cb8505c13a063278ea11b02085c7404185830a073c1c44d9385860fc418589a48cd3188c6d7464f8c9e19a411182211b253a4665a820d18e53a3e762820d1e393a2e1ba82e2811b02342084e899a360812743c4ab096e30ca73cc0ad1cf22a6a742c091012e009a741c41d1ba939fe27084e3095e077a73cc4571529312662487090a4539de0928b7a9ce734944d791c09cdf194460f4e6798061b4c7984e5d8de23cc272cc567116d2e9e5d383b29c770fdc76f4de5881621126cfc1dd040632ee0348cba9afb205490181de9af715dc8904d7192ae2e3228bca9b153e25fc5508517153109ae135899a9ac71064754442f885e3e626adc14f09f5276e1cc89da87270e4c4ed4d57a4ca13ea4d3c519134d350e1df8bd5004e06ac074833c9a2f2cdc0d544b3829e12ca657ca45088a2932654ccc91ab508ce1199272934f14944e7435390fa0d4c1a789a686a70d4c583437b9ae20dec158435386a6263264ec6232415320e7c28f89083e3e32612c3bd035502b6056863e981b04fc4a08728822700ec0894873805a38ea250c4a110e52ed619381289153164c454492992521382454c02d11511a2e2b685790d1522a61159234815b02b43b788a88fd74074797439f9bd23772056c001015a3034757426b86a62db2056c26b073e458c05685b904ea2ed2135c26b181a0e7c3f580ad0186120400086af1e2a167c8b5803f0422297496684910cda307c7e4426b873e458c1358ca10c0509ae1cf86031a8a02b401b8bcb04d6498c5ea85d084d70e7c056826a981b0e7c4cec4270d5d0e7e3f580ad27b609d49298c0d22021dac05687ef133a43a41cf827500020ecc7cf4c0d815a1fac9ed827524a61fbc880876b133a43a41cf8001084e0ecc7ca47eb8fd63034611c60307fa1aba606c7eb015a1abc00083ef135e34d2357c0010d5d1fae05693db04ea494c3f7899d21d21fac0008c0d07fa3e5475282891f5930360008d7d1b620a246d44a018c021d624cccf831d42) (q (ReplayFast.packedGroup 6 0x319457d45678ace4b043148bb686a70d4c4ba923f14a128d67228358945f334c719416382c63a8a516c68317b928ae21d843924ae06640d28320939318042fe86d0920b272448246b98d7231322e6c5cf0b9a2e52514c5cd149d282e3b48a0a94470efc7034a21929a25e250bc47706cd20b64168758941f283c92b4a11a04622dc52d48bd84be22f22f5c5770ade17aa4e7c145011527265598469156925e61b3847725c925c63a8896b8e9a19845fb49599f42388c2528f948bd315e42f4494f9f0a388424d8f8a91fb23f44a788fd184e298a49ecbf7087d23e65f682aa91df4c2c5ea87e9272e29ca135c26b148517362e685c914a1206e40d8e9e917b07fc2c441c78c96071a45ac8b506160bcc71c48b59fb20be472948ab9d6e380417a8ed0915338ac75682f91ef9229e3b78b0e913300046994889800234d2440c03f18d121d6000911890d308ec62d484f8a362f9a1ccc3991d3521161fc88a890870a2c576421f853a087a40dc03315cd1fbe94c8c128fd72ea460847b580023a323cbc71117e11d6e3888bde8593000416442c780020b1a107c20f1d211ce632e8e8a8e6b1db45f2403d800200f2388c7350025184e0ee8cba87b30ea41ec45d1973a153229bc3bf12d5141e248895884ef09dc5f443c3871e0f0a0a1c1cf028513b6256929e88ff38847c28ea11a1a3e4a20dc00126910ed6185830d1c990e7e06081aa850b109c20c901883671d6c77041939c4a3a9417c8f7a830b01d40098b3082a7233452341519f5e3a941888e24822b249415a8ad4815b00dc5e680a080eb045403a933725261dcc866852925e6481c0a98115037e054406880af1cf201d499b92070c7e16cc2668a6d135246943b990cd016245844eb861d252614a49798d450a6614dc8cc8185177602b42ef8193073e4dc49d481b31d9a0a120d9c1b3145d0e7e0c9839f1d9a18d449e8a2c873f0ed4039844314c1064e8c4841b073e347a056c1151cf201d431f8d4502a2275c90381bf266e16cc8d284cd030a2eec9498537233203440578a6d13521dcc86680b122c214a497985330dfe02b4061863109be17b41a484850b163b340c992090c26210c3da841b27520754967441b927a28a20c2c33b0dbe17420a8c11500ea4cdc9498773219a14a4979920702a2054e9d8847c82a339e408a8075266e1d5c31f81bf252614dc04985b30a52133453689832616054c66440758c7e045403a85e5037e39cc2ef85d909b2481c9498e79109a354c30e815101a2099404d8099223e150428093711136061444c4151822a21343ab81bf00ea179473986df240e17648d286d30d8e136426b92931cf24c2c9318865013602640668983211e150486f8ca9009205442768321083618d449e8ad88837462474e83b59a3e0854707847e844318d452341b39a3e085411089510fd501d608a807504ca354c0d9884d240e226c1c48e79013622620d9c115037e01d4068884d0c3a22cc903847d022a4a4c73c884d00ea026c0df80d10c3a22cc6a982650162073c5f180ed0a02150425a8773219a3b2c6a285b3240e46940d98bbb06923a041428a2b127a0a2c4d083b50a460c3496743b5947a297452f89cd076a25da142ca35146506ce4eb85d080eb0454426861d0ee64334903911f08fa04540df9207194239e442685b30366033404980991a8a13345e58285022a2eec73c884d0c3a1dcc866911f0132026c3ab9207037e01d41a48cc91d9a04dc20d8fd31461106e1c5828b127a288c4b88a210f2e2722142d2ff1a8506ce73c8115109a1d5c0df809901260334448806b199212040d988690e22141a0d9c115109a06fc73c8093019a0264448806b06c2106a08ac63f050a39e408a86a303661ce23dec30d05ee3aea39cc09901261b7c389423191de360c1188ed8885f10bc7cb471386724e245ea428583660a1408a83611ac1155e4cd80f513d506ce76d81b28a0f0df414643e3892e2cd4831439f8e721fac10b839e83670a1408a8e7906de349431f8d450a0e1ef4901916d1cf20dbc1428d25022a188431f8d45108a141c3de920322aa31c402b809b03664cdc6a981cf07c60264890841b17c60a2c25980ed06a613f46de85030aad0f8e73c836f050a349408a86210c7e351442285070f7a480c8aa8c7100ae4cdc6a9809b0596073c3b3809922422f8c14584b301da13f428183e3134e115c38947bd8b6e0cec98e812307d51d6e21284292019106e73c8093039e02645ea83bf083622f239cc951083a088c1068d9887c70f8c51b441b839e033c066804b083606aa389cc651465141e19283270ba10f8e4e78a6f12f223e45204285822a39e4142809901260f8c09f8bd50a0e1c4c31f8d45046e0cf2389ce7924be211458f863f0bb60a348bb82db25c9141e08a828506ae141c3898237175d1c4e08a828506ae141c73c809901260f8c09f8bd5251a0cf40fb93e30d370ba45f146178cbe4cd48844507822a0a1473c809901361fe41ab90a316060f8c09f83bf09c2138c28385db0bc20a3485f861703be1a6c6a9884f10f21ef234dc1952335185e26080ed104e2f8a283c115050a0d5c8518b0304810f8e142811506ae13841f18eb310290f8e08a828506ae13843568b03163e0efc0e790a3048217841f1876b10da30148668553223e11f600a8d1e87c739e4142811506ae) (ReplayFast.packedGroup 6 0x33925f8cb870551068e193832906fe068c0d548d7877a0e5a39dcddf080241b21cbc39711ae1cea1cbc3970e7502e605c8c3097d3013c21f461791e62f2c479861697cf0c341858e7a97cb333c63a4bdf89ae0d825e7c00f19152f360de854e97973b447ea82fb20610dfe0d5837f13992eee5ea833c94271304243497785c60882415c5470b3a164c83644939056124c9e98eea90573c1477d8ee48fc326ec3f0450b8a16148450947bd8de2340224fc7bd1055124e24f84931dfd1ef63de8f0505e63fc22a9c74b0ea21d4c2a940e981d20b9249cc97712712ebe0ee806902ee05b468d8992973b17fc88f4abf957e2b8c1a8898a80cb05c4032499382ee05b44c94b0da60a41ec82983f920d91406379850095a30f440a94ab7884e10748144a8f961a133242fcbd70e51015602a81ab0112009a2ecc00115290d263b58ba8866f022468742dd85ba38ec6c242dd87de0ff46c3422d95a22a3c55b42158c7e2e7411683490bca136426b85d9099a177c3b9807500264efc32090cd17c2217c10a833714ea0b742458197147a153c6d692bb00e6054a10ad189042a23dc2278a44975301d40098d18930f00543334349930e08f41a48b9d845a1dcc320861d219a2e5688f8284971b106c320434986924c7426f49e3980a43ea4c4c4c313c525fe000897e930f261c116877300ea004c6258641219a44042bf84d3002a217c88f8dad003a208a4c3c22d0b7e4f6c3b98075219a447c142826b08b623da49fc075014908b6116863e8fa712448b386348f731c6c5a144cb80ea004c30e861f127d0f861f084da845b132c03a85e50bb2261c1df833714ea1a8c98e819d032e069408f8b8d2166262431087b9022a08b410a87d2845b01d411647b98996261c1df8a750bb2065c0ce931d171a1dbc2f28dad147a1ee24c4c76f00ea004c4538c58930f132c2f283410ede1ee2116ce810fa5086e7d08f9f0e0e3e6a05ec125017908566d6821b045a08541f78d96930b130442f484b87de379a265c4cb109525864c3898912c2301c4c24a21811e28825c1c17b239d2dfe0be91ce909701d4740823d140d02f605e884a873b0e7457d4b559b2239046ba8e4c940332545008c4495a3402c5688dbe963f1bc41d64a3b96aa2c7c2158a3a8b8b1d2c2e24b57820e059402a802696ab403480f841f20312d2634086890b112cc604e809508f52c7e80484232009298619b8340822b0454521492180be25d247dcdc7062235b2243c657090d1816302830705e235fa302cdbb05da363a131c2630141086e10d8215045a365210dcdab04363c42131c08704c61812462c6fb0a7d0d061a089208fa71f4c46288fa93e3326c0eb4285850a4c54806498d883e3eda4c1c17d01490cee9f1833a911b039417247a5839a1e92400c5b717191fd6850898313e23e823d2cbcf0d25193e21f80bd237916fe4468e810c9e35e21f2ccb70b110cee98e83e5191216fc19d46cd8b72200233dc7a51f0919d69ce915e8ac719ec2b18674868f01043fa4341868226341a38aea8d83346c8de46938d9a1b045ee86510d25295e1788e9e9413321476149f1860e3a8a4e6c0e505cd26660008998930742847c1497788c2368a477cbf708710e765b7839d13d523265b685cb16d5228e25b9290841f083c1f5414d829a350a3f4ce0523a11f864518a08811b053c0464373864e0dcc0d5414d803e05340d542f785ee185e18682f31fcd0bde77582f71d6d08864f887e0843b22d476c420fa162255a09bc983009a01dc01b81370eae34741e0807504424a3c10e820f137908864c1804d00ee00dc09b87571a3a0efc03a821d041e32d44de9188843b335409bc983009201dc01b8d05026d086622b8b28826f23bc03b80cf019a01d459884d709b204dc64c86df0da6378401b87e91306012453a807709b2013403a8a61163e34c4110413780ee033c4c18cc9166223bc3b8854f02da140c26c8137009201340668075006e1fa402d821914ea08745a4918912ee27349088a56843323bc03b8b31019e260c66487710a9e01340668075006e1fa430b88c904322d264de8b3588760c6c3128c46919301dc03a80370fd24a3c5bf88c91485185e477807716621b2c36b80cf1306332426c804d204a260c1ac92ff0c2e41945b14b31942201da58fc4591295284603a89f691df2c7c03b80750bde260c02680370fd20d844778349116e4a3c5bf82851d1e2842477c98300ee01d42f7804d006e498c96588ef251e0d4c45b4b1f80ee01d42f78983009a409413583610ccd2c3e0a7850087b704fc0bd83da961b1c6c65b4b038c663f0a576c17502d606aa19ac3bf01ca0cd2573c56d23392b6617393a718b1296e52d8df895ab0e8c0724445888a2ac2072c0e51db91e964298ea087c71e9468884a307c5298651e8a6094531d4c3a486e0932f3f4c53c42b7856e28c22e6c5cd14511cfe1a689968d3f07fc34f414d867a053439f440f8bf6103a559ce250926389a539cb570caa03a607480e5184a0b8a537ca5d1d4238841888f9294c717ec20a499586160be47bc4341869a0d044ca42b7960a0adc55f4a618c6a2d8a4fdc7690dc126ae4d58b0d01ea27ea52fcea11c420be47bb45fb8bf63632416c865105904c607a813094bb35346fc83071c5d296e1878eb094833a4c9f58da2836f04c40db91a2947b)))) (q (q (ReplayFast.packedGroup 6 0x1636633858d038d30fe1108a7896b34d1416347818812319c6358781187e2d62618c07511491c1631c8704980f273419e4ab58836347a409c70b10263f2244acfc30e123f12284c07515f62da42ab899b16ce27ac5b5850911291d8603a8afb16d227ac2ab899b0ec204ba556c5fb11652126424853c95571b4c4ed44fd8da613f2222c0010889276e2f48c1e91a7099461845cd80022aaa253c4a70b9a290a464c56f12791ad699d88d30d691fde5e18f9e8fa31bc43b6872887d7255c1f5460591922bea285c13f0b46217a27ec809183d0c668168e4f205e409c7ca87f71b910686034874f034213f42858cef19b635246ae83190fa1148e16e8523060e181417683fd1fcd148e29189db05f60fbc7e64aa383c62dda2e4c5c90d752a0e5518ab5089a2ab2307c60f21c527d64fa8246950304fc3da8bf3126a0b6495c45538a021ed42a949d3960e2a0c5408c0713a5166e2cd9138984f0e641108c269903072c02b8026984f45f41c948879bde3c0c83a8887210d2e2e11089ac969734dc67b4b1f8e4e2c7c3974b278ada32022a9c38104420e4c4d28a7a89a3154c268488d81ca223257ec0bb184d2aae54a8d9314f1280e9d98d4291932e2c4f548b584fa0a247b54399873222d2187c30f119127964f28db907f636d24f2c40107fa3f8a4f0d2c10ace15f40c849db9d8236fa465c2410f8a2d2a0b4c55902d2090245ac9db14f1223644693a70a01087645a88cb0439277e3848ae891074a1c441458f86e2280c988458d8b26163c2c68f0a9193279428d8b2a838f071c55545a993be27820e3cc8b119216a43c08ebb1d2e3c140e38ef495573c0484482fb1fd923267f48eed05f641da253c20b0b9a2322222c4a7088a2ae2552d0431dae394457e8fd68a1f2a942878aaa93c327842888b268f1f1e3c16a414d877e05320c7c18f036a24b2675d2df10a623c24adc17b0c290bde24f842505ed24464ad8910873f004c5ea839f0679063e0dc89a28197063c0654ccf884a3eb261bcfdf186d171639485c510bd32ee7418ddc975737745d58dd4997310ac2108e6a96772cec75285931f550bce1798e1e979707c43e2481b8d72206a17bc2f71795276e9e489da995f428c35c4977875e25da0dcc1b91bd92c462038954932b388c4ca8ea28a0314045884ca999523ea2637c00115310196052803b00c9206e40d8ea51c4a31bc7bd481b90a6206c7584ca990a63aaa651c1ad09f7342c27d4c9ba0ca2bfa40dc853103637e2462c8c50761322e6c48df105f636da644c2b515c530064a08c010311255601d8110921b184c104408b92562432044c2730116022468b45058a0a2554287895e861f146429289e0820f041c187495b9a7a28c2282c5190a0a256a504c111255e28225cdc29d173532161138d72897f0b6425f4c7d86061f947e94c6598fa31525adc1a116b52a4692a83028d3f34ac632462b8c561a7a47cc71111f10e361c68a90843f067c10f46a78bfa1a9a471c1cf11c522e600980751171231e0098075118d01662be805892d316dc4b446e5804a1b92134c1cb04d1306e60d8cea95bb1d0c56e427b839609ea125c3bf049530f62fe8ed4985304fc733443d839610f22afc0cd0abd303601d8d0497ff00ec6834b5b832a328a557c0871879254e3b48c0c88a31d4c65c439b97fe0e6c228490786061fe47e94903860642a47e9445392a6240c4838455155d0e6e2348452871b0e341cd8b5a8213042408380269413037426848af88be22ba1c9caf5072629e2484c00114f1237646e8c408d4f0a8499d4405880a117422f8908880b241c2308ab8878f15e4353939c876b2fb4154415982b207f43a8847a861f077403483c686070c3c6148303080a37fa181c3030602382a187ca09076a3b3c1878dfc8aa71d0c2a94023917e117c0114c29860a0bfc1838e56972f06a43ab880693bf141428d89de92bb201c21d862907d5246e1ab8241053e184248ac91527324bda48ac915089a246a25fd0a5004d046e34b811b185212fa168c02b05a124ee4ae893a8e7b1cf45cb449d9f7238a424e8fc48fdb1fe43f64c7583e62fd23f6c10b0762037c407442f885e1fb25d2cba506b907160a183850e960712638c4af236531a60b9816719910c86190844096530044984482ba656137a2a3c82b0a8e3bac2c78ee6928b11644a2437586520dd43ac40b9817210fa48cc91912361194594491988ce118c48c4501877a0b820a7c14f0a0119ce33981d498cb004c647819098b3351c0054c4d84820d82625c76d2521312605e84e097130f9c968473b8e760fec1fe8df48d672e2449943e7a2aa1aca05dd39b017602fc1f346b38d664f8c2b68e98988f27ac2888b66891f134c2474b5782e22d5a515d2e514552e1646e92e4900b0a5c19288048547357c68082a3170930c66728240900b201435c493ba132118422e893a8c2f1acc90143559796185c1aa42c194860b044924c27a2aa0d9c50a4c25a6f2125c9c24c1d839a07d414f8278982709041ab92d09377025404e80268fc30c946af42f585ea265474f450b9376142c3f047ed9d463e746d48f970fda010496a4767865a0d723adc6b915f50e7e68d832b073d0b061608b6a83cf079c3b3873d05823422359d15527c61d6c9c582a4838b07145dd46ab8d661aac1ae4c1183ba01a25fec24106ae) (ReplayFast.packedGroup 6 0x238c07186b509f60e1639782410f6a4f8c62e8a7b0a1e127a1aac02f017a00ec04d87f904ea082c120828d06aa0904132835d26e6226c4bc8bb727c61a6a1aac079092200ec3fc826500ea06fc20488a3263e4f8c85f8741070a0e5c84e89a506aa2c4a05ec02f02f638fc9c680dd01be31dca04835d017a08dc217833d263245e205ec17b271a038ca0480df1c7e0a2c05e43838b5232a46758b04817b01e405e838b067e01d48cc88830a121cec401808905f6279205ec1bf11464c7c3a08776805f00bc36f80bc86eb02d43e286f8838b04fc3b6885e817b0dd40178075017a08dc0e2838306ba09944eb8c65075e232c3da821e875f45844944383838a0dd401780750a7602f411b809b01320a341ae8265075e1f1464883831892050a1d7c075038a22921c1d16908ee14fa0e2c02f00ea14ec05e81bf038a0e0c8949252870701d420487b507d22a520e2c1bf005e01d429d80bd027e08dc04c828d06ba09940689129016207146484375817a00bc03a853b075e1cbc11b833f04ca1bdc03e838306ba0e641ba88cb223e28921bac72f04ca1bdc1cc87b50a2e12ec27084c106e90e0e4eb826500ea14ec40481bf08124a44765911f0e861d0427f8383091e4c0a1d7c02f017a01d41468099013614ec11b89d7075e0d7422284e309c212ec40a84c1168e050a222c72f072e2e1451243af84ca026409f81bf0db64a440688c910e8202c41c284bf06b90e0e24784de83c7000454d416980ea210c8a0888c817b00bc05e823702d201d436f85d109c2202429d835d024e205481c8c6503c6138435684e306ea130425d852d04c2448455a437580ea1b8c1b9cb3d1149078e1d783b305b23a120b4c1bf081225a403a86df0ba214ec1ae911f104e05a426f881503be03b44f68e850ce20eca0b4c1bf09a64c7c1d78ccb076646c425d809701223a142d78bd5199a2524059933b070502f601780750dbe14ec2e8823705164504049809906ba2f540b484e309c21ab440a80bd074e442425d852d04c2448423e40bd80ea20241ae88152072026c1d88775085e25241ba80bd154505a603a85d10dbe0d7411b828b2282026c0df840902d20ec43b68c4b263e1c7426f8b770d5a078c1304169881206fc049809917aa0a2c11b894916fa2f8c5f9882706e620540b4442f8516026c1ae83b112920e245be81cf17c510260df91c087d311642218ab0861f1da49c187bd07a5087e03a821999162a6a044c459043100be044821f2376026c0dd80750186090413289d721d2315c18783e906ae1da460981eb0b7a47e43da8d01005e112a1f4c075088a090465789ac861f46ec1d487e1088a1ae44d6421f8112026c0dd824121d2034418783e911a64b4410f85770f6a22cc62e85cd272210ba1f4c30f011206ec06890e904ca090404d8097064a2a0461f430f811243a4120809b018606041878c1318ba221c2048a9307c612ec5b1430f811209040dd826513ae315c68d80c306ba428c0fc83e9061d07ae5a983d28113099412080890baa1da41ab86f503d6498403e8739037e1b6c06885bd25a2087c2a9473984821da403a873925a20abc308831b231e2e2a39cc24103ea142a2eac6f503d60224120826521460d748b482210726175237ac6f50e7202240f583ad0de2362c20d86cb04822a4c3b4835718ce18b43138c21081e347a39cc6f5011207ac1d686f104ca4f1c0428241229a362a37cc08524291bd6120826503d6022403a835d064a07c419683ad174e1bc4042914d18821d645db876d088a347a0f5c1eb0482022437a8769051a0f4c28586ed03ea1bc464846f58482072c4eb826506ba428c0fb81f917c6372c3b6850a83d70904044807505160e9c0f587e10db646b418cc62d114907ae145824103d60d5c0618b89061f102418741eb8482072c4eb82650112024c1ae81f7065a2f8c6e5824103e2312c39a876d04c2298c23e4089863207ac044926100fa1be41ab86dd05ca0b8428086f504ca246c1c346f9918202222a1c63916050c661208089214607ac06186dd0a8608bc37c8c5d073a27f421383188df3090485186dd0a8608bc1874543851a09040f983251236096c68041eb8766022412083250e722a4c132838b067e01d485186dd1b16184c5e18543045e184400c81eb274e2cf4441850318ba1d822a1c28b00ea455445241ad950a111c53e4089835a088404485430732175618b8221041624247bc8da91c463e841688ea28a8704fc146824126e6099444d897903ee2edc5f18c330baa0c3e62e8afa811306b411080890732461c57d4089835a088413a809901260a34120826513ae0d7436e8089061e1be429f854308ee13541cb8afb0ab2269237cc6b11162136c23584c101de3202235c6f908d522c6358849109aa2a942ac86f998ba0e72044c1bf09b21b6c5e1854f09ae15042bb8477011106b60d683b3076209941458241039607e42d186f8835b0ecc13a82650516024c120835d07621b7436583630df60e24531874d18d62edc96881ad037e163626c88b0835b01d406188c5035a16344d64c8b88ba2a725e1c1bf0db6234a55cc45708b22ae2443c075018631745e18c8b084a221a3c0c32501d1102635c8001005f102435c854b005e1e02645d06b1b4a3ba2635c74d157646b234dc1cb06ba07dc34d4c67875a49841d986f1055d)) (q (ReplayFast.packedGroup 6 0x110229bc075030648141d585b922be46f40918537175e1cba29bc3ab027e16842f68bd70a6e3912220c3ab042a28342408c1f07560e5e6a98f30830717540c185390c421dac1d5800b08820e5c79844418baa060c005817702da025431083ab027e1bc437684ef0bfa06ac2208c2f100117f605f8ca4830718843b5836d075604fc397872d0b422f5c55785b7030611022eac17d0b9917462d08b270bd917361d5813f0ed61cb46018ba90e5e16848c280c11a720852060c3ab0182283411d83608a6f03041d5813f2706187430f894106c103061d593370eae188c8b9861f018201d40bb816d1d122ee410a40c1875604fc9c1861d0c3e25048b985390c42188c03a828d162a09cc0bb816d0aaa195460f8247047e030429b85bc8b5f01d48c285a980ee08522cec67d01e5163660193628b0f205c6d3427d84fa28922afc59913e1154e20382e68a9b1bc494e45479cda32e472f84231cb50a0693c881a84fb4c8445a828104fa0a2420f8f6e8a831c9c28486ed0dd615ca296ca7f122e2b0458e8b2101562be228bcb29197d134626884de8a1f08fc09b4509905e1c9a27fc13f1ced13ee19d81de88fb082c09b823288f31b5c2f841a3834603a2235d113250e4922217ccd1180d0f7e20d8d5486eb077403481cb14590dce58c8924866b05f4089433380d604da10cc13701a1071653083528343167433941698b3a167c807414f8d42227a00dc01b01ca30c2012c13f10bd006e0a786d3029e04dc035802500361d5c5cb800b063606441ed84d507d9006e09b823b00da053c01285dd019e3cfc03580270036225a012c0cf016a2b5409b80b500d6033c00f86e5029e01b42f1802502d20c6c1f68bd309aa21fc5db8239047606840a0809b16f633440778b8508e20b7c4cb41a1829e1b6409b806b016a033c00f80250dca1ac4072823b038a1d3c0f4800b0cc215cc205888f0341071609b806b019e009403681ab0bf612ca0b4c751112225aa00dcb1b0035053e0728075114a05a40a780750a9a14ec0728137047201ac036823b0f8a02d40e283ed0cce00545db84b303662f8c0908c5927ed07164c3843e82d3053c03a854d026e08e411d813700d603340678be3066a453a0a7c0750a9a039409b823900d601b40a78001114a02d41ba87b505be033c97581ab09c204840c88d1e829f01d410c80e581ca024c0488e3f029e1b4c07281370126021c11d83df23fa0a120a7c0e50106033409b86fd0122024c043814f047208ec0e283b302d2312a0e2c3031212347a0b4c1bf001606ac5d383b30eda0ba439a816913da0ccc130841b1046297464d40e5819a04dc11c814f228206fc035807501ca1a540e78587027e15345d684d90ee2135c36383db22ce4a441f68129001606040d58b3506e618bc13040e5829e04dc03681c501ca10bc87e87b4885f04dc07281c5047601d421784d70da60fb4235818102fa051c1818b3d035911ae6ed8136885f04dc03580e5038a009403680a7019a06fc29a817d09be002c5ed40e5838a4c6c0df8137047608e40668335029e01d42a787410e921dc472187bf01ca202467c87b521e643c48d3897712123e0a0e2c1bf019a053c04d828d085e07142a787410e92390c1d841c5885e053c1468ce90389112e2138cf4838b03340df80e5085e053c09b828d013608ec11c833507621bec721854109de13640e2442f826e03340df814f051a08ec11c833500ea1db4174873518962184005842f0a76453c8908284885f04dc11d80750d8e298c142829b929611641a1414f837e04dc11d8239039a10bc0668335029e15b42bb85790bba16dc49e911f0389053e0df8137047608e40e6842f019a0cd403a814f07821f1442380e5199a1d443a685fd177e447c33085730389053e09b81cd085e007c14d809b0516112c0a7855f1351112e3a4800b088b228c03c414f826e033403581bf039a10bc00f829b0dca0a2c04d823b04720cd403680e51442053c0e2d14f0509053e0e681bf0bc61dc43d281c5029e163214dc07524a61e6464a8b53053510be042869487bf01d42f780010a9a14ec68f88b300d606440df823b04720cd48a78666875f00743334397996239ba1c2c07511ed0e0e3ac83291a010dce1d8854108f242fc37d4363905601c217ec2fd1cd10d569688be904110cb65688114855f204482a40c1808e03020e3c1b102b5052e4e28fac817b282426d402f817a1b7c05e86cb0dba00bc0a5816502fa026c01d81bb2252071c09f835713ae03446328c5717e60f7c55680e3126a356c1c241c7829605ec017414b817a00bc0a582af2332052c286803b014e01e49c684d501be038c26c8c7704ea1ac414682411236156418d8ca308d5052e286803b014e01e426c8357041601d414582411712052c3b48bc506e5052e62e850d0076029c2a3828b04ea4e3407187f900f2124403a80c307621fb44628b6906c64a1c890814b038e0e0a126c0671076093214dc57705350ba60df931e855f466439742138eb20cb415740bd93ae099401780bd027e00ec1098e3f18ca06ec048817d21d2238c7428c570e5e24d45ae80e31a161ed48788a24842700bc04d938d017a084c01d87f9046e0a345108c7700f2275c1ae833d0e861c0445182e8842702f401783551c7e05f404881bb042604fc01d89d721d203446328c5717e6) (q (ReplayFast.packedGroup 6 0xf240e4456b807a1a6a2abc5910f8106a60d48aac85331d3c14c4501807a2fba20fc76d083d127e3b990cc89271d4428041b986ae04da0c7c1b9031d0ed60278b9a8403081c2bc81cb0ada0ed41004477803634fa234cc390d5510ae5fe824684c7098c05244038b421a4a1e1c03b16ad0f061e08c1c874726246e1439d9826091a0e6c721151d01560e6805486ff06ec5bd434b8ea62b7217ac34d13cd027e1a5809e85474adc15142998cba0dfa0b0c38b05e9056e0e688bc827b0e745b383c302c204544cd807516d6000454a928f013627ac0d7813d188e2bec2ab815b0f3a207c2238b61167a10ac1d1829916de100c8da442b881201ac05a80152456135c4ae43a387460a321cec115078605840008a951766026c57d8557133627ac0d7809900ea2dac5b7839d0c161e545a684770ff239521e1ca110229058608a8001152a026c08a899b00ea2dac0008a9513d606bc0b08b6f074e2bec5a6855708ba2da421587250a6614a45b1807916ce0f0c13e8b650cda135c5b6444b8d0a4e8a215cc4b022905864f58525022a01d45b5875f0dfe27ac1c5860b15f6155c0b093530e2a2d8c6e084d913ed058643387a302c110862238b60883f1bbc3744115883e37cc08a8857084221345b4442188be249220fcdf32762045219bc33704dd0fce9b1807500261dac393868101e50efe3f48335092506c60d781b111c10ef6017835887470a6439a8366871b021498d436597760d721b1c0b311f10c763b48c0114150bb62348b6a85bf1dcc270427d84fa39f2156c32512f109f62138e6484af0bb4372421b92fa4a8c0238049082d01a60ee80691a56013c029841683cb179427141838972478403c91bb1039028e0d2833914e10196052803b0146021c25b803d00ca06940c191dd1042425a0c1c18309a624ea0c1c17b0076028c043803d00ca069486e8c55096e05c48fb81650ad624ec26c854f03ca1d1419582ad121e060a0f4d0671bde0fcc83a41e5947609f48fe41c9839243d20cdc21b102622520c1c0a3010e347a086c42b131903960be872e80f712dc18e40718e861d2c3a8844a807b4bc401e83bf06ba01ec3a4819b09b201e40be854e807b043403d83a303d200f403481dd077a0efc01d8a9103ca1ec441a91f10306453c0e28a2909b208f4072860700e1060e1de83bf152233dc5a58ce319da2bfc40884b719dd043692d84b7021901ee9fd81e900f633042158cc680f701ec086c17b007a1d3c3ab87490ea6348a03dc03d021a01ec67f83a319b6357424f87490e9e1cac1e081830d6e026c12b4183992a32ac6ac87090305095e67f87490e9e1cac46b410d8e9200f43a7872b00f60f0412b810d03c62e4c04d852513e504361e0807b0e9200f43a7872b04ae00041d185190a3627e404d810d150d095e6fb85190d65060e03483bd07820a441b28ad2821b0ef41c68be480f71d5c3a4863d00f601a40ee83bf0d6a4ba410a407b83063254105807500760b7c0f492f110ee1eac0518983000e021c086807a8307082c13a807503d24bc443b87ab000e060c03d8503021901ee03a806900f610846ac8cc716fe021442e8cac80f701a46a08d3b197a2dfc03d8085194e0a4412b4183967e4b9c089c17b0519043697881e910ee1ec441a803d074601d42158d6519be4a245e3870b083e340c6a0817b167d00f608683bf03060d040868cd5022633c46398069185632d401e81e88307043409b4113821a1d3c3a483c10d6a1b4c0c185ee821b01a40ee8113257e1e6408986d309724afc2d0806903ba1d4c01d823d021a0d8c27191bb253d1e6600d823c82274afc3cc410d80760434594801b02251e669ab80688f23164c0008c931141044e06780cd0226304428747778096143a353c0b304310e561c68b090dfe43c41ca8af4887702ec92b443988721a9c21d4775872246521a3c8f31b023b1c1a38ece8ec300bc1b0473b80ea453c1a98a2303e24e9a0d1c65903451ce6690915c8e1f23d451b8469147114063a183290a011bd68e4886a894b11f42dc85be844f129468a4105844e0c1408246e38b4221ba33bc7af0f960b22106c64901b21e4441a91df020219dc3ae812b168907b600080c90dc500f62d5803d0f5a1dec3d590bb0b3e083400083ff03da378c3fd46e59fee109c7f346e387ee2cca370c55921c62e2235ac01b00ed1aa60008639154d1a8611a81368d3731dc023800d16b605c466446738e1a41a2338c76b1de5121688481df0909058e0b18d2714b517562d086d3096a0f94387444b8eb22d0c9068bd88047175401181b3050a14e42988719224244c490686251686112c0f445d581820eac1e589fb0ba918be98e920303dd008e011914f068246ec46f894b08ba1aa2011c3ab237618bc9b686850136008a317d1bb09c603041d5813f0ed21a8c37086830c5e1bc43768bd70ce607fc33846738d462cc2338c3ab19b918be06087690d461b8433e868306da0efc1d5813f23761d645fb862f1369199e04d89928c5f183c4c284fa848b267c1228afe8c3f4e0c32145fd827e1da42ee85e310bd17569b685cda376138a2b9cc790d6d14de8a781b2888319f42b943cb8e860f2a060c09b018246ec49d43e58e3e1c6432883e483070efc95f8d9f042903063b5836d030603042f2933725e63382060c0c10a721732060c5370182) (ReplayFast.packedGroup 6 0xb9c61f41eb880e0f2c9c187b503d61da41ee83d283d71ed40f583370c3d07ae0008163160e28c45828aff0b9641944ac82890bd21232057c3cb1146025c8dd930f18aa058c53c87b521ba021492981eb006e1d5c2a280af0e1d22c60b18a7891470eac011836107a61bc43768cdd00460d641d580c10e5e187c04b80132376025404e816d02ee2f540d580bf2135228614b8a30913b309455993789117073c44586b924f22272445c001111503960bd80e4843303341204097837601d48dd88a1016a08640689197116205ac0c0806b016a024404b81bb0d2a1d3c3bc895d021e228a458c06b016a024404b81bb027e099c0a0874f0dee257429888a3a2422cf42bb92c0914346ec618459d8ede1a0c03a80130b3919462d086510b11125e182812b01b2125c959489f837a46821edc0e3007646841ed816502e23a145f981250355226e2d09394842300b410881d6912b1de434a488f949a0ad456f46678002088c0eb42998e960a6419c42ad82ee05b43ac866683db08dc9b982ac808301040f6486d90da1a3a277c74d09de201a446c74119f10c8650a8320911321bc46c488790ae1902441c04d017121fe03380d090e700ec3df413180c60d34098486f80ea2e0422c8b6290db276c24ec76b1089035e17c80d6892b127443684951c4d1b060fa86c085f7299417d827d05f21b9217dc2fb118521b624e849709463efa1dfc9b7077e25bc46c897b01f209f21dfc9b712de239433688d88017002c1df43bd80160ef2346c00b0d1901c6005807090d7002c927476180161d8210dc00b04350cd6005833490cf002c63446678016199a432c00b128510be005842e8bab002c2ea406f801601ba27fc00b09fd00be005802e861f002c187438380160e0a1f5c00b07d5068e00581a28427002c1094861801627d242fc00b1d110e7e005839e8787002c1e1485d8016284a1d1c00b074510ae005842a8f73002c3dc44878016121a422c00b1cdd073600581cc882f002c20b405580160152107c00b041d100e00584029087002c6e1483d801627321bfc00b06fd20ee00589c8906f002c6f0482d80162b62415c00b15d9209e005882c8bf7002c2fd440f8016103a411c00b145d20860058c3c903f002c6b842b180160ac2130c00b04c11ede00587b68567002c159481b8016391a368c00b0da1205e0058aca84f3002c13c48138016346a401c00b18c909a600582689003002c60647fb8016344a3f6c00b12ad1fa60058c168fcf002c5a147d1801634023e0c00b13811efe0058cfc8f7b002c9fb47a5801633ca3d1c00b19cd1e6600587e68caf002c32b4651801619423cac00b19c91e360058f3e8f17002c61d4783801632da258c00b0961196600586588ef3002c666475f80162faa3acc00b19911d5e005886c8ea7002c5ee474f80162f6a3a4c00b1961191600586448e73002c3df473580161d620d5c00b03551cae5cc8449126d1c56005876b0dde32da385c0750ede43349e1845b08922d8237ac00b053e3052374c30704f91b069e888f88d572c344ef89a48c9f2fb48d6428980023ab41448fc68baf002c67d45d384ce04da007c00f003e11c22abc25b051913ae1ae84838016362a0a4c0b30e220522238cc750fdd10e626a860e82b719f4341815b06b1100600882d90e250f9600585db00ea004c3b5886d07c90f763788a0086434b941904297841604dc14b4387a4ae310421c43698c42495c327435183e220dc4a54345842a2bc219bce5d09050c5672784271ca90c063198a1e85d7106c63091ad02790a56994855684ff002c19b425985fe0bac1808dfa8293096c15482a503e61d340a483868197017c3cd878d01964932127c3150a9d09361a8930684870e9c3e8422b84b60e040cf86f483c32c5464b41d9937a29520abc5990b263f1a057c20b06d20a5a033c27500ce02cc0ab40678002033405a80b30332030c30181e1049a21d420081d90d26480c2bb8889008202bc016822b108a019c31987830ef20a5488f8fb6815f07840ec81990d2615dc00080b5015e3abc20e84131d5107660668603049a21d420081e100020a5c12181d9133a3aba0ecc03f0b56030c016859300ce45ac3c1878b217620f412785d7062e1ac41a281d8849b002c0f080cd0c06000405a80b3015e06640cf807501861b04121803f1d9622241fb824d04b200b410880670f061de41ee8f4b04fe3eda12cceaf083a3aa2121c001048509360058b9d0826219467d854483c3033430187b5000209d405a80af0186082c23881e10d5e0ff468f8427084a10447578e2d1132167c2758fbd0936041496682bf007e08dc78a41e18f6a07840c08899084a1aba0f0c00b0f6a033430188750802082c0008275016606940cc819f0186391c2e980291112096459d86af008212f496681e10499174e1238241045e2e9a0d8c1b115ae258a01ed2b50ba5002e01e800a8b5301d42d446758e321c7c30945f98b7219d21e3c1cb17c2188c1e3866888f312d423c45b1942e456a10bc0410b62085c2fc420d841a11ca1fccae514a60ad4499424d87f2010412643c5878a321a19ec9bf06790f961a485e107ca0092346c655039e16843698c170d191a9e04281810516029a004d2b3001221ca2b5c56b248d0d2e3a8834a84cf00f4133469b807a2ffa349c6a72349164609f87388393))))) (q (q (q (ReplayFast.packedGroup 6 0x18945a48bfb0c5a07b441587550ef220dc8dc8127024a06441ae886083db009404b80130c5218945a48023086a46e42038946836f008c316938723f2025c2a941818aa2025c0098025004618b49c391f90c5218945a48bfb0c42106c8dd816f0716060444e81b683d7025c0098025004618b49c391f90c5218945a48bfb0c42106c8dd8bf70ca619542a8816f071606040bd889d0caa106c0dbc2450a5a478452f416f804618b49c3841b22e61ed40be806e82db14c40b0c40f1a3d056e0b581750eb225f2077c0ef057a3a92077c03500623892055c749108901be53c8055932a05841798df88047008c02a80c100de0a5c04b91bb02de015404b815b018218fc578405587560a3401280550e32056c0608097237602ac077816d002a190c4578df682db20ec4a940ef81560eac58a80970026027402a816d02ee030403782410eb2009c14680250e3214e42b685770af209cc2aa82d9209e17c41568bfb0da102ae060806f0482015404b91bb004a0eac146825f0e321b141db8b15002602740b681770eb2009c0be871f0a7214c405581a505421cd41c180ef0986121a055c0130eb21d3c26e406f80aa0eac0bb816d013a0a3458a80250e321c7c29c815b0182025c009867500d201bc12f829d053e1b14134874f0e6a07c41a5406f840a1f7c109842b002901560ad80c10756009404b91730c86015414686a100de0d8485181b7136e155408380aa80df015401283ab051a0254341883b00de07aa0dbc6a106c20d744db81ed05021ada02ac05501820eac8b98643012e46ec3e2909a80ab0eac0ad8095018245cc321833f004a025c8dd8af11bee1e1c146824103d6016c70b8b4f00aa1a2411485730a2a06da02ac15b012e03041d591730c8646ec0c7878715e2090402d833f004a198c04a828d03d6385c5a781331c3a0274009835d17aa47d4192830b0d22067c0cc896d23ee0152192c6550cfa0d92185c15b01820eac8b98643012e1e1c35b91bb031e47d419f80250cc6004c58a828d0482016c0f5835d1c2e1a445ea842f169e04cc0b88e1d235e0d9c140d3210a8e0c2c51241eb8ed220ec2a6827282b703041d58025012e008c68f828d013a313c1b391730dde0db436890bf00260d841ae8bcb25ca25e425f82d92146220c12040af815e333c7e140af884e10a47d440aba41a3242037c3c102b5009614081eb00de025c057832502fe0094055890e804b0d7c057832502fe00943fa432586be025c0f58325121e0094537435f812e0c941af40aba7060f2c0554325804a01bc46f80af0a721732057c0e5004a025c0f5801300de310c3979179015e46ec4878a6f12710a26471871283d707ac03782890fd643ea144c0250046025c8dd8289075248e484d430f8ed21502144c72f03d7481414490bd03d50a262988c4f22aa2f42140c025004507ae04b91bb2135052e0cc9135055502be13089e30c8502ae1f2861e804b039404b80ab015e0eac1d481810296442401284bb07c64b6a012c0af0752052c884802503020eac05580e5012e46ec4569109092a19941cd890502a202fc95c84251131052e07281eb0d7202bc0c080ab00de082c04b91bb02aa24640a541eb804a02bc1d580ab012e46ec000890f017e114a012c0af004a46ec414882a8297166c14040af804a025c009872f015e02140a5841706ba0c9c5ea832b0aaa0274661414b8e5e4db4055802501ca01bc04b91bb0296030404e81eb05120884851821b04810a2635b8b8716520efa0f5c1631271052e0f5816311622bfc582860d029507ae0008404815f4e0c055802501ca01bc04b828d0f6a0d7445891e7121d02ae3b5806f012e004c05589e3180a1e9a055c76b0c3e451431e40258dbe01bc1ab876901ca02bc1d585a307a60c3c37586ed075600949c1936d0e5e4474055806f012e004c146809d02da32443cb847103ea0694077885d0b8902be3658769015601bc04b801303a202bc1ef841b09061d4c37586ed0d8102be037835701ca02bc42081eb0d720f720f5c76901561f448a2830e815f1da4055806f06ae025c05782e10fc22ca412040af81ca1ae404b91bb0c7e24e2055c6f1269501be07280ab00de1dac3b485ee80df228c05781eb05120c94393806f000229bc1eec09706bf46ec49c406f8dda0ea404b80130b1a01bc6228215057e28141af826a864b0604057428998b602ae0f580ab0ed61da414484a710e90a26057816b02ea228c1d481eb01561da4391876b0002025c8dd915b257231143a385770afe0a2441e829d017e0a5c47e42898d720d4c450829d040e20ac1958c8284d30a74134416f908227fa055c09703d602bc0c0816f11460ea405582890e4e00040bc8abb00de180c9f08afa851307ac000816f012e02bc1d48181015628c40bcc6b9064a29ba055c38b052e310c393863d0dde2aec15388f7147e293c52580ab144d05be0b79145015d05be0f58001015e0ea43e8863d02de1bb414488a3015e0ea40f580010d72025c8dd817502d6311440b9155148105be05783a903d600043e887270e6a05e40b782890b820cde409820685130a5c35c8a3083d7228c04b81eb0ce22e3477941eb83d61ae405783a92212419405783a92212228c4568a9883d7228c53c40af815e1cbc298938326da228c04b8cb3080e07ac14487290ce222c2144c6eb0de2) (ReplayFast.packedGroup 6 0x1dcc3b588571aa601d40b041a3831a079425b818f034600b489941a38bca063c0f28491096e12ac25a80510002221c3b9818d0416166c0eb87ab101a068c3d787cb0c62032416441ed8c92036410641a39ade375c0d18dde831b01440f28491041618c40c6800110ee1ebc3e588f308b60b220c6c5db013e490c2f28051110e1dcc3b588571aa6079403a926902c312ac0b0852f1a5606348b04161810e14fc0fd841081fb414c1fb8dde813f01442f288870ee6215c6a281e50956138407e809e80a335140f284ab0bca014468f81610c42127c07e84e082c3351403a90970ee6149c20740519a8a079425a80510ed62f14866816080a3176c0f28051248607b468f81fb8866105a0f6c0750956354c92181eb0c4214fc0c6c52f031a1a940e084f1035501462ed924300ea458402884171a5507ae24f92dc83cb07942f281e18ee6127c0ad41b7806206da0e6c3a310861f0469684c309ed06de2d687b30f261eac406831108ea11bc28990e0834703643248ba108e5063e6a28239047617842f28075213e00dc4be8477009201340c789c70a6d063e03a85e1213e35142f285db0ee6127c4438d1f0ee6209a01cc039248e219c0854181800223fc54a844f08ca2a5c24f8a9a82eb011c415416f860a1ba20adc8871109027e2f28075110e1dcc84b407b8bca08e403a807b013e0194271849f27c636b43b98886813f179404f817b020e02540b7828c813f01d430a407b8bca00740ad85e50bc24f2c03a807b013e2c54146816f020e473a0b7c03b00ea004c27184df093e2f4c1da91cf037a1a6a04fc03b01e2077403a898112022aa403281b5013e138c26f8a8b093e07dc09390e309f6238c44f879880f705ec2f285e1279605bc043807b147505be03a8b8282b717942f093cb00ea09d40ad8999057e0214564415b8bca00720a6c35d09c60f0c638405580aa01d431b4055829a015425a84b9095a01d436985a1051a2c5464b8a59165223448ee8bb109c1053603a909f02b6325a02ac6d30ba204b402a846d093e460403a80130b4201c42ed807500261b4c2d087e90eae194c127819709a10156236849f0ee601d400986d30b4219044438d45220218745f0812d0caa008c39285290a2e078402a840f1eda0e4c3f9412d8bca1a3a086c49d0d1d02c66448a5080b33bcc2ab8af08023073c008856d0b421a0c344835d21460d840968329064e01ac0368059029a06fc8f0405980da073c05a8bf31e760b6424284de8023043432a86f105ce007c00881cf17ae02c40df81990dae05bc00d805882df033c096410d8162033c08687690e8602c40df8197025a195434884ad0d1a13842db8bb0825b428c626410d815211e439640b18caa02a40588a73107a0c9c37881ab06fa04345798136821b02a4086847922e504360588a730caa20f4378878100ea068c722876d06c21a44120889b231502c632a810d015201d40e780b1025a2f8c14686d706ba428c1b080f30a760862096c655033e02a4096915d05ce004401181a5103504b60d28655021a073c13f857710760d74851836106521fa410c410d86c602cc3c040f3803e0b6413940cb86520cc411e40aba2422eda054c71b0e421c940558097252202a4669816e81531c843928097252201d4055871b0caa073c5df80cb17ee2fb4079844b0dae136c19d81ef263a10e430980a9236103ce27084e312da1fb479d833b27c63132065c6830d12138a055c65518da0e9c1b883a90e4a11ac85587210e360e2c0e7809725224af4055914f06821a0c369864f009502ae95e82bf0156112c3f386bf08363882055c2bf13aa01d44b089d301ea38848fd8e4a812f008c04b83a70149025e32a802317810096309820480430a3c0108bec804701bc0118025012e46ec05583a9021a451c079812d026e08cc0ba8353019623f415f92390f0905d600987b917f623f2096c13704662104321826d09960d4c15f8a1a821b009403781cd015503ce0098ef3039a1ffa055c02500de451c0118097002602ac77987ff185216842d740ab804a01bc8a381370046025c05583531332161a065cf9104663e3c31f8300815701bc09b8025228e1b4c119867d0ed2025c009868301e646ec4ff404b847e091c025890c80df46ec0128097031e01bc342810d025a02ac5c7892d1722268c45f866316d217240658858825b02ac096416f89c21ab4092412d812e22ba03fc07f025905b603f8830829701fc3bf41258e421c6c39a410d80460004055809723761012055c125266d01be092802500de1dac94b88450c8501be2e680ab02ea05bc0928023004a025c00987690d0619f42a6810d0e361bb45eb86c1121e052c1ab87d100dd052e00986ed08821a0c5eb823f048e07ec4be410d804a04943f340ab82de02ac04280011132021c08686ae815704940118025012e052c3da87210e3602ac39a8feb02d9052e0a581250046009413886ed0fce48320a5c16f024a008c01291f9075215341ec80850ed24834137814b2446453c4cc417582ea060c0124175804a049404b86070026491c123823d0b72100c1e7416f824a009438f87190e6a14e4011809718aa02ac4be816d848e09043688766824b0494011841b015d0496092802308361d143a8816c824b07ac2b881b702de04940bd8180824b06dc0b7817502d6025c00980250c52)) (q (ReplayFast.packedGroup 6 0x25e447892c80f703dc07d898e80e303dc07c89dc80df00141204051805e08f2021c079037621ca01fc261061d00d6695804902e900a60a784c68013127c27040058052001401f859f001200d411b8051031e010c0628491015e109479e88811bdd010e2f287450c42056a01ac035007f00a40288005084a3c0a01ac04300de00fc105800510ee1ecc3c48035031e085402880291cea37bc80f8105025642045b881e90ffa41d2037c009031e01ec0c182148013002401fc00100a202ba004c005084a00140048051084e3c0a014c4270009002600284270b360014028818f0bc217942ed820b0012010c7e18e751bde422c42b807b00523cf4840803f09324392021c425000900a603a8013095e038c04b84e28013082c00280510942002421288770f6220d43d987930f561f3401a908b1fde20944498bc705fa035c0d7875d238500262f2800903c2138a004c0f1000a01441058491097623cc004800500a2063c2f284e1098210940f440098bc2176c02884bb26e2187432f80ed031e179403a80130ee6134c24786f30e6a032c1434005813e01440c7820b01de00a477490671bba01c42cd906f09460c4400280c90011001604f80ef005201d4009805100e2278c2cd906720de128c7748311041606dc830806f030e1eac85d87b30f2600140c78ddd0bca010c3b9926501921412021c18f1bba04ac80682371e5e41bc77485e510ae03c402885e10bb601d400987b70b12010c16787350bf6180482d82771ed5010e0c78ddd0bca176c10584d303d6414410b80431ed60c5c4104005831e377402890671dd2179442b85e10bb6082c03a8013000a04ac26f84e3201a130c26084c50ee608dc82887a30e6a3cbc10b85890c023daa002c07500264acc00280d3109e025e3b981cc80e3063c0148ddd1dd21794077885700de027c1058071201a0c1409580970219031e01180a4812f12442568aef01b24182038c09f00523ba4018805120ce03bc2f2885700de03c410580c5018e12442568e1b1fca3f7c83092950f561ecc4068793158a144408140298416176c037809700e2027c01885e501de215c01480c501aa08dc2f085e500ea004c159877308d21e7c95e40d580ea004c31886ff169217cc2af40c780a221e40548348818b1794086409780a2053403a801300a2278c2f2809f012e0314214906926be2c2204bc0510622025a062c09f0416166c03781870f5e20fc3d888350f56203485d8031038600a411b80ef00a2063c03a8631018a031c30481a308523cac834902b01aa085c2748043078a3d9c14783170c960a2c7f084070b1d035602890690b3617942e38c6303da417c44384c105bd031e04f820b0b3601bc0c387b1106a00c402886310abe15a433c8097885241a2014c06f013e03c4028820b0c6200a42cd809720123b148078b550e0e00c40c383110abe1ec42b4877c812f01d400980510052278c04f80c7012e3b947188eeb0e0e0c245914097805203bc2f2885700de027c078805100620c1404b80d50a3e4d7c83440d580a20f8c03a801313c617842ed820b0c62157c2f985890cae1dcc595845f1239025e04f86310416063c028806f00520c142cd81870f6220d4062812b0f661e4c06380750026278c07785e10bb6025c54680d920be418c38389b8818b00c406240c78052166c0c780ef00de027c07880510bc2176c1058631092212ec0388031030e0c143d88835012e03166ef81611bb1025e0c387af107e1ec43ee88350f661e4c182803102562a3406b80090772001406a8139018e03140a5879d012e182429281a302bd025e2af85690be619e49b886e480e301440a64029831e08542f280ef10ae01bc04f80510bc2176c1058075002618c407f86ff0ed630140118349024a19446958263012e17cc01480710abe12442568d851d8a3b8c75b8fdf02560d44177890d02020c5c3c740ff80a204b424880ff0b3205362148ee481ff17842f284ed013e01440c7820b036610a47728dd920be0c1409580fe81df01bc04f80f100a2063c2f085e5041618c47d48ea51f5a36ac077859903ae1eac4068151031a13b40a68fa7092e3e120c6c09f01e203bc7d68ea500de014410580750c621bfc01183490abe196c2fb8f46829b3ea407884ed029a21e444e8fa7034e3dea0a8cea50b3203c407781d70f6220d47d7815102c31c1c43885690abd053675280f109da21e444e8193186d01be04f80f100a2063c2f085e5041601d413a80010d5e02947d48ea51f5a36ac0aa806f0b3205349e58f85060a04ac60584970f663e9c3c984ed24f200120a6cfa911ba20e204fc075013e053413a80010d5e389401d90dc813f014403a8e011dd246dc04f803b12b6127c0c6414d80a2063c2f085e50bb601d4009814d0ee6127c0b0807b042a060c2cd819b1f5a419c6ee906f1e5e215c10887b1106a256c817881120c212bc07181cc8337082c03a86310076256c0f28fa91b56066c01684230abe4b647d241e58b36082c03a80130c62215c0c68c51175600b40eb87b10f5e20d441f81a30be617d42c4905720ba195c15741a38abe4fb4339418da17e0a349974161829a1dcc2f288871c49053604f8e63013e01442148e5e813f063c2f28075002601ec10a84e300ca256c58a814d239d01460c681a31dd2254402881e50bb6027c92185e5110e) (q (ReplayFast.packedGroup 6 0x31bc0b1814c81d3008c041881d019a010c0df813700d6153c44586dd01d902a60118083103a03340218091037e04dc05483e311162252054c023010620740668043012206fc09b806d00ea332c2958417027e2f4c07387a50442419400081ac810704dc00d856101d2020c05481bf00d601b40668e8506fe092c3bc80eb06f2332c216854f06ce1dc44ae818e81d703a409b806d019a006c2b0806b049606fc041808501ce0dfc2808141015201d437b814711aa16c429a8afd050621bc07593911cb24094535894a81d7006c03a909d12962682074c083026e01b49374083815204dc00d8561037e01ac06680e9010614d4742854f01a62b544464083819a02a40df801b026e01b403a83990766029c04186fd01c60ac42ca40e385d6038a074c0cd015204dc00d856100d6010c075877101da0ecc07440ed819a0dfc26f40eb819a010c0548137003615840df806b00da01d49488ccb0f8603a42958e8506fe2b541c08395041e165417587f681d301d41cc8315213a429a054c137003615840df806b00da008c3b6844501d60eb4690838d174e02a420f8b1f0a6627b498d80cd10361bf41bd85a30de2008c09b801b0ac201b428780e91a9615fc32c886f063a1cec20d894e81d70e3409b806b00da1644011876d088a006c28787b501da03ac32a86810d7e0412076c7b5026e01ac036859100461db422280ed020a0ba435f4105862a040c12c839281db06fc066883c81d701ac03685910eda111400d850b270603ac0fc87d081d70ba4613810481cf1a540668ad48083066c019c0e700324f341058b730066369c07683fd1f0900ce0738019279a001410585b904122dcc000828f020600cc02080eb1b0205a40c387af08b21f2c22d82c681d7171c1fb83fd201e3b1480192b1062205a40c390070f561ec440681ec8083000408180410ab212f40758ecf1d8a089c3f8880d10f64ac476440eb81d60f5408180330b8e05a44798187201e1eac3d88311101a4ac40f690068083495c58c804081d703ac6c040ed94de19ea020c001068e36fc762900302d20102075c8f31b7d039e00c819b279a16e4015820901ce00140818d7701da03ac17d811716aa1244081817700e2236c23390a6822f06ac05f92f881cf16e407f80190b72082408b80e7037601f208bc09b0922045a073c0b30ef218d2015c02b0336064c09490c1023e039c31a8afe823f014c0d1802b2182064c0e589bb022f27bc081402b822e00ac02985b9040e049c8de85ef240e1382015d0c100a6064c0d1819b022e16e4103811f065e072c3648be3237a124413a810302521ac49df896f0055045e08b81dd0252069c0d781f1160e2bac34c83230fae214400285c7160a1a6435e41af800a082c364819b034643040c981030252014c0cb819d0b72072c3ca8317023e0cbc5f186b71b4e3ddc75082d11f25069e00286c9025206940cb84d901a224e2015cda71eee3a847c9802b1125068e364812914f216e49218129218200047c38da707ee2bea0c9c0dd12aa12dc0e580dd00a600ec0138087218228ea0b9cea11f0a253c429412982e608e40028053218206940cb819d0b72072c0c9832f15aa0b941708861025215c40d1825b22aa2f8c2f384d72135068e0298197034a064c56a832f025243042dc8197034a2b54172865d0ae229cc09685d709aa106c4aa8a6e832743040cd82fb01ba064a0cdc5b901fd064e0c982fa82e743040cd85b90346014c103832f237a06940b982fa833716e40cd81a38b72014c103811f12aa16e40298207065e46f486082fb0346188c55541a38b72072c201886c82e716848c285a102e5066e0298207065e047c86084b90327359c7e941738dea19fc01082a882cf059c0b981aa806700cc01892a4831f453c1ae9131147506362bb856f0259060636f800506c105d69f0897282d725141b941618a863f020a8c459088e2c2a074c137019e033403580e915aa077c34a8be30f320544197850e82bf004c58782d31a55056e03a8e4882a349845da881a829b2c5c2238b20829728d41b04139860e095a096c5ed000a179a095d257145504362ac823c820b1afc18a41039c82109c72541018b6e03fe3718005099903f63478a6700f209f207bc66f04f903be00080ef00ea2a74077807506ee04dc000845d0db62a6a078c001154103be0c08ef281c724fc3fb407b80f605bc47d407b9b02327c6b4407180e201ec4b240d781fa0ff442540b78c7e00a60028353000a04dc19f82150b7201d400980290d8e02dc01485df067e001409b821501ee038c1e3402981e203dc014833f000a04dc10a85b90c46187442f89cf02d60a32014c5df01ae001409b833f042a16e403a8013032e06f407780f104aa03dc311861d1bd63a545f09371001a005c32a82db005226a461a40f78ede354c66940f1800a0d02077c005026e0cfc10a85b900ea004c36380ef016f080c33486cd016e175c453924a81df0cfc0cb825501c7001409b833f042a038c2ac8a3d25f600046d640e38ede0014071865905b6188474a848481c7177c3b785b9000a01d40098be117f2334c37986010c2e10e206bc0d7000a0d4a06bc0d7067e00141a08607179e1a8c06cc03b0511035e19f8005026e085403a810700c9035653a834081a706ec8fb813f1d09031600286430b0a0fca04fc0050c7d) (ReplayFast.packedGroup 6 0x1adc33580d6812312e40bd813f02fa059404d80d30122174c40181230779039e0bd813f0292060c07384d500ca02442e9876081cf060c0bd813f02ca05c401d920f029e039c1ed80910ba606ac01780b31afa0ef20a7cb11029300ec8f8814f09ae0d7401d84d3241e135c04d817102ca05ec09f8c2f035602540be881503be10349f18237275e05220a7c09502f604fc0a784d5078639fc1ae414f813615ac0b8816502f604fc61781ab012a00ec90784e30dbe053c0ba840d136505d61ab8241073a0a745c4414989c6153c3a184df241e060c1ae836114122e940f8814908662c9417b86b682e705940b88739035626ec091835c82d305c40be86dd0a9e24ea0b1c9a505860bfc1164027804e07cc3f740c780ea031a0acc00d02b10586002836882af116c58c40e7832e039a003c007026d00d61998034805b00b4333414d803e10020a4c39f0e25051e4028232823b0cfc0e240e98ed21422073c1a509fd022e56d808a81b70bc41848dfa818709f437282ef05f5029e3778621246243ec205801316921c5431f409d82ea244c519408d813a041c0b887be80fb0dbc18d893a808b4a8c01ec03d0126010a01ec00300ea0a6c09b8003067e006c2b0803700d6009c06780cd00ea13e489e8459003900c601b80870d3e029c00d80cd00d6033c0038561047e009c133803106ce42fc0a3878b024210ea018c6e100622dd41544031806215dc2bf843d11920232018c027082612cc18d8c330b79000e09b8037007a021c34f80a7019a01ac067827500fa08d44a68007028e0a3401887fb000500c604380a70ef22f8c2be8583082a104c961873309ea13cc0d584cf063602bc00a86d727460ec2003c0cf039e039a001c03d0d3e021c09b8037014e09d403e8235129a006c03a820b028e000c0ab8007008a38547a98f411e9a00c40c3863306b61eac28381611e9101160228f15084e3c42022c157018601147bf84271ef5030e71684271c4901162d580870386061c3d5880d008a3ef41e4864d0f5217cc20a84e5158a126c7d64045830e1eac2d581c30bee109c7d383c924a1001e0ab81c311523f1c7a88f131efa3eec71592950bee19343d583c5101a3ec49be80e8800700dc01e8087014e1a7c09b827500fa08d44a68147003601d4061820b027a116400180071fe638e478d8f590b32061c1488b58800f11641fd8f1902c63d5a001c03d0d3e04dc01b8087014e09d403e8235129a04f422c801b00ea030c10581c300b605240a6859307ea0fec0b18f290792036c32680030526383401882f9030e1eac3e682d505ae094412981c90f52047402285a70fb60c8a001c2c70f8e1f2400387ad03ae061c0018e1082c70a44570414d810e253409e8459029a421479c8e710b320a4417c8eb8829b021c4a6813d029a21dc1f7842707a21eac83c8161901a03a20a6c13d08b2398401882f903a61ebc3e582c705223cb20a4c03d0d3e04dc01b8087014e09d403e8235129a051c00d81491ee6109c7b44149807a1a7c09b8037010e029c13a807d046a253409e84590186082c1fd8e190b2619dc0c34147851625e2074d2ad158a12f42728d7b258101f6067806b019a006c0618087041600dc2b0823f004e039c133877900fa040c2a481870f5e1f2c07488b708b215642e193e308620b1c871828f06a903a60818549030e1ebc3e582c90c72402c4e888f280fb082c52f8dcd02e500f6951803d0036233c83f841920d500f6074803d07f60fd4824841d20a100f609b85c701d24a8c0678147046a01ac06680370ace1c0401e81270f32280a01ec1372546171c07480cf028e159c01b807d176e00f4264881a807b4e4c79d80cf0b26171c10582750126099c07392bd1c12165c3d6877b07f600f47d2841d1f5900f62d285c7041623c401e407d826e4a8c2e380e9019e00dc96385bb00fa0fec0678147006e033c03580cd0126224438085670992130495e8801258e18943a685a30a96198444b9316828f01ac45b823f0ace4f8c5db90bd0e2e1842074d2a31a3e04dc0748147019e01ac0668075041618e43548419118e2f8c39c8ad5050a08d47978e1b0b561e420a3c0e9026e051c11a9018828f04dc03580cd04163edc31c813d051e27a482d8f37052a41c2074c075026e00dc20e8285084e10a4887823520ae1aa409e914101d21a9c8144141901e1bec20a41398aea04e452b8eb082530cac14e81aa823f0d8436f8ac2822f1a8c2f18752802308dc01786d501520d74573801124fd0416002807681db1c140b040eba37a37ac31d40e98716052430240e38d4611ea05dc0bb12fe106c071884703ba176403a8001153a26c454f40bb8bb202ec000821e8177106c8d680750002135c05d838707d1038e20d80ef0f9e000454440a98b4204b2042cdad16c5020e3078c2d263901c603c810300e226aa03ec78d014d010e0218a1080db118c54e4043826e01b4021807d010606e40df84d7010901f603e8043010606fc09b806d06ba4e8440d4085814e2cdc40d407d80860ba41d9839909a604dc035801b00da01d4053807d010a27842ca80e28087020c0df813700d601b401180cd008614d426c854f06ba1d045de824a808702440668023037e04dc03680e919961f0c29584170ab604fc0218bd3167a13bc40f404381d2008c6658083103a033402180750152)))) (q (q (ReplayFast.packedGroup 6 0x47bc43c403392760604019403f81fe1b4c0118ae6806703fc2dc8054805737142138dbe803b16e4096800d801a08dc00e85df06c100769a1800d807e15bc00e8041006600ac00e8275001a11fa019c00d027900ae00e802b007e00cc2b885b90fca01248bc83390412013c06d4049a63200fa020c28b22aa2e5200ec00d147a178c00e403f806600fc11b856f051a32440f885e3018200343028acf134d00fe019800d018200fc9c1856f02961bbc30280d4807f15bc019828d192200fc1e5800d0082283c0a74041867228f4015403f801a00cc398857118fa2bea019cdd3074e16e4378856f12a64e0c1218a6d0bde00fc03e400f8d46457a006c0ad001a08dc007804103e20f9c12f827b0bc6015c0e580c10092453c1458be30e5e46640194049815a003411b800f008207c49f190bd07ce097c13d85710092023c405841f127101261f3828b12050106007805727c615640068237047216e405681cb01824b44871803f074e442402081170bc60c3c26b8e0309aa10dc3128b01127215740bc8229001605bc31a4041874e438c88486ad015a20240c690390fca01045379065009224e42698afe809310240444041802a09841f1810f097602ac114403f846e156496890e300ae072c024828d031a3244079824302862f8c01d83031271003e0068237047202b40e582dd01ae003c01f81f7008201241e58d6b051a06341868c91048605345f18938808300fc006823901ae0b7411b859b0396030437f83a703de01040cc81a502ae1ac41878255221202040268307062204fc081803b0b01013606b820b04ea07543d88835233201cc2b14041874e00fc006823703de003c11c8dad01ae02b416e859b039603040208809027e1adc71b80d08083082c13a86ff0d620c3c020830706224664081404183aa1adc3d880d1106a06fc3dd8562807f003c00682391b5a02b411b85b904120064029803f074e0b8429186b71d6a06fc044403f80920f2c397828d031a324412189c6801f02b4006823703e2495c01f8809001e4e0c3978903017207c411b80c1008211c2007c0ad007e20240068dd3047208dc060813f009a003c09180a105160aa2050c0b30141048e92b80b981322452026c00d015a08e411b803f1012374c09f925703e607c40e580c1188601045f18914808346648a78032807f00346e981f10472035c16e82370416072c13a86ff0d6217f42f186c7007e008432381a10a460c1c91e804105c100360568035015a17bc3b480c1001a156430c9203081a015c74a8823009a135c63581270382335c14c404d8e5e17bc3b480c10099003605685ef0ed217ac2dc81cb19ae1b1c0a2800d0032056c9c18953024602e4378882d0bf1056e0a28053003202b42f786c719ae17ac64c83a705ce09542fc9257029f0d045ca4145815a326466b91bd02460e9c09f92571b5a25bc36d836e827f035c16e8523060e0c443f28102824702b406093831ad62f2422c8b50815b02b400285b9027e053c90281450902457c8de8123003229b41738c5b0575051600280ad0b7204fc90291bd00ea004c2ef80691aa104fe03a8013027e02a430e8144829f001407780ad0ed6053c320415789c24c7c26f414f800a327474a8dac805300a401541499bd232ea056c00500ea008c0c080ac80ab015410a414580ea004c6018748827f250405440ad815a0852092c5790afe15c413c848081ab448406a411b824a0ec2086c1f50f89016e0ad8a06809b135426b884880931da42fe83cc808f447c592404587da043201ac869008a006c01b86c90c6e427c05081bd043625f43ac8049009a011c01a8145051a2e14190854f0e861dc40ab847b11ce0a12022c01b127500e634e8660802f003400b81fd08f5000e812803918ba15ac02d80350b2a1e8402280030dae18fc5f386b724ae4be202dc03912fa3172022c77718b900e662e8043013601143d040279d0e137a001cc5d0f4200e4001813f0175000e62e803924ae18fc01388a50e8a1e8419f821b179a000a013cc5d213e2ca401c8711026e00dc01340398c7e317409b8149121e2ca40098015067e016c70b878706ba00e463d814f0d6620743ae896d1c3a00dc099811b01720f5c0da8926829f31743d08023008900e635b8c5d16521e84331866d0cd60c3411486b30b2a0e9c01c8e090926442413084ba8293317409b801506361e8400083e9027f0cfc08ac09b0005039e002920302c103960008a9680732ca401c40db82ce31da061c2fb01860c1c06d40d5956e40ec20c902e80bf0354011805f0a3e294a02fca4714a614645268a5301ca136407384d314a225d452488f7036a1d74518866b0266017c52140e789b20d4a072c0751486116452740d59396029c2928a52814f035452685031896272c2908a4712ea140c4e585210a22029c26c8a4309a6292447b805f149e06c452884a70ec60d4c86b40a79496291c47b8a43089e029c52240d58a36272a069c6d301fe2b9c2da85b3024902be42a816c812b03541a94091a20246f2037c06f01ce137c048817102fa1b742a7409180de039c26d406f82e205ec0be91f7027e05940488065012a1d7c08380af01a601bc75340d38122039c0b484e0815f12e4072817102f605f48fb813f02ca024403280950ebe0f0c083803b09b22e7c0b9806f170e02bc08a8e170d66) (ReplayFast.packedGroup 6 0xdc00d8075048e275c02984091d6a21fc019879904aa2a0c24580d920c9007601e81bf0036091c068801d0ee21b1c0d480011a3d00760df803d0036014c01b809901a2072c5f98265003a1d0c06586ad004e4a4200ec1bf007a006c02980d1006e072c04c8bf3048e00cc204809b029a007403a83b1120e0544582403d806e06fc00d8693094a011201bc037007a011600d840900ea076201ec01b047900de00d85be805f00bc6e8400f801e17e2017c4271b91009601e863f000a008c03a8025005e34ac09b80ad001a14cc64785290ed648140758215072e259c24f872b20ca2f7c244402f872e1dac88080c7004601d46478a6d0c7e02b40178615006d00be3b58025004618fc05680c714da1c7403a8d2b000a46f432d802f178a01143c1818506de001403a80130c420492022c78300ea34ac6478005002606445a09131042a00dc258402f80ea323c95d8037005e1874320402f80ea34ac00291bd0f06323c009802f0322021c20984b1042900de2b882e7001a1d6a017c0750a7a34ac00291bd0f060614017815f006e0854258836e805f2e8c32b4025804a1cbc8b980330c8500960128005005e1dac062864314d2188442b8046804b01d40098025008a43ec2c68360808b0094019802f06c1009609b8075004634ac05282150ed6014438d80450049014603a801321f64d8c2c6801c808b00cc709402f8b3a4d8c9d1400b801600041d7400b8036011400581bf10fe0302005c0750086002c2f7804500362ae483980ab005e006c6114045808601d400585ef0002006c6d6809300660cec0288045081207dc871808f14de0222005c0430002006c03a86a30016177463f80550126026460d8713011e038c01981bf02f2022202ac00b00861774000801b1836002c351801b00ea065c0cc81bf244e2ae483986f91845002e021801b00aa00cc03a8c9900b606fc6e784d909ae116454e8a4f1702019c27c8837066a1f4c642800a80b7010c00d805500ea17ac3518ab908b2115c02d907300ce270c0318149224201ac37c860280d71b6403a8319222a48e202ac6a3008601d4049809b0132038c3898c5f0b4211644fb801b00ea136426b848b15ee2e042ac807280870004018d1a90037010c000801b067e0454035401b808604dc19980cd019e026c000801b00aa15847528be30ef200c46b1406b9d5e109c752405784b620f2025d045084e40b2020c075020a18fa01ec0330c7d00be123818d24a5005645d883307fe2872003c0030019000600080bb0e2201d4049809900fe1f148aa90bd24ae10ec02b825f17a612cc3de8cc48003001c006800100ea2a7420d8041005e001c0068075002a16dc60481bf03c60004036402f802a003401e8007009603bc12093e3016a1be40008075153a2ce447883ff048e03bc1208265005e08bc0c18909174e0872025c007000201d454e841b001a010618d844d01c900f600a826513ae000403a8007153a03bc00681bb004621ac06880f10432182c9f18ae8802b010c003c07500fe001c20489f6800f024c006845900ea22e42e9809b007a001c00d8b05002a08741fd88aa802b033c03f80b500ea01dc0068459149e024c34a8779000e006c035809b051602841d88041100e25743a2874d002a2fec4b8871703a2012a020c09b012601d403b800d08b2293c03f8007019e0a2c05083b1016a1a543bc804100d600c435080d3002a2fec0e8897081a7024c00380b5013210fc069819d09660cf42ff84ea81a702d421f809b0762033c3bc87bd08a20484130811b2582312c25d83e081431a5405a8db314320504403407f80ea29dc006407780ea0034105813708ae110c22c91c708122de2006c00d00ea27dc006813d0176026c03a86db003600f496f8b6a801b01fc04f813d023e01fc04f85a900fe04f404f80ef01aa01dc0068b6e80ef034c03f809f01aa09ac03b8001014200cc2718491124a290c5b6899b00ba371c6c08dbf0cd6076a050c07f013e028206ac07f277e04f2069c13d240e01fa006c6230c864614019800c80ff036c597807f16da2dac4928c61027a2bec0698b6f031611545a6921d16c1034e06d807f13362bec5678c61027a008c06b80d313d501fe06d8b2f058204f407981dd01ee2d3403f833f15f6266c16680d5063e2dbc80a87d90fc60dac124915506e501fe07b8b4d01b62cbc492899b023203fc4f58afb068601fa07fc02316de03fc5b484d916c6036c07980f7169a147c0de877113362cbc57d901506860a8c16680f90e6e3f3c0bf810281ff0bb449240f7827a318490e837281e704f43e2837281b70b0409e8bcb06e5035e59683a70de206540cf822b23c629cc39440d58046027c630813d1ba60cfc4f5899b01a724945a6807f02322cba03fc0f5071e01fa060c07508b22a7205cc6c7009502ce4e580f5146102ae31687ce814311f4521408f8076238a040c9af24060d1203ec8f71242290a02ac09b0079014e132912910c1013e07c80f6809b0adc03a8910809329bca048138808300ec322403f93960ad44764033806600fc36980750bde006c008c9d7002100fe01980750da603fc2d9857d031a15e42ea810109fa2b9c62584e112da14da019c0d3007e03fc2d9857d0da606342bc85d5020200cc42685b9006a17bc052828d047a05ac2be85790b420434477812b12f2)) (q (ReplayFast.packedGroup 6 0x127c020833b02c50046004800b056a0ae45278017000e00045188481234e0014181400b80aa002c04980110026005e056800c8023024c00580070022010405b8031006600340318dc71b8a1c240174011826e024c005821500ce46f2005c0550126010466c4009808e289c004829700da060402085be8013289c0008009194202c40058011009a0d3c015401180c20032005c06d0302002631f806c800f013400080ef000e004401183a5002e0ad40608053004e062c01b8019000e005c03680ef0022000415a8027004603041d280530dce0eec04c80650016186c0048044802f03bc0088007074a005a00cc3610c5d005e011804700020d8455f80b101822b34032866b0eba062c02e81b5158e04cc317808a802301b4012800700220ad44ec800700220ad40008ae3000e00441c5800101820d8400d808b0d2e005c00c885880370ad400d8ac70cd60d3c871801905961f5442c86bb044a0c4a00dc34f0d32006442c930080331e6c15a82f51315005e1a79300802303bc00c8011074e004a008c031000201b400c8027001a0044310849f002e115c00d4017815a190a008c00d000e173c000887d002e04c43cd88590d7619b4036836f0762004404440198002009c0038065002e03d43ae866b000e0d3c00685cf00c604d200bc03f0091002e3ae8697015e0932003c06d000e272c011800114a2294c335835312ea0e2c0058565012d002e24f805508922912003c00700da05540008a51071603bc00580970eca04dc4ba835302ba03d40978a530206140c86780510429002e0008a5100da002c0088a530eba19ac0aa8975018a0d4c07a8d2f09a62922008c06b266d002e036815500022944077809b0cda03ec00583a7147e04ec053809b017212a41c2881909ce071a005c00101f9001e1b080018e1601b407780070e1601fc00081370dae1b7c1ac80170022002c12e8297028e07f40524017810e01fc01180bb111201bc027400b8e161364724400780021b2c36f870b000e272c03f800b00761c0c03c810b0a1a0d6405a84d90022037c02d812880171c2c043870b149e000436f8c8c800f00041ac870b00fe000436f8297026e074436e86d701de051c0ff8079096e0044055825b003100060038001001619fc34380210fcd002e00580010e16021c03f888901f2005c081803b241e01e43038111004603741c882550c32264200bc70b00fe021c0058007069a0d0435180171c7a29343b884d707d5002e003800101de002c3f3829f003e044c867401f800e000436186cf03121f9c313870b00fe021c03b888901f200a400f400b81de0004385808700fe002c39f8095023a216c0d2865500ae0a92005c029026e00d2003c13700521d3400382ab034a002c04a8035845a0032005c70b0052001c3e2874d0556067c0cc829710ca2af2003c029001623ac003401f826e020a005c01f001600a43a0877525da001a00fc0290e1603bc8aa80bf04ba13bc23e8a4f00be03b200cc0a10762012a005c0290e9a1d2c000870b00460dd4341868518a6433c043807f13de18ac39f8102800300a460c80ef00020a9c155825b034a29d4385807f01de0a2c5484001801603bc0148c190d46005c00f870b00fe04dc23e8000801700a460c882f0c3200d401d800b00322d7c15487430ee201d405e4019806a002c077829d0119002e0778029105e306401a803b00160064385807f217200e463e83b1233203a2025c2310095002e75f825b18ee2fc400580e1071100d6014882f01de00d475f870b010e0d0423e80b3020500d6385807f0186006617082e300320e82014c13700521f1438585bf03b10006000807a805300cc0778059006a00ec089850d18ee16e401493cd011e024201ac70b00b201fc061803500e5016602c828b01dd016638580ef00fe016458a828d0dea31f41818fd315221a7401d801711c5024635180a280e74554385800d07ce229426b870b09b22224245807281070fc4006406580620ad44c5404b949e18e40254029854a0aa410087510511007e01d8bf5003e0a22002c181000a1ad410a80650d8e1b64014808322021364073836e805300ec2dc800502e2059401483370f32204c1444083800a43fc04840658106001435a82150b7200ec0328107271a1fe463b80dd0576081a041c0050d6a08542dc818d09be138c3b98bcf00f2181c6948207082a020a03ecdb1084e36aa000c00100f902060008080807f000401f409d8002027202cc00100b1025e0008096818b00040d840c180020fe2005c00b1a4101a600080688177000439e40658002019205cc001065902d60058bba8157002c6a740a580160422045c0010115028600081e6813700040a94099800224aa049c00110c5022600088cc810f00044bd407f800225ba03bc00b058901d60058c0e80db0004578406b801615ea033c0011a55016e00081c080ab000447b40538002248a024c00111d1011e000890a808b000449340438002249201ec001125d00de000891e806300044704027800224c200dc00112bd004e000893280230f9c003400b8026000600080270016010a000c00b000201d40188b6a8017002c00d80750022335a013d0e700361024210401d80921fd2005ca11003600f40df8053001600f400d81bf22521dc400e874b0d4602e200ec01d037e000426b84d9007a) (q (ReplayFast.packedGroup 3 0xc51e800a8013001c3b7809f23ba01a49df80ea800f001c31f82150b7202a400e807d013e0272003c09f06a600ac10a809f000e188c659863f00660a3c3189185001a162c00492cf044600b43d787cb01920b1a004c0ef000e0f9c145825b013a00247e940138c4229bc28e401188c2010a005c22d00e100261818a9100760564471400780020d8400a800900160ad400382b9149e00440128a53001a020400986aa802b002400582b50572010452740138012002c15a80070572293c0088013004a294c00680010102085457489a504061c3434584b50029004e003800900160ad415c8a4f146200340088465012e) (ReplayFast.packedGroup 2 0x2116400840018002116c001400180022daa001c03d0003027c09b863f0302001c3b786410006001c31f80050066027c00080128007001c26b84d9013e00043b782150ab2002488080eb21fe000c019800f091641940424003813e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34063 : (runProg 6 (evenMask 217) (s34063,get4 s34063 0) p34063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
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
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h40 h70 h76 h82 h88 h90 h96 h98 h100 h102 h104 h108 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34063 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,Z7642,(R u1 Z3 1)⟩,⟨Z964,(R Z5153 u100 100),Z964,Z964⟩,⟨(R u40 Z1837 40),Z5870,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2744 113),(R (R Z7043 u82 82) u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4066 u76 76) u90 90),(R Z7838 u118 118),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1085,(R Z5335 u90 90),Z1085,Z1085⟩,⟨Z2116,(R Z6218 u82 82),Z2116,Z2116⟩,⟨Z2997,(R Z7176 u82 82),Z2997,Z2997⟩⟩,⟨⟨Z483,(R Z4789 u100 100),Z483,Z483⟩,⟨Z1300,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1300,Z1300⟩,⟨Z2347,Z6519,Z2347,Z2347⟩,⟨Z3182,(R Z7287 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u70 Z717 70),(R (R Z4942 u76 76) u100 100),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1494,(R (R Z5735 u32 32) u96 96),Z1494,Z1494⟩,⟨(R u113 Z2535 113),(R Z6752 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3347,(R Z7500 u88 88),Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3737,Z7684,(R u65 Z29 65)⟩,⟨Z981,(R Z5208 u90 90),Z981,Z981⟩,⟨(R u38 Z1930 38),Z5967,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2840 127),(R Z7083 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),Z4450,(R (R u70 Z295 70) u102 102),(R (R u70 Z295 70) u102 102)⟩,⟨Z1171,(R (R Z5372 u32 32) u96 96),Z1171,Z1171⟩,⟨Z2154,Z6302,Z2154,Z2154⟩,⟨(R u127 Z3050 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4836,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1364,(R Z5569 u90 90),Z1364,Z1364⟩,⟨(R u38 Z2366 38),(R (R Z6563 u98 98) u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3216,Z7340,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1522 u32 32),(R Z5765 u100 100),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u113 Z2569 113),(R Z6783 u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3454,(R Z7521 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R Z7728 u118 118),(R u1 Z92 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5254,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2029,(R Z6023 u118 118),Z2029,Z2029⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R Z7108 u98 98),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z349,(R (R Z4552 u32 32) u96 96),Z349,Z349⟩,⟨Z1201,(R Z5424 u90 90),Z1201,Z1201⟩,⟨(R u108 Z2217 108),(R Z6386 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3099,(R Z7226 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z645 79),Z4877,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1396,Z5634,Z1396,Z1396⟩,⟨(R Z2399 u102 102),(R Z6622 u118 118),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3248 127),(R Z7398 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5050 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5786 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),Z6820,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3525,(R Z7561 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z160,Z3874,(R (R Z7757 u98 98) u118 118),Z160⟩,⟨Z1057,Z5285,Z1057,Z1057⟩,⟨(R u40 (R u38 Z2046 38) 40),Z6154,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z2961,(R Z7134 u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1282 u90 90),(R (R Z5461 u32 32) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6446,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3119,(R (R Z7249 u82 82) u98 98),Z3119,Z3119⟩⟩,⟨⟨(R Z696 u6 6),(R Z4905 u76 76),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z5709 u32 32) u96 96) u100 100),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2509 49),(R Z6703 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3267 63),(R Z7432 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z925,(R Z5111 u90 90),Z925,Z925⟩,⟨Z1808,Z5840,Z1808,Z1808⟩,⟨Z2686,Z6852,Z2686,Z2686⟩,⟨Z3589,(R Z7593 u98 98),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R Z7648 u98 98),(R u1 Z9 1)⟩,⟨Z969,Z5174,Z969,Z969⟩,⟨Z1897,Z5895,Z1897,Z1897⟩,⟨(R u38 Z2761 38),(R (R Z7051 u82 82) u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4210 u32 32) u96 96),Z7850,(R u65 Z232 65)⟩,⟨Z1094,(R (R Z5341 u32 32) u96 96),Z1094,Z1094⟩,⟨Z2131,(R Z6230 u82 82),Z2131,Z2131⟩,⟨Z3008,(R Z7185 u82 82),Z3008,Z3008⟩⟩,⟨⟨Z503,Z4796,Z503,Z503⟩,⟨Z1304,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1304,Z1304⟩,⟨Z2352,(R Z6534 u98 98),Z2352,Z2352⟩,⟨Z3195,(R Z7291 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z730 15),(R Z4950 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1499,(R (R Z5740 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u113 Z2540 113),(R Z6760 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,(R Z7504 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3759,(R Z7689 u98 98),Z35⟩,⟨Z985,(R Z5212 u100 100),Z985,Z985⟩,⟨(R u40 (R u38 Z1938 38) 40),Z5978,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u127 Z2849 127),(R Z7091 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R u70 Z299 70) u102 102),(R (R (R Z4516 u32 32) u96 96) u100 100),(R (R u70 Z299 70) u102 102),(R (R u70 Z299 70) u102 102)⟩,⟨(R Z1179 u88 88),(R Z5380 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2162 u44 44),Z6326,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3061 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4852 u32 32) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1371,(R Z5581 u90 90),Z1371,Z1371⟩,⟨Z2377,Z6570,Z2377,Z2377⟩,⟨(R Z3225 u118 118),(R Z7356 u98 98),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5013 u76 76) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1536,(R Z5770 u100 100),Z1536,Z1536⟩,⟨(R u49 Z2597 49),(R Z6795 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,(R (R Z7527 u88 88) u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3847,(R Z7733 u98 98),(R u65 Z116 65)⟩,⟨Z1023,(R (R Z5262 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u40 (R u38 Z2034 38) 40),Z6110,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u49 Z2920 49),Z7115,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u40 Z372 40),Z4634,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R Z1208 u32 32),Z5436,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u108 Z2224 108),(R (R Z6395 u88 88) u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3106,(R Z7232 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z656 79),Z4885,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1403,Z5649,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6658,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3252 127),(R Z7402 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5058,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5820,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2664,(R Z6829 u98 98),Z2664,Z2664⟩,⟨Z3546,(R (R Z7566 u88 88) u118 118),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z165,Z3879,(R Z7765 u98 98),Z165⟩,⟨Z1069,Z5297,Z1069,Z1069⟩,⟨(R u40 Z2050 40),(R Z6163 u118 118),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2977,Z7144,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z449 65),Z4753,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1287,Z5499,Z1287,Z1287⟩,⟨Z2319,Z6458,Z2319,Z2319⟩,⟨(R u63 Z3140 63),(R (R (R Z7255 u82 82) u98 98) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z704,(R Z4917 u76 76),Z704,Z704⟩,⟨Z1465,(R (R (R Z5713 u32 32) u96 96) u100 100),Z1465,Z1465⟩,⟨(R u49 Z2518 49),(R Z6731 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3291 127),(R Z7450 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z938,(R (R Z5127 u32 32) u96 96),Z938,Z938⟩,⟨(R Z1814 u100 100),Z5851,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2695,(R Z6861 u118 118),Z2695,Z2695⟩,⟨Z3602,Z7601,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3703,Z7657,(R u65 Z21 65)⟩,⟨Z973,Z5180,Z973,Z973⟩,⟨(R Z1919 u102 102),Z5911,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u38 Z2773 38),(R Z7066 u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u70 Z275 70),(R (R Z4328 u32 32) u96 96),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1130,(R (R Z5352 u32 32) u96 96),Z1130,Z1130⟩,⟨Z2136,(R Z6254 u98 98),Z2136,Z2136⟩,⟨(R Z3015 u90 90),(R Z7191 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z4815 u32 32) u90 90) u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1308,(R (R Z5547 u90 90) u100 100),Z1308,Z1308⟩,⟨(R u38 Z2357 38),(R Z6540 u98 98),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3200,(R (R Z7310 u88 88) u98 98),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4974 u76 76) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1507,(R (R Z5748 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u49 Z2544 49),(R Z6765 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,(R (R Z7510 u88 88) u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R Z7696 u98 98),(R u1 Z43 1)⟩,⟨Z989,(R (R (R Z5224 u32 32) u90 90) u96 96),Z989,Z989⟩,⟨Z2015,Z5994,Z2015,Z2015⟩,⟨Z2859,Z7095,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4534 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1185,Z5394,Z1185,Z1185⟩,⟨Z2168,Z6346,Z2168,Z2168⟩,⟨Z3071,(R (R Z7214 u82 82) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4857 u32 32) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1382,(R (R Z5600 u32 32) u96 96),Z1382,Z1382⟩,⟨Z2384,Z6591,Z2384,Z2384⟩,⟨(R Z3229 u118 118),(R Z7361 u98 98),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5018 u76 76) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5777 u100 100),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2610 49),(R (R Z6804 u88 88) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3493,(R Z7536 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R (R Z7739 u98 98) u118 118),(R u65 Z127 65)⟩,⟨Z1037,(R (R Z5266 u32 32) u96 96),Z1037,Z1037⟩,⟨(R u40 Z2038 40),Z6126,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2943 113),Z7124,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4678,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1248,Z5451,Z1248,Z1248⟩,⟨Z2241,(R Z6410 u98 98),Z2241,Z2241⟩,⟨Z3110,(R (R Z7238 u82 82) u98 98),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z660 79),Z4892,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1410,(R (R Z5656 u32 32) u96 96),Z1410,Z1410⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6667 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7408 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z875,Z5070,Z875,Z875⟩,⟨(R u38 Z1723 38),Z5826,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2668,(R Z6837 u118 118),Z2668,Z2668⟩,⟨Z3561,(R Z7576 u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3883,(R Z7774 u118 118),(R (R Z189 u76 76) u100 100)⟩,⟨Z1074,Z5311,Z1074,Z1074⟩,⟨Z2104,(R (R Z6178 u82 82) u88 88),Z2104,Z2104⟩,⟨Z2986,Z7160,Z2986,Z2986⟩⟩,⟨⟨Z459,Z4762,Z459,Z459⟩,⟨Z1292,(R Z5516 u90 90),Z1292,Z1292⟩,⟨Z2330,Z6482,Z2330,Z2330⟩,⟨(R u127 Z3154 127),(R (R Z7263 u82 82) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4922 u76 76),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1478,(R (R Z5725 u32 32) u96 96),Z1478,Z1478⟩,⟨(R u113 Z2527 113),Z6739,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3296 127),(R Z7484 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z948,(R (R Z5143 u32 32) u96 96),Z948,Z948⟩,⟨Z1821,Z5857,Z1821,Z1821⟩,⟨(R Z2699 u100 100),Z6880,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3632,Z7629,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R Z7665 u118 118),(R u65 Z25 65)⟩,⟨Z977,Z5188,Z977,Z977⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5947 u118 118),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u63 Z2815 63),(R Z7072 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u70 Z285 70),(R (R (R Z4379 u32 32) u90 90) u96 96),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1153,(R (R Z5366 u32 32) u96 96),Z1153,Z1153⟩,⟨Z2144,(R Z6287 u118 118),Z2144,Z2144⟩,⟨(R u63 Z3025 63),(R Z7199 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4822 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1343,(R Z5562 u90 90),Z1343,Z1343⟩,⟨(R u38 Z2362 38),(R Z6555 u98 98),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3209,(R Z7322 u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z744 79),(R Z4988 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1517,(R Z5761 u100 100),Z1517,Z1517⟩,⟨(R u49 Z2548 49),Z6771,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3434,(R Z7514 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,Z7708,(R u65 Z63 65)⟩,⟨Z1006,(R Z5232 u90 90),Z1006,Z1006⟩,⟨(R Z2024 u104 104),Z6014,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u40 Z2878 40),Z7104,(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4542 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1192,Z5412,Z1192,Z1192⟩,⟨(R u108 Z2178 108),(R (R Z6362 u88 88) u98 98),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3094 u44 44),(R Z7218 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4863 u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1390,(R (R Z5606 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2393,Z6607,Z2393,Z2393⟩,⟨(R u63 Z3237 63),Z7385,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z5041 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5781 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),Z6815,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3500,(R Z7553 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z139,Z3863,(R Z7745 u98 98),Z139⟩,⟨Z1048,(R Z5273 u100 100),Z1048,Z1048⟩,⟨(R u40 (R u38 Z2042 38) 40),Z6138,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u113 Z2953 113),(R Z7128 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4718,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1273,(R (R Z5457 u32 32) u96 96),Z1273,Z1273⟩,⟨(R u108 Z2280 108),Z6426,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u108 Z3114 108),(R Z7245 u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z692 u6 6),Z4896,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5661 u32 32) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R Z2477 u44 44),(R Z6694 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3263 127),Z7420,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z888,(R (R Z5091 u32 32) u96 96),Z888,Z888⟩,⟨Z1786,Z5832,Z1786,Z1786⟩,⟨Z2678,(R Z6844 u98 98),Z2678,Z2678⟩,⟨Z3574,Z7585,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4010 u100 100),(R Z7794 u118 118),(R (R Z193 u76 76) u100 100)⟩,⟨Z1078,(R (R (R Z5329 u32 32) u90 90) u96 96),Z1078,Z1078⟩,⟨Z2110,(R (R Z6195 u82 82) u98 98),Z2110,Z2110⟩,⟨Z2990,(R Z7170 u118 118),Z2990,Z2990⟩⟩,⟨⟨Z475,Z4776,Z475,Z475⟩,⟨Z1296,(R Z5525 u90 90),Z1296,Z1296⟩,⟨Z2342,(R Z6494 u98 98),Z2342,Z2342⟩,⟨(R u127 Z3165 127),(R (R Z7270 u82 82) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z713,(R Z4933 u76 76),Z713,Z713⟩,⟨Z1482,(R (R Z5729 u32 32) u96 96),Z1482,Z1482⟩,⟨(R u113 Z2531 113),(R Z6748 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R Z7490 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z952,(R (R Z5147 u32 32) u96 96),Z952,Z952⟩,⟨Z1828,Z5864,Z1828,Z1828⟩,⟨(R u49 Z2719 49),(R (R Z7039 u82 82) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3641,(R Z7633 u98 98),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R Z7643 u98 98),(R u1 Z4 1)⟩,⟨Z965,Z5166,Z965,Z965⟩,⟨Z1871,Z5871,Z1871,Z1871⟩,⟨(R u113 Z2745 113),(R Z7044 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4070 u76 76),Z7839,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1087,(R Z5336 u90 90),Z1087,Z1087⟩,⟨Z2121,(R Z6222 u82 82),Z2121,Z2121⟩,⟨Z3002,(R Z7177 u82 82),Z3002,Z3002⟩⟩,⟨⟨Z484,Z4791,Z484,Z484⟩,⟨Z1301,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1301,Z1301⟩,⟨Z2348,(R Z6526 u118 118),Z2348,Z2348⟩,⟨Z3185,(R (R Z7288 u82 82) u118 118),Z3185,Z3185⟩⟩,⟨⟨Z720,(R Z4945 u76 76),Z720,Z720⟩,⟨Z1495,(R (R Z5736 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u113 Z2536 113),(R Z6753 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3351,(R Z7501 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R Z7685 u118 118),(R u65 Z30 65)⟩,⟨Z982,Z5209,Z982,Z982⟩,⟨(R u38 Z1932 38),Z5970,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2841 127),(R Z7084 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),(R (R Z4470 u32 32) u96 96),(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨Z1174,(R Z5375 u100 100),Z1174,Z1174⟩,⟨Z2155,(R Z6310 u98 98),Z2155,Z2155⟩,⟨(R u127 Z3051 127),(R (R Z7204 u82 82) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4838 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1366,(R Z5571 u90 90),Z1366,Z1366⟩,⟨Z2367,(R (R Z6564 u98 98) u118 118),Z2367,Z2367⟩,⟨Z3219,(R Z7341 u118 118),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1526 u32 32),(R Z5767 u100 100),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),Z6790,(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,⟨Z3456,(R (R Z7522 u88 88) u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3817,Z7729,(R u1 Z104 1)⟩,⟨(R Z1020 u82 82),(R (R (R Z5258 u32 32) u96 96) u100 100),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u40 (R u38 Z2031 38) 40),Z6026,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R (R Z2910 u88 88) u104 104),Z7110,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z353,(R Z4558 u100 100),Z353,Z353⟩,⟨(R Z1203 u32 32),(R Z5428 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 Z2218 108),(R Z6390 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3100 108),(R Z7227 u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4879,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1397,Z5643,Z1397,Z1397⟩,⟨(R Z2400 u102 102),(R Z6623 u118 118),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3249 127),(R Z7399 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5051 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5787 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),Z6826,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,(R (R Z7562 u88 88) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z161,Z3875,(R Z7758 u98 98),Z161⟩,⟨Z1059,Z5288,Z1059,Z1059⟩,⟨(R u40 Z2047 40),Z6158,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2965,(R (R Z7135 u98 98) u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),(R Z4744 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1283 u90 90),(R (R Z5462 u32 32) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6450,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u63 Z3126 63),(R (R Z7251 u82 82) u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z697 u6 6),(R (R (R Z4910 u32 32) u76 76) u96 96),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1447,(R (R (R Z5710 u32 32) u96 96) u100 100),Z1447,Z1447⟩,⟨(R u49 Z2511 49),Z6706,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),Z7433,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z926,(R Z5112 u90 90),Z926,Z926⟩,⟨Z1809,Z5843,Z1809,Z1809⟩,⟨Z2688,Z6853,Z2688,Z2688⟩,⟨Z3591,(R Z7594 u98 98),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R Z7649 u98 98),(R u1 Z18 1)⟩,⟨Z970,Z5175,Z970,Z970⟩,⟨Z1911,(R Z5899 u88 88),Z1911,Z1911⟩,⟨(R u38 Z2767 38),(R Z7052 u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4270 u32 32) u96 96),(R Z7851 u118 118),(R u65 Z237 65)⟩,⟨(R u70 Z1110 70),(R Z5342 u100 100),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2133,Z6242,Z2133,Z2133⟩,⟨Z3012,(R (R Z7186 u82 82) u118 118),Z3012,Z3012⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4802 u32 32) u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1305,(R (R Z5543 u90 90) u100 100),Z1305,Z1305⟩,⟨(R u38 Z2353 38),(R Z6535 u98 98),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3196,(R (R Z7292 u82 82) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4955 u32 32) u76 76) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1500,(R (R Z5743 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2541,(R Z6761 u82 82),Z2541,Z2541⟩,⟨Z3359,(R Z7506 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R Z7693 u98 98),(R u1 Z37 1)⟩,⟨Z986,Z5214,Z986,Z986⟩,⟨(R u38 Z1941 38),Z5982,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2850 127),(R Z7092 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4522 u32 32) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),(R Z5381 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2163 108),Z6334,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3062 127),(R (R Z7211 u82 82) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z579,(R (R Z4853 u32 32) u96 96),Z579,Z579⟩,⟨Z1375,(R Z5583 u90 90),Z1375,Z1375⟩,⟨Z2378,Z6578,Z2378,Z2378⟩,⟨Z3226,(R Z7358 u98 98),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5014 u76 76) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1546,(R Z5771 u100 100),Z1546,Z1546⟩,⟨(R u49 Z2598 49),(R (R Z6796 u88 88) u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3488,(R (R Z7528 u88 88) u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3848,(R Z7735 u98 98),(R u65 Z117 65)⟩,⟨Z1025,(R (R Z5263 u32 32) u96 96),Z1025,Z1025⟩,⟨(R u40 Z2035 40),(R Z6114 u88 88),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u49 Z2921 49),(R Z7116 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z374 u6 6),Z4636,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨Z1235,Z5440,Z1235,Z1235⟩,⟨(R u108 Z2225 108),(R Z6398 u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3107 108),(R Z7235 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4886,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1404,Z5650,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6662,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7403 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5062 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5823,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2665,Z6830,Z2665,Z2665⟩,⟨Z3547,Z7567,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z173,Z3880,(R (R Z7766 u98 98) u118 118),Z173⟩,⟨Z1070,Z5303,Z1070,Z1070⟩,⟨(R u40 Z2055 40),Z6166,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2978,Z7148,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z450 65),(R Z4754 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1289,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1289,Z1289⟩,⟨Z2326,Z6462,Z2326,Z2326⟩,⟨(R u127 Z3151 127),(R (R Z7256 u82 82) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4918 u76 76),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1469,(R (R (R Z5714 u32 32) u96 96) u100 100),Z1469,Z1469⟩,⟨(R u49 Z2524 49),Z6735,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),(R (R Z7451 u98 98) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z939,(R (R (R Z5138 u32 32) u96 96) u100 100),Z939,Z939⟩,⟨(R Z1815 u100 100),Z5853,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2696 u100 100),Z6873,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3604,Z7604,Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3704,(R Z7658 u118 118),(R u65 Z22 65)⟩,⟨Z974,Z5183,Z974,Z974⟩,⟨(R Z1920 u102 102),(R Z5915 u98 98),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2775,Z7067,Z2775,Z2775⟩⟩,⟨⟨(R u70 Z276 70),(R Z4370 u90 90),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1132,Z5356,Z1132,Z1132⟩,⟨Z2141,Z6270,Z2141,Z2141⟩,⟨(R Z3016 u90 90),(R (R Z7192 u82 82) u98 98),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4816 u90 90) u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1310,(R (R Z5548 u90 90) u100 100),Z1310,Z1310⟩,⟨Z2358,(R Z6546 u98 98),Z2358,Z2358⟩,⟨Z3201,(R Z7317 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4976 u76 76) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1508,(R (R Z5749 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u49 Z2545 49),Z6767,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3418,(R Z7511 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,Z7701,(R u1 Z44 1)⟩,⟨Z990,(R (R Z5225 u90 90) u100 100),Z990,Z990⟩,⟨Z2016,Z5995,Z2016,Z2016⟩,⟨(R u40 Z2871 40),Z7096,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4536 u32 32) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1186,Z5399,Z1186,Z1186⟩,⟨Z2169,(R Z6350 u88 88),Z2169,Z2169⟩,⟨Z3086,(R Z7215 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4858 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1383,(R (R Z5603 u32 32) u96 96),Z1383,Z1383⟩,⟨Z2386,(R Z6594 u118 118),Z2386,Z2386⟩,⟨(R u63 Z3232 63),Z7367,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z5030 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5778 u100 100),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2621 113),Z6806,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3495,(R (R Z7537 u88 88) u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3859,(R Z7740 u98 98),(R u65 Z128 65)⟩,⟨Z1038,(R (R Z5267 u32 32) u96 96),Z1038,Z1038⟩,⟨(R u40 Z2039 40),(R Z6130 u98 98),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2946 113),Z7125,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z406,Z4680,Z406,Z406⟩,⟨Z1256,Z5453,Z1256,Z1256⟩,⟨(R u108 Z2269 108),(R Z6411 u98 98),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3111 108),(R Z7239 u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z669,Z4893,Z669,Z669⟩,⟨Z1414,(R (R Z5658 u32 32) u96 96),Z1414,Z1414⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6670,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),(R (R Z7409 u88 88) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z885,(R Z5074 u90 90),Z885,Z885⟩,⟨Z1736,Z5827,Z1736,Z1736⟩,⟨Z2669,(R Z6839 u98 98),Z2669,Z2669⟩,⟨Z3566,Z7577,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3885,Z7791,(R Z190 u100 100)⟩,⟨Z1075,Z5312,Z1075,Z1075⟩,⟨Z2107,(R Z6186 u82 82),Z2107,Z2107⟩,⟨Z2987,Z7162,Z2987,Z2987⟩⟩,⟨⟨Z470,Z4768,Z470,Z470⟩,⟨Z1293,(R Z5518 u90 90),Z1293,Z1293⟩,⟨Z2338,Z6483,Z2338,Z2338⟩,⟨(R u127 Z3162 127),(R Z7264 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z709,(R (R Z4923 u76 76) u90 90),Z709,Z709⟩,⟨Z1479,(R (R Z5726 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u113 Z2528 113),Z6742,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3298 127),(R Z7486 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z949,(R (R Z5144 u32 32) u96 96),Z949,Z949⟩,⟨Z1822,Z5858,Z1822,Z1822⟩,⟨Z2700,(R Z6881 u118 118),Z2700,Z2700⟩,⟨Z3633,(R Z7630 u118 118),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,Z7675,(R u65 Z26 65)⟩,⟨Z978,(R (R Z5197 u32 32) u96 96),Z978,Z978⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5958,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u63 Z2826 63),(R Z7080 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u70 Z287 70),(R (R (R Z4380 u32 32) u90 90) u96 96),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1155,(R (R Z5369 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2145,Z6290,Z2145,Z2145⟩,⟨(R u63 Z3036 63),(R (R Z7200 u82 82) u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4823 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1355,(R Z5563 u90 90),Z1355,Z1355⟩,⟨(R u38 Z2363 38),(R Z6558 u98 98),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3210,Z7329,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1518,(R Z5762 u100 100),Z1518,Z1518⟩,⟨(R u49 Z2549 49),Z6776,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3437,(R Z7518 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3799,(R Z7710 u118 118),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1016,(R (R Z5236 u32 32) u96 96),Z1016,Z1016⟩,⟨(R Z2025 u104 104),Z6018,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7105 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4544 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1194,(R Z5418 u90 90),Z1194,Z1194⟩,⟨(R Z2187 u98 98),(R (R Z6363 u88 88) u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z3095 u44 44),(R Z7223 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4864 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1392,(R Z5612 u100 100),Z1392,Z1392⟩,⟨(R Z2395 u102 102),Z6614,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3239 63),Z7387,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z5044 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5782 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),Z6817,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3501,(R Z7554 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3866,(R (R Z7746 u98 98) u118 118),Z141⟩,⟨Z1051,(R Z5274 u100 100),Z1051,Z1051⟩,⟨(R u40 (R u38 Z2043 38) 40),Z6139,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u113 Z2955 113),(R Z7129 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4733 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1274,(R (R Z5458 u32 32) u96 96),Z1274,Z1274⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6434,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3115,(R (R Z7246 u82 82) u118 118),Z3115,Z3115⟩⟩,⟨⟨(R Z693 u6 6),Z4897,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5662 u32 32) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u108 Z2492 108),(R Z6695 u118 118),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3264,Z7423,Z3264,Z3264⟩⟩,⟨⟨Z889,(R (R (R Z5104 u32 32) u90 90) u96 96),Z889,Z889⟩,⟨Z1787,Z5833,Z1787,Z1787⟩,⟨Z2680,(R Z6845 u98 98),Z2680,Z2680⟩,⟨Z3578,(R Z7586 u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z194,Z4018,Z7795,Z194⟩,⟨Z1080,(R (R Z5330 u90 90) u100 100),Z1080,Z1080⟩,⟨Z2112,(R Z6198 u82 82),Z2112,Z2112⟩,⟨Z2991,Z7171,Z2991,Z2991⟩⟩,⟨⟨Z478,Z4780,Z478,Z478⟩,⟨Z1297,(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),Z1297,Z1297⟩,⟨Z2343,(R Z6495 u98 98),Z2343,Z2343⟩,⟨(R u127 Z3166 127),(R Z7279 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u70 Z714 70),(R Z4934 u76 76),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1483,(R (R Z5730 u32 32) u96 96),Z1483,Z1483⟩,⟨(R u113 Z2532 113),(R Z6749 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R (R Z7491 u88 88) u98 98),Z3320,Z3320⟩⟩,⟨⟨Z953,(R Z5150 u100 100),Z953,Z953⟩,⟨(R u40 Z1830 40),Z5866,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2738 113),(R Z7040 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3642,Z7634,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R Z7644 u98 98),(R u1 Z5 1)⟩,⟨Z966,Z5168,Z966,Z966⟩,⟨(R u38 Z1873 38),Z5875,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2750 u118 118),(R Z7047 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R (R Z4078 u32 32) u76 76) u96 96),(R Z7840 u118 118),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1089,(R Z5337 u90 90),Z1089,Z1089⟩,⟨Z2125,(R (R Z6226 u82 82) u118 118),Z2125,Z2125⟩,⟨Z3003,(R (R Z7178 u82 82) u98 98),Z3003,Z3003⟩⟩,⟨⟨Z485,Z4792,Z485,Z485⟩,⟨Z1302,(R (R (R Z5539 u32 32) u90 90) u96 96),Z1302,Z1302⟩,⟨(R u38 Z2350 38),(R Z6527 u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3188,(R Z7289 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z726 15),(R Z4947 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1496,(R (R Z5737 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u113 Z2537 113),(R (R Z6754 u82 82) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,(R (R Z7502 u88 88) u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R Z7687 u118 118),(R u65 Z31 65)⟩,⟨Z983,Z5210,Z983,Z983⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5971,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u127 Z2846 127),(R (R Z7085 u88 88) u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R u70 Z297 70) u102 102),(R (R Z4472 u32 32) u96 96),(R (R u70 Z297 70) u102 102),(R (R u70 Z297 70) u102 102)⟩,⟨(R Z1176 u88 88),(R Z5377 u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2156,Z6314,Z2156,Z2156⟩,⟨(R u127 Z3056 127),(R (R (R Z7205 u82 82) u88 88) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4849 u32 32) u96 96) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1369,(R Z5573 u90 90),Z1369,Z1369⟩,⟨(R u38 Z2368 38),(R Z6566 u98 98),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3222,Z7342,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5009 u32 32) u76 76) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1534,(R Z5768 u100 100),Z1534,Z1534⟩,⟨Z2594,(R Z6791 u118 118),Z2594,Z2594⟩,⟨Z3458,(R (R Z7523 u88 88) u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z113,Z3823,(R Z7730 u118 118),Z113⟩,⟨(R Z1021 u88 88),(R (R Z5260 u32 32) u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z6102 u82 82),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),Z7112,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z359,(R Z4574 u100 100),Z359,Z359⟩,⟨(R Z1204 u32 32),(R Z5430 u90 90),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u108 Z2219 108),(R Z6391 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3101,(R (R Z7228 u82 82) u98 98),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z647 79),Z4880,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1398,Z5644,Z1398,Z1398⟩,⟨Z2401,(R Z6624 u118 118),Z2401,Z2401⟩,⟨(R u127 Z3250 127),(R Z7400 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5053 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5817,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,(R Z6827 u118 118),Z2645,Z2645⟩,⟨Z3538,(R Z7563 u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z162,Z3876,(R Z7763 u98 98),Z162⟩,⟨Z1063,Z5289,Z1063,Z1063⟩,⟨(R u40 Z2048 40),Z6159,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2968,(R Z7136 u98 98),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z446 65),(R Z4745 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1285 u90 90),(R (R Z5463 u32 32) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2295,(R Z6454 u98 98),Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R (R Z7253 u82 82) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4911 u76 76) u100 100),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1452,(R (R (R Z5711 u32 32) u96 96) u100 100),Z1452,Z1452⟩,⟨(R u49 Z2514 49),(R Z6710 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),(R Z7442 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z934,(R Z5114 u90 90),Z934,Z934⟩,⟨(R Z1812 u100 100),Z5847,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2691,(R Z6854 u118 118),Z2691,Z2691⟩,⟨Z3593,(R (R Z7595 u98 98) u118 118),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,(R (R Z7650 u98 98) u118 118),(R u65 Z19 65)⟩,⟨Z971,Z5177,Z971,Z971⟩,⟨Z1912,Z5903,Z1912,Z1912⟩,⟨(R u38 Z2769 38),(R Z7058 u98 98),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4326 u32 32) u96 96),(R Z7852 u118 118),(R u65 Z238 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z5345,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2134,Z6246,Z2134,Z2134⟩,⟨(R Z3013 u90 90),(R (R Z7188 u82 82) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z507 u76 76),Z4807,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1306,(R (R Z5544 u90 90) u100 100),Z1306,Z1306⟩,⟨Z2355,(R Z6538 u98 98),Z2355,Z2355⟩,⟨Z3197,(R Z7293 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1505,(R (R Z5744 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u49 Z2542 49),(R (R Z6762 u82 82) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3397,(R Z7508 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R Z7694 u98 98),(R u1 Z38 1)⟩,⟨Z987,Z5215,Z987,Z987⟩,⟨Z1977,(R Z5990 u98 98),Z1977,Z1977⟩,⟨(R u127 Z2852 127),(R (R Z7093 u88 88) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4524 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1181,Z5390,Z1181,Z1181⟩,⟨(R u108 Z2165 108),(R Z6342 u118 118),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3063 127),(R (R Z7212 u82 82) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z586,(R (R Z4855 u32 32) u96 96),Z586,Z586⟩,⟨Z1376,Z5591,Z1376,Z1376⟩,⟨Z2380,Z6586,Z2380,Z2380⟩,⟨(R Z3227 u118 118),(R Z7359 u98 98),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z758,(R (R Z5015 u76 76) u100 100),Z758,Z758⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5774 u100 100),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2607 49),(R Z6797 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3489,(R (R (R Z7529 u88 88) u98 98) u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3849,(R Z7737 u98 98),(R u65 Z118 65)⟩,⟨Z1031,(R (R Z5264 u32 32) u96 96),Z1031,Z1031⟩,⟨(R u40 Z2036 40),Z6118,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u49 Z2932 49),Z7117,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u70 Z380 70),Z4658,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1236,(R (R Z5443 u32 32) u96 96),Z1236,Z1236⟩,⟨Z2229,Z6402,Z2229,Z2229⟩,⟨Z3108,(R (R Z7236 u82 82) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z658 79),Z4889,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1408,(R (R (R Z5653 u32 32) u96 96) u100 100),Z1408,Z1408⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6663,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),(R Z7405 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5063 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5824,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2666,Z6835,Z2666,Z2666⟩,⟨Z3553,Z7569,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z179,Z3881,(R Z7767 u98 98),Z179⟩,⟨Z1071,Z5307,Z1071,Z1071⟩,⟨Z2083,(R Z6170 u82 82),Z2083,Z2083⟩,⟨Z2981,(R Z7150 u118 118),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4757 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1290,(R (R Z5511 u90 90) u100 100),Z1290,Z1290⟩,⟨Z2328,Z6470,Z2328,Z2328⟩,⟨(R u127 Z3152 127),(R Z7261 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u70 Z706 70),(R Z4920 u76 76),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1470,(R (R (R Z5715 u32 32) u96 96) u100 100),Z1470,Z1470⟩,⟨(R u113 Z2525 113),Z6736,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3293 127),(R Z7459 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z940,(R (R Z5140 u32 32) u96 96),Z940,Z940⟩,⟨Z1817,Z5854,Z1817,Z1817⟩,⟨(R Z2697 u100 100),Z6878,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3613,Z7627,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3706,Z7659,(R u65 Z23 65)⟩,⟨Z975,Z5184,Z975,Z975⟩,⟨(R Z1922 u102 102),Z5931,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2806,(R Z7068 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u70 Z281 70),(R (R (R Z4377 u32 32) u90 90) u96 96),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1135,(R (R (R Z5363 u32 32) u96 96) u100 100),Z1135,Z1135⟩,⟨Z2142,Z6278,Z2142,Z2142⟩,⟨(R Z3017 u90 90),(R Z7193 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4818 u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1314,(R (R Z5550 u90 90) u100 100),Z1314,Z1314⟩,⟨(R u38 Z2359 38),(R Z6547 u98 98),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3202,(R (R Z7318 u88 88) u118 118),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1509,(R (R Z5750 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u49 Z2546 49),(R Z6769 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3420,(R (R Z7512 u88 88) u98 98),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,Z7702,(R u1 Z45 1)⟩,⟨Z1004,(R Z5227 u90 90),Z1004,Z1004⟩,⟨Z2019,Z5998,Z2019,Z2019⟩,⟨Z2872,(R Z7097 u98 98),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4538 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1188,Z5400,Z1188,Z1188⟩,⟨(R u108 Z2174 108),(R Z6354 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3092 u44 44),(R Z7216 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4860 u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1388,(R (R Z5604 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2387,(R Z6595 u118 118),Z2387,Z2387⟩,⟨(R u63 Z3233 63),Z7374,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z5032 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1553,(R Z5779 u100 100),Z1553,Z1553⟩,⟨(R u113 Z2622 113),(R Z6808 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3496,(R Z7542 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R Z7742 u98 98),(R u65 Z129 65)⟩,⟨Z1045,(R Z5269 u100 100),Z1045,Z1045⟩,⟨(R u40 Z2040 40),(R Z6131 u98 98),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2947 113),(R Z7126 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4709,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1259,(R (R (R Z5454 u32 32) u96 96) u100 100),Z1259,Z1259⟩,⟨(R u108 Z2271 108),Z6414,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3112,(R Z7240 u82 82),Z3112,Z3112⟩⟩,⟨⟨Z671,Z4894,Z671,Z671⟩,⟨(R Z1415 u32 32),(R (R Z5659 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6690,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),Z7411,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z886,(R (R Z5077 u32 32) u96 96),Z886,Z886⟩,⟨Z1765,Z5828,Z1765,Z1765⟩,⟨Z2670,(R Z6840 u98 98),Z2670,Z2670⟩,⟨Z3569,(R Z7578 u98 98),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4006 u32 32) u96 96),(R Z7792 u118 118),(R (R Z191 u76 76) u100 100)⟩,⟨Z1076,(R (R Z5316 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2108,(R Z6190 u82 82),Z2108,Z2108⟩,⟨Z2988,(R Z7168 u118 118),Z2988,Z2988⟩⟩,⟨⟨Z471,(R Z4770 u90 90),Z471,Z471⟩,⟨Z1294,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1294,Z1294⟩,⟨Z2339,(R Z6486 u118 118),Z2339,Z2339⟩,⟨(R u127 Z3163 127),(R Z7268 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u70 Z711 70),(R (R (R Z4926 u32 32) u76 76) u96 96),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1480,(R (R Z5727 u32 32) u96 96),Z1480,Z1480⟩,⟨(R u113 Z2529 113),Z6745,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3316 u96 96),(R Z7488 u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z950,(R (R Z5145 u32 32) u96 96),Z950,Z950⟩,⟨(R u40 Z1824 40),Z5859,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2706 49),Z6882,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3637,Z7631,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,Z7677,(R u65 Z27 65)⟩,⟨Z979,(R Z5198 u100 100),Z979,Z979⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z5962 u82 82),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u127 Z2834 127),Z7081,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u70 Z290 70),(R Z4394 u90 90),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1167,(R (R Z5370 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2146,(R Z6294 u88 88),Z2146,Z2146⟩,⟨(R u127 Z3045 127),(R Z7201 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4825 u90 90),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1356,(R Z5567 u90 90),Z1356,Z1356⟩,⟨Z2364,(R Z6559 u98 98),Z2364,Z2364⟩,⟨Z3213,(R Z7333 u98 98),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1519,(R Z5763 u100 100),Z1519,Z1519⟩,⟨(R u49 Z2550 49),(R Z6777 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3451,(R Z7519 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3800,(R Z7721 u118 118),Z88⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5237 u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2027 u104 104),Z6019,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2907 u88 88) u118 118),Z7106,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4546 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1195,(R Z5419 u90 90),Z1195,Z1195⟩,⟨Z2189,(R Z6370 u88 88),Z2189,Z2189⟩,⟨(R Z3096 u44 44),(R Z7224 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4865 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1393,(R Z5613 u100 100),Z1393,Z1393⟩,⟨(R Z2396 u102 102),Z6615,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3242 63),(R Z7393 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z5047 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5783 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),Z6818,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3505,(R (R Z7555 u88 88) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z158,Z3868,(R Z7747 u98 98),Z158⟩,⟨Z1052,(R Z5275 u100 100),Z1052,Z1052⟩,⟨(R u40 (R u38 Z2044 38) 40),Z6146,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u113 Z2956 113),(R Z7131 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4735 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1277,(R (R Z5459 u32 32) u96 96),Z1277,Z1277⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6438,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u108 Z3116 108),(R Z7247 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z694,Z4898,Z694,Z694⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5689,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u108 Z2493 108),Z6698,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3265 63),(R Z7424 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z917,(R (R Z5105 u90 90) u100 100),Z917,Z917⟩,⟨Z1788,Z5834,Z1788,Z1788⟩,⟨Z2682,(R (R Z6846 u98 98) u118 118),Z2682,Z2682⟩,⟨Z3585,Z7587,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4022,(R Z7813 u118 118),(R u1 Z207 1)⟩,⟨Z1081,(R Z5332 u90 90),Z1081,Z1081⟩,⟨Z2113,(R Z6202 u82 82),Z2113,Z2113⟩,⟨Z2992,(R Z7172 u118 118),Z2992,Z2992⟩⟩,⟨⟨Z480,Z4781,Z480,Z480⟩,⟨Z1298,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1298,Z1298⟩,⟨Z2344,Z6510,Z2344,Z2344⟩,⟨Z3175,(R (R Z7281 u82 82) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z4938 u76 76) u90 90),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1490,(R (R Z5731 u32 32) u96 96),Z1490,Z1490⟩,⟨(R u113 Z2533 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,(R Z7498 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z960,(R Z5151 u100 100),Z960,Z960⟩,⟨(R u40 Z1831 40),Z5867,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2739 113),(R Z7041 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3644,Z7635,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R Z7646 u98 98),(R u1 Z6 1)⟩,⟨Z967,Z5173,Z967,Z967⟩,⟨(R u38 Z1874 38),Z5883,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u38 Z2756 38),(R Z7050 u82 82),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R (R Z4080 u32 32) u76 76) u96 96),(R Z7849 u118 118),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1091,(R Z5339 u90 90),Z1091,Z1091⟩,⟨Z2130,(R (R Z6227 u82 82) u118 118),Z2130,Z2130⟩,⟨Z3005,(R Z7180 u82 82),Z3005,Z3005⟩⟩,⟨⟨Z492,Z4795,Z492,Z492⟩,⟨Z1303,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1303,Z1303⟩,⟨Z2351,Z6530,Z2351,Z2351⟩,⟨Z3194,(R (R Z7290 u82 82) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z727 15),(R Z4948 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1497,(R (R Z5739 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u113 Z2538 113),(R Z6755 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3353,(R Z7503 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R Z7688 u98 98),(R u65 Z34 65)⟩,⟨Z984,(R (R Z5211 u32 32) u96 96),Z984,Z984⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z5975 u88 88),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u127 Z2847 127),(R Z7089 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),(R (R (R Z4514 u32 32) u96 96) u100 100),(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,⟨(R Z1177 u88 88),(R Z5379 u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2157 u44 44),Z6318,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3057 127),(R (R Z7206 u82 82) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4851 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1370,(R Z5577 u90 90),Z1370,Z1370⟩,⟨Z2375,(R Z6567 u98 98),Z2375,Z2375⟩,⟨(R Z3224 u118 118),(R Z7351 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1535,(R Z5769 u100 100),Z1535,Z1535⟩,⟨(R u49 Z2596 49),(R Z6794 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3460,(R (R Z7525 u88 88) u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R Z7732 u118 118),(R u65 Z115 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5261 u32 32) u96 96),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z6106,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z2912,Z7114,Z2912,Z2912⟩⟩,⟨⟨Z370,(R Z4578 u100 100),Z370,Z370⟩,⟨Z1205,(R (R Z5432 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u108 Z2223 108),(R (R Z6394 u88 88) u118 118),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3105 108),(R Z7229 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4883,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1402,Z5647,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6626,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z7401 u88 88) u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5054 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5819,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,Z6828,Z2647,Z2647⟩,⟨Z3545,(R (R Z7564 u88 88) u118 118),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z164,Z3878,(R (R Z7764 u98 98) u118 118),Z164⟩,⟨Z1064,Z5296,Z1064,Z1064⟩,⟨(R u40 Z2049 40),(R Z6162 u118 118),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2976,Z7142,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z447 65),(R Z4749 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1286 u90 90),Z5484,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2318,(R Z6455 u98 98),Z2318,Z2318⟩,⟨(R u63 Z3128 63),(R (R Z7254 u82 82) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z703,(R Z4916 u76 76),Z703,Z703⟩,⟨Z1464,(R (R (R Z5712 u32 32) u96 96) u100 100),Z1464,Z1464⟩,⟨(R u49 Z2515 49),(R Z6711 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),(R Z7449 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z935,(R (R Z5116 u32 32) u96 96),Z935,Z935⟩,⟨(R Z1813 u100 100),Z5849,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2694 u100 100),Z6855,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3595,(R Z7596 u98 98),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3699,(R Z7651 u98 98),(R u65 Z20 65)⟩,⟨Z972,Z5179,Z972,Z972⟩,⟨(R Z1918 u102 102),Z5907,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u38 Z2770 38),Z7062,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4327 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,Z5347,Z1129,Z1129⟩,⟨Z2135,Z6250,Z2135,Z2135⟩,⟨(R Z3014 u90 90),(R Z7190 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4813 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1307,(R (R Z5546 u90 90) u100 100),Z1307,Z1307⟩,⟨(R u38 Z2356 38),(R Z6539 u98 98),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3198,(R Z7308 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1506,(R (R Z5747 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u49 Z2543 49),(R Z6763 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3412,(R Z7509 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R (R Z7695 u98 98) u118 118),(R u1 Z39 1)⟩,⟨Z988,(R Z5222 u90 90),Z988,Z988⟩,⟨(R u40 Z1978 40),(R Z5991 u98 98),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2855,(R Z7094 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4532 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1183,Z5393,Z1183,Z1183⟩,⟨(R u108 Z2166 108),(R Z6343 u118 118),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3068,(R (R (R Z7213 u82 82) u88 88) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4856 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1381,(R (R (R Z5598 u32 32) u96 96) u100 100),Z1381,Z1381⟩,⟨Z2381,Z6590,Z2381,Z2381⟩,⟨(R Z3228 u118 118),(R (R Z7360 u98 98) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5016 u76 76) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5775 u100 100),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2609 49),(R Z6803 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3491,(R (R Z7530 u88 88) u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R Z7738 u98 98),(R u65 Z126 65)⟩,⟨Z1032,(R (R Z5265 u32 32) u96 96),Z1032,Z1032⟩,⟨(R u40 Z2037 40),Z6122,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u113 Z2940 113),(R Z7118 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u70 Z390 70),Z4660,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1247,Z5447,Z1247,Z1247⟩,⟨Z2230,Z6406,Z2230,Z2230⟩,⟨(R u108 Z3109 108),(R Z7237 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4890,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1409,(R (R Z5655 u32 32) u96 96),Z1409,Z1409⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6666 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7407 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5069,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5825,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2667,Z6836,Z2667,Z2667⟩,⟨Z3555,Z7574,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3882,(R (R Z7768 u98 98) u118 118),(R Z188 u76 76)⟩,⟨Z1072,Z5309,Z1072,Z1072⟩,⟨Z2084,(R Z6174 u82 82),Z2084,Z2084⟩,⟨Z2984,Z7159,Z2984,Z2984⟩⟩,⟨⟨Z455,Z4761,Z455,Z455⟩,⟨Z1291,(R Z5514 u90 90),Z1291,Z1291⟩,⟨Z2329,Z6478,Z2329,Z2329⟩,⟨(R u127 Z3153 127),(R Z7262 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z707,(R Z4921 u76 76),Z707,Z707⟩,⟨Z1471,(R (R (R Z5716 u32 32) u96 96) u100 100),Z1471,Z1471⟩,⟨(R u113 Z2526 113),(R Z6738 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3295 127),(R Z7466 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z941,(R (R Z5141 u32 32) u96 96),Z941,Z941⟩,⟨(R u40 Z1819 40),Z5855,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2698 u100 100),(R Z6879 u118 118),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3620,(R Z7628 u118 118),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3713,Z7663,(R u65 Z24 65)⟩,⟨Z976,Z5186,Z976,Z976⟩,⟨Z1923,Z5943,Z1923,Z1923⟩,⟨(R u63 Z2811 63),Z7071,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u70 Z284 70),(R (R (R Z4378 u32 32) u90 90) u96 96),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1136,(R (R Z5365 u32 32) u96 96),Z1136,Z1136⟩,⟨Z2143,Z6282,Z2143,Z2143⟩,⟨(R u63 Z3024 63),(R Z7198 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z512,(R Z4819 u90 90),Z512,Z512⟩,⟨Z1341,(R Z5559 u90 90),Z1341,Z1341⟩,⟨Z2360,(R Z6554 u98 98),Z2360,Z2360⟩,⟨Z3203,Z7320,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z743 79),(R Z4986 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1510,(R (R Z5751 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u49 Z2547 49),Z6770,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3433,(R Z7513 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3793,(R Z7703 u118 118),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1005,(R Z5231 u90 90),Z1005,Z1005⟩,⟨Z2022,Z6006,Z2022,Z2022⟩,⟨(R u40 Z2875 40),Z7098,(R u40 Z2875 40),(R u40 Z2875 40)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4540 u32 32) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1189,Z5408,Z1189,Z1189⟩,⟨(R u108 Z2175 108),(R Z6358 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3093,(R (R Z7217 u82 82) u98 98),Z3093,Z3093⟩⟩,⟨⟨Z618,(R Z4861 u100 100),Z618,Z618⟩,⟨Z1389,(R (R Z5605 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2390,Z6598,Z2390,Z2390⟩,⟨(R u63 Z3235 63),(R Z7375 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z5033 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5780 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),Z6814,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3498,(R (R Z7544 u88 88) u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R Z7744 u98 98),(R u65 Z130 65)⟩,⟨Z1046,(R Z5270 u100 100),Z1046,Z1046⟩,⟨(R u40 (R u38 Z2041 38) 40),Z6134,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u113 Z2952 113),Z7127,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4710,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1260,(R (R Z5456 u32 32) u96 96),Z1260,Z1260⟩,⟨(R u108 Z2274 108),Z6418,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3113 108),(R Z7244 u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z690,Z4895,Z690,Z690⟩,⟨Z1429,(R (R Z5660 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2454,Z6691,Z2454,Z2454⟩,⟨(R u127 Z3261 127),(R Z7413 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z887,Z5081,Z887,Z887⟩,⟨Z1770,Z5829,Z1770,Z1770⟩,⟨Z2671,(R Z6842 u98 98),Z2671,Z2671⟩,⟨Z3572,Z7584,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4008 u32 32) u96 96),Z7793,(R (R Z192 u76 76) u100 100)⟩,⟨Z1077,Z5320,Z1077,Z1077⟩,⟨Z2109,(R (R Z6194 u82 82) u98 98),Z2109,Z2109⟩,⟨Z2989,Z7169,Z2989,Z2989⟩⟩,⟨⟨Z472,(R (R Z4773 u32 32) u96 96),Z472,Z472⟩,⟨Z1295,(R (R Z5522 u90 90) u100 100),Z1295,Z1295⟩,⟨Z2340,Z6490,Z2340,Z2340⟩,⟨(R u127 Z3164 127),(R Z7269 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u70 Z712 70),(R (R Z4927 u76 76) u100 100),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1481,(R (R Z5728 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u113 Z2530 113),Z6747,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R Z7489 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z951,(R (R Z5146 u32 32) u96 96),Z951,Z951⟩,⟨(R u40 Z1825 40),Z5863,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2707 49),(R Z7038 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3639,(R Z7632 u118 118),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R Z7683 u118 118),(R u65 Z28 65)⟩,⟨Z980,Z5205,Z980,Z980⟩,⟨(R u38 Z1929 38),Z5966,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2837 127),(R Z7082 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u70 Z294 70),(R (R Z4426 u32 32) u96 96),(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1168,(R (R Z5371 u32 32) u96 96),Z1168,Z1168⟩,⟨Z2153,Z6298,Z2153,Z2153⟩,⟨(R u127 Z3049 127),(R (R Z7202 u82 82) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4827 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1362,(R Z5568 u90 90),Z1362,Z1362⟩,⟨(R u38 Z2365 38),(R (R Z6562 u98 98) u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3215,Z7334,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1520,(R Z5764 u100 100),Z1520,Z1520⟩,⟨(R u49 Z2551 49),(R Z6779 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3452,(R (R Z7520 u88 88) u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,Z7727,(R u1 Z91 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5247 u32 32) u96 96),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2028 u104 104),(R Z6022 u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),Z7107,(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4548 u32 32) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1198,(R (R (R Z5420 u32 32) u90 90) u96 96),Z1198,Z1198⟩,⟨(R Z2214 u44 44),(R Z6378 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3097 u44 44),(R (R Z7225 u82 82) u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),Z4876,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1394,Z5628,Z1394,Z1394⟩,⟨(R Z2398 u102 102),Z6619,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3247 63),(R Z7395 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z793 79),(R Z5048 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5785 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6819 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,(R Z7556 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z159,Z3873,(R Z7755 u98 98),Z159⟩,⟨Z1053,(R Z5276 u100 100),Z1053,Z1053⟩,⟨(R u40 (R u38 Z2045 38) 40),Z6147,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u113 Z2958 113),(R Z7133 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4737 u76 76) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1280,(R (R Z5460 u32 32) u96 96),Z1280,Z1280⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6442 u118 118),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u108 Z3117 108),(R (R Z7248 u82 82) u98 98),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z695 u6 6),Z4900,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5702,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R Z2504 u104 104),(R Z6702 u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3266 63),Z7426,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z922,(R Z5110 u90 90),Z922,Z922⟩,⟨Z1789,Z5839,Z1789,Z1789⟩,⟨Z2684,(R Z6847 u98 98),Z2684,Z2684⟩,⟨Z3586,(R Z7591 u98 98),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4034,(R Z7815 u118 118),(R u1 Z213 1)⟩,⟨Z1083,(R Z5333 u90 90),Z1083,Z1083⟩,⟨Z2115,(R Z6210 u82 82),Z2115,Z2115⟩,⟨Z2994,(R (R Z7174 u82 82) u88 88),Z2994,Z2994⟩⟩,⟨⟨Z482,(R (R Z4788 u32 32) u96 96),Z482,Z482⟩,⟨Z1299,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1299,Z1299⟩,⟨Z2345,Z6518,Z2345,Z2345⟩,⟨Z3177,(R Z7282 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z716,(R (R (R Z4941 u32 32) u76 76) u96 96),Z716,Z716⟩,⟨Z1492,(R (R Z5733 u32 32) u96 96),Z1492,Z1492⟩,⟨(R u113 Z2534 113),(R Z6751 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,(R (R Z7499 u88 88) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z961,(R Z5152 u100 100),Z961,Z961⟩,⟨Z1834,Z5868,Z1834,Z1834⟩,⟨(R u113 Z2743 113),(R Z7042 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3645,(R Z7641 u118 118),Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34063 ok34063)
