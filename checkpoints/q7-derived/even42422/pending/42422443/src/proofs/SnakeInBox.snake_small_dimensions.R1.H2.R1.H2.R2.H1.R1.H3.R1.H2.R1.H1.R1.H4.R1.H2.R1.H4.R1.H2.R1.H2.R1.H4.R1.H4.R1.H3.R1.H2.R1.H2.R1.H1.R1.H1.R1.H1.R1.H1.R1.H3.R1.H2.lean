import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s27682 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 57349) (lf 57349)) (node (lf 10805813393) (lf 131951059927056) (lf 10805813393) (lf 10805813393)) (node (lf 47834057990151) (lf 13288333382) (lf 47834057990151) (lf 47834057990151)) (node (lf 1639378441600868458) (lf 972875381952888868) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 92918464454789) (lf 3375473) (lf 92918464454789) (lf 92918464454789)) (node (lf 8633913991695816810658) (lf 131951865233436) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 133605361377491) (lf 81372987424776) (lf 133605361377491) (lf 133605361377491)) (node (lf 9224480056519836713138) (lf 9002857875967457067046) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361882121) (lf 10939727896) (lf 44531361882121) (lf 44531361882121)) (node (lf 30239992635415) (lf 116560715481146) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 7748299120674179547148) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 14496235600) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1946378259) (lf 981886984287633466) (lf 1946378259) (lf 1946378259)) (node (lf 4362575931) (lf 1098983321566609416) (lf 4362575931) (lf 4362575931)) (node (lf 16443580645) (lf 134150351650836) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 9002893916859104002108) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3408207) (lf 1204363) (lf 1204363)) (node (lf 30239724216359) (lf 1080956277062172696) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175256455500754599946) (lf 16375513183) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980484269) (lf 103359462211620) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810471) (lf 819747499211669544) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135158293) (lf 74772964999176) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135041812513980628) (lf 11946033202) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10134659219) (lf 1134996726765027356) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 8043744292016778559552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605853) (lf 107761535320076) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606910140) (lf 16375513180) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1286173) (lf 14362632278) (lf 1286173) (lf 1286173)) (node (lf 139101174472877) (lf 81370236092436) (lf 139101174472877) (lf 139101174472877)) (node (lf 15638257831) (lf 7969840197942238478356) (lf 15638257831) (lf 15638257831)) (node (lf 3244315) (lf 9002956971651933814852) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 14227767320) (lf 31338833174565) (lf 31338833174565)) (node (lf 15839346828) (lf 909835982755938374) (lf 15839346828) (lf 15839346828)) (node (lf 8855513644349823500462) (lf 1098989367538040868) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 95118293049483) (lf 105564055560256) (lf 95118293049483) (lf 95118293049483)) (node (lf 133602945163411) (lf 1134999473396580392) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470319253) (lf 118756383326216) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528440393817) (lf 129754720993336) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 5704491029) (lf 105564660326464) (lf 5704491029) (lf 5704491029)) (node (lf 3825541145) (lf 131956025983066) (lf 3825541145) (lf 3825541145)) (node (lf 876645) (lf 1044912086343974924) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 7969903264829696196658) (lf 2056431) (lf 2056431))) (node (node (lf 103914386137229) (lf 981902379597906006) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 516132) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860044840) (lf 9002956945263654748180) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3162407) (lf 8707908156658962727000) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 11208302727) (lf 11208302727)) (node (lf 127554691580040) (lf 11544002588) (lf 127554691580040) (lf 127554691580040)) (node (lf 184725470322766) (lf 115455097012306) (lf 184725470322766) (lf 184725470322766)) (node (lf 140753663525096) (lf 1099008059235991588) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 3154255887) (lf 89619862323216) (lf 3154255887) (lf 3154255887)) (node (lf 7852154901) (lf 981901278542774356) (lf 7852154901) (lf 7852154901)) (node (lf 135804250415315) (lf 7748515291257270468616) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615675) (lf 118760409858116) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 954870335063883822) (lf 12282159251) (lf 12282159251)) (node (lf 32439015923739) (lf 1135039055815180400) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925283) (lf 1098959680723779604) (lf 1925283) (lf 1925283)) (node (lf 17248952513) (lf 7969903268128231079992) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319067) (lf 774711504548462608) (lf 1319067) (lf 1319067)) (node (lf 680003) (lf 134153237332004) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 12348489764) (lf 7181262891) (lf 7181262891)) (lf 3506487)))) (node (node (node (node (lf 155659) (lf 3342661) (lf 155659) (lf 155659)) (node (lf 1319057) (lf 9298113855443775946768) (lf 1319057) (lf 1319057)) (node (lf 12027736550504384708614) (lf 1564752) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175177963) (lf 846777889042399268) (lf 16175177963) (lf 16175177963))) (node (node (lf 92368171745412) (lf 3539315) (lf 92368171745412) (lf 92368171745412)) (node (lf 103915460059277) (lf 8855392004271011168284) (lf 103915460059277) (lf 103915460059277)) (node (lf 8929206032956583854226) (lf 7231790284410349322248) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389566579) (lf 103365502009386) (lf 8389566579) (lf 8389566579))) (node (node (lf 79724190736521) (lf 94568940011548) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855654) (lf 954865383637680186) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 828739301008506892) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 16375513168) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107127827) (lf 12886237248) (lf 6107127827) (lf 6107127827)) (node (lf 8389107771) (lf 765688908842614796) (lf 8389107771) (lf 8389107771)) (node (lf 16443547845) (lf 801722102901522452) (lf 16443547845) (lf 16443547845)) (node (lf 3293453) (lf 7969939299124273365052) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 116559775957016) (lf 100617059377319) (lf 100617059377319)) (node (lf 14698537163) (lf 105015306584114) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 1062952873400696868) (lf 7584210991) (lf 7584210991))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 864783495485456424) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610181) (lf 91268592222216) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147495) (lf 127555295051826) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 837761900606865448) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 131955220676686) (lf 4362543159) (lf 4362543159)) (node (lf 1567320846287716380) (lf 127552744914956) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1056879) (lf 6936804531906789441586) (lf 1056879) (lf 1056879))) (node (node (lf 51131384569869) (lf 16107044899) (lf 51131384569869) (lf 51131384569869)) (node (lf 1135012671898730668) (lf 860285395295158292) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16577781927) (lf 9002857866071852417044) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 8707908145663846449220) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3227993) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999399) (lf 983064) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535523139655) (lf 1062958376529264710) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722695761) (lf 134148203872292) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 95117487743109) (lf 107212047581200) (lf 95117487743109) (lf 95117487743109)) (node (lf 1089971177395601554) (lf 1135009372222488634) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470204565) (lf 134149546344456) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306077753) (lf 111063291478076) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85771907383428) (lf 113261241720910) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023593) (lf 138554572243056) (lf 66524816023593) (lf 66524816023593)) (node (lf 106994141370981130044981282) (lf 801722100888141844) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958079) (lf 9002983983354093436978) (lf 1958079) (lf 1958079))) (node (node (lf 846764701413228684) (lf 131952335061104) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11806492703664705601568) (lf 107764957872164) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 131957033582820) (lf 1098959680724238356) (lf 131957033582820) (lf 131957033582820)) (lf 3162411))) (node (node (node (lf 11208417415) (lf 3309923) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 100066027552796) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 118753631895640) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 11140726822) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956871) (lf 13087637528) (lf 9731956871) (lf 9731956871)) (node (lf 3825508373) (lf 131953073193006) (lf 3825508373) (lf 3825508373)) (node (lf 972895731106496662) (lf 7969939270536971042824) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16980599003) (lf 134153572876356) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429905047) (lf 12215148598) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 666607518017028104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 97866467393556) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 101161244426296) (lf 3195139) (lf 3195139))) (node (node (lf 1269911) (lf 9297915697060171284496) (lf 1269911) (lf 1269911)) (node (lf 1728707) (lf 846770194809847850) (lf 1728707) (lf 1728707)) (node (lf 15906726059) (lf 13556596772) (lf 15906726059) (lf 15906726059)) (lf 3440955)))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 783712100156669976) (lf 319523) (lf 319523)) (node (lf 1035945575865442498) (lf 14496292952) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139104396091621) (lf 101160438923300) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2885787659) (lf 3252619) (lf 2885787659) (lf 2885787659)) (node (lf 103365704237196) (lf 819749701456150568) (lf 103365704237196) (lf 103365704237196)) (node (lf 48933972369477) (lf 8707529810309797806088) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389566549) (lf 127554758180906) (lf 8389566549) (lf 8389566549))) (node (node (lf 79724123619464) (lf 837759151358033948) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107957911) (lf 117660629778496) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855771) (lf 972854491231846412) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067180221) (lf 129756465823826) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537361555) (lf 981890282822516800) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 891789698409218060) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274567) (lf 9002812830075578630164) (lf 7047274567) (lf 7047274567)) (node (lf 3522833) (lf 8707836083671761879100) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409359877) (lf 3293521) (lf 1409359877) (lf 1409359877)) (node (lf 127005875314855) (lf 927841584031383576) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634058124478159274122) (lf 891820484734795844) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 107758314094628) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887580933094851559428) (lf 3383707) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1071961176664260774) (lf 119858042454056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995510293) (lf 9002758780282980319240) (lf 51132995510293) (lf 51132995510293)) (node (lf 113038991888536552793096246) (lf 107764488110136) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14161436819) (lf 11274838056) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558569) (lf 119860995244116) (lf 35737953558569) (lf 35737953558569)) (node (lf 778327) (lf 828739302619283468) (lf 778327) (lf 778327)) (node (lf 974959) (lf 9002839868166017318962) (lf 974959) (lf 974959))) (node (node (lf 85837127663780156267462668) (lf 1597560) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 532543) (lf 909808494965243924) (lf 532543) (lf 532543)) (node (lf 66528037642343) (lf 9002893894868871446548) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490079) (lf 115454895603792) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3490139) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 116556286296088) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532717255) (lf 972888576562495562) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132188991568) (lf 1098993765584617508) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 11611021453) (lf 819744752043212816) (lf 11611021453) (lf 11611021453)) (node (lf 3825623077) (lf 1135012670757371968) (lf 3825623077) (lf 3825623077)) (node (lf 1098995421161226388) (lf 8707664918298619166728) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113643749955258445950812216) (lf 12617220156) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 954848892909928580) (lf 117660831809622) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105565532897448) (lf 8043744299713359953998) (lf 105565532897448) (lf 105565532897448)) (node (lf 1876163) (lf 891794094777729044) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 7969840217733447778360) (lf 8658067521) (lf 8658067521))) (node (node (lf 270359) (lf 9663873040) (lf 270359) (lf 270359)) (node (lf 141300197728417) (lf 115461539381284) (lf 141300197728417) (lf 141300197728417)) (node (lf 131957033582760) (lf 846767993437601828) (lf 131957033582760) (lf 131957033582760)) (lf 3440943))) (node (node (node (lf 1122313) (lf 3309929) (lf 1122313) (lf 1122313)) (node (lf 10994736881380117200906) (lf 9297996768450533867548) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438002440724053245970) (lf 129749620613212) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846332147) (lf 129753513033766) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706443) (lf 105564055535640) (lf 13892706443) (lf 13892706443)) (node (lf 7852236837) (lf 864791192066850870) (lf 7852236837) (lf 7852236837)) (node (lf 1777753) (lf 8707836055084459556872) (lf 1777753) (lf 1777753)) (node (lf 16846250203) (lf 129755660517446) (lf 16846250203) (lf 16846250203))) (node (node (lf 48929945329673) (lf 981891933365026870) (lf 48929945329673) (lf 48929945329673)) (node (lf 138001394393267) (lf 9127583752) (lf 138001394393267) (lf 138001394393267)) (node (lf 7047258149) (lf 108861583835156) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 9002956965054864048184) (lf 3285391) (lf 3285391))) (node (node (lf 1564815) (lf 7084369458605781860368) (lf 1564815) (lf 1564815)) (node (lf 1459221259480481796) (lf 1062942977796333610) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250155) (lf 753700) (lf 16846250155) (lf 16846250155)) (lf 3375425)))) (node (node (node (node (lf 1138823) (lf 3195211) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 1080949679992307736) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 15570821224) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 1044936275599491108) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763674252) (lf 94569275260968) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327672045651) (lf 828737101985251336) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135041812513980628) (lf 101167015591986) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5570207763) (lf 13087506460) (lf 5570207763) (lf 5570207763)) (node (lf 100617327796375) (lf 138551351017536) (lf 100617327796375) (lf 100617327796375)) (node (lf 137453651968154) (lf 93467883945996) (lf 137453651968154) (lf 137453651968154)) (node (lf 139104664527037) (lf 129756868477016) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12550627475) (lf 14227767331) (lf 12550627475) (lf 12550627475)) (node (lf 139101174472891) (lf 76972190040076) (lf 139101174472891) (lf 139101174472891)) (node (lf 6912794663) (lf 7231970434992514236436) (lf 6912794663) (lf 6912794663)) (node (lf 3375385) (lf 9003056046445689634876) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483134469) (lf 3227987) (lf 2483134469) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 12885426200) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906414733) (lf 1044942872669577284) (lf 15906414733) (lf 15906414733)) (node (lf 16040943791) (lf 108857020432420) (lf 16040943791) (lf 16040943791))) (node (node (lf 1206980094371930116) (lf 3539327) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 3959873587) (lf 7822347321140702724136) (lf 3959873587) (lf 3959873587)) (node (lf 134704738771155) (lf 107761266884616) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577781943) (lf 115461069619256) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946329107) (lf 1134999476013858856) (lf 1946329107) (lf 1946329107)) (node (lf 66524279136281) (lf 119861129461846) (lf 66524279136281) (lf 66524279136281)) (node (lf 1769632) (lf 8560136003903971360780) (lf 1769632) (lf 1769632)) (node (lf 2105591) (lf 8560136024794692288562) (lf 2105591) (lf 2105591))) (node (node (lf 103914386186381) (lf 16913031292) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581247) (lf 81370236551188) (lf 1581247) (lf 1581247)) (node (lf 66528037642281) (lf 1098959680724140052) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227941) (lf 9002984000946279481426) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3293533) (lf 4765048839) (lf 4765048839)) (node (lf 128104447402121) (lf 92369446043676) (lf 128104447402121) (lf 128104447402121)) (node (lf 130855776895118) (lf 115461539381328) (lf 130855776895118) (lf 130855776895118)) (node (lf 1153054011731837160) (lf 129749620588580) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11611119757) (lf 927831143100301328) (lf 11611119757) (lf 11611119757)) (node (lf 4094058517) (lf 14631141466) (lf 4094058517) (lf 4094058517)) (node (lf 65426781003799) (lf 9002839845076273135624) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056315) (lf 108864805060676) (lf 2056315) (lf 2056315))) (node (node (lf 1677910023) (lf 11544060024) (lf 1677910023) (lf 1677910023)) (node (lf 105565532897448) (lf 981897976518230094) (lf 105565532897448) (lf 105565532897448)) (node (lf 1892547) (lf 972858889278357524) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 7969876246530466807864) (lf 17249050865) (lf 17249050865))) (node (node (lf 778267) (lf 7084252365015470014480) (lf 778267) (lf 778267)) (node (lf 1597507) (lf 6376095780) (lf 1597507) (lf 1597507)) (node (lf 8255283307) (lf 909820588183601188) (lf 8255283307) (lf 8255283307)) (lf 3359031))) (node (node (node (lf 79790579942186610048679940) (lf 3260781) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102815948431499) (lf 113260167282716) (lf 102815948431499) (lf 102815948431499)) (node (lf 118211795902611) (lf 76974940848136) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880243) (lf 828753596270444582) (lf 16577880243) (lf 16577880243))) (node (node (lf 7600842263877932630150) (lf 116561319460888) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11363716799950966112292) (lf 138550679928886) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 66526426865689) (lf 9003074032256896827400) (lf 66526426865689) (lf 66526426865689)) (node (lf 2072701) (lf 13556744266) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252196339615170568) (lf 864793393975787578) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9224227824150620029082) (lf 972852292678778888) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564549) (lf 118757188632596) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 9003074058645175894072) (lf 3350935) (lf 3350935))) (node (node (lf 4362346525) (lf 864770301345923088) (lf 4362346525) (lf 4362346525)) (node (lf 14295801989) (lf 12617244732) (lf 14295801989) (lf 14295801989)) (node (lf 68727060930661) (lf 828760191729549348) (lf 68727060930661) (lf 68727060930661)) (lf 3506497))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 90117) (lf 90117)) (node (lf 12953329821) (lf 9664659472) (lf 12953329821) (lf 12953329821)) (node (lf 12027736550504854511682) (lf 13557555274) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1639378441399517284) (lf 1044932977064558628) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 756683911430455428) (lf 3457393) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8633859947400709554314) (lf 10469965852) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410953375891) (lf 6567707497755597504520) (lf 120410953375891) (lf 120410953375891)) (node (lf 2007157) (lf 9003056034351061729318) (lf 2007157) (lf 2007157))) (node (node (lf 10035172900632860393480) (lf 13087211544) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 65424633258023) (lf 131953878499386) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 666609716838957068) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 753744) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3959660571) (lf 1080966176089964602) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 666609717040283660) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638241477) (lf 6789203541226405904404) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 7969903270327254335548) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3457359) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 100067101294616) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12175328513094792527882) (lf 860288695843356722) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9298240007368016167084) (lf 972880879511109668) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 102265856147496) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133264076869) (lf 1044909887320260616) (lf 51133264076869) (lf 51133264076869)) (node (lf 138554908639444) (lf 115460666966066) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 10403094675) (lf 1135014318951071772) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 116562057658446) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556701) (lf 9395896332) (lf 68725718556701) (lf 68725718556701)) (node (lf 1139548161054703804) (lf 129757942218856) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 33537050976269) (lf 14362894422) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472861) (lf 765693306889125908) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040911047) (lf 846758099980615700) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 972885277826285636) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 14362001432) (lf 22542605918217) (lf 22542605918217)) (node (lf 129755929673868) (lf 108864469598278) (lf 129755929673868) (lf 129755929673868)) (node (lf 1974385) (lf 115454224498724) (lf 1974385) (lf 1974385))) (node (node (lf 10537246859) (lf 1335363) (lf 10537246859) (lf 10537246859)) (node (lf 133603213598867) (lf 864791195556511798) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704738771141) (lf 9127559176) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440295513) (lf 134152767569976) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 83418980732527781374738436) (lf 1409059) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120639529) (lf 14630715482) (lf 8120639529) (lf 8120639529)) (node (lf 876647) (lf 1098955282677727244) (lf 876647) (lf 876647)) (node (lf 2056383) (lf 7969939293626715226162) (lf 2056383) (lf 2056383))) (node (node (lf 6936696433977169445004) (lf 1080981569252753494) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11806208975238779568160) (lf 778276) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282196226605860028456) (lf 972858889547218964) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3211559) (lf 9003074076237361938520) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355786375) (lf 3195235) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962468488) (lf 954857689472204828) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 184723389923344) (lf 1044950569250971730) (lf 184723389923344) (lf 184723389923344)) (node (lf 7852679251) (lf 101166210285606) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301739535) (lf 1134996725959720976) (lf 5301739535) (lf 5301739535)) (node (lf 4094107685) (lf 1080980470345105492) (lf 4094107685) (lf 4094107685)) (node (lf 135804250415303) (lf 7969876220142187741192) (lf 135804250415303) (lf 135804250415303)) (node (lf 8255135803) (lf 13154091076) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 837769597188259894) (lf 14429642899) (lf 14429642899)) (node (lf 67623924949035) (lf 1564767) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990851) (lf 91269397528596) (lf 1990851) (lf 1990851)) (node (lf 2105537) (lf 9002920936257845018680) (lf 2105537) (lf 2105537))) (node (node (lf 1319063) (lf 7084306408210998558736) (lf 1319063) (lf 1319063)) (node (lf 1614019) (lf 860288695038050342) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 12616957988) (lf 16040960235) (lf 16040960235)) (lf 3522871)))) (node (node (node (node (lf 286739) (lf 3162439) (lf 286739) (lf 286739)) (node (lf 1581217) (lf 981863891657768976) (lf 1581217) (lf 1581217)) (node (lf 127008023109831) (lf 778320) (lf 127008023109831) (lf 127008023109831)) (node (lf 132507057873069) (lf 882806686598234148) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 92368641532038) (lf 3195253) (lf 92368641532038) (lf 92368641532038)) (node (lf 130304812884139) (lf 954848890963263516) (lf 130304812884139) (lf 130304812884139)) (node (lf 8929206034056095482002) (lf 666607517010395144) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 107763548586026) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88520417976457) (lf 107213927710748) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855638) (lf 8043744288718243676218) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 846753699786424332) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 118761349382226) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959644171) (lf 12885450816) (lf 3959644171) (lf 3959644171)) (node (lf 68723570860061) (lf 12818939916) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 7969795161945964691476) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 9002956967253887303740) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 11543707672) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772278987) (lf 882810542673657912) (lf 15772278987) (lf 15772278987)) (node (lf 7449960527) (lf 1098981670956531748) (lf 7449960527) (lf 7449960527))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 131403384971407) (lf 113260972589096) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972254741) (lf 6789149491433807593480) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 129754318340146) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 864783498371137576) (lf 14161207443) (lf 14161207443)) (node (lf 3825655849) (lf 13825409102) (lf 3825655849) (lf 3825655849)) (node (lf 12839492372788973043740) (lf 129751768203276) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056863) (lf 7231952437086679138354) (lf 1056863) (lf 1056863))) (node (node (lf 85835946946058649289785356) (lf 16107462768) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1135012671898730652) (lf 860288693830090772) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15503777959) (lf 7748515297854340235284) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 9003056050843736145988) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221601413) (lf 3277145) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 16912449560) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465358) (lf 1062958370959122502) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510992464) (lf 972892974139195428) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731940485) (lf 734172510832263184) (lf 9731940485) (lf 9731940485)) (node (lf 1089973376418857106) (lf 12886310976) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098997070630109380) (lf 7231925392399170682888) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 66528305946681) (lf 12617121852) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 954848892909928580) (lf 113262785298510) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023577) (lf 16912449656) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892581) (lf 828743699055018004) (lf 1892581) (lf 1892581)) (node (lf 1153058960071049406) (lf 9003056040948131495986) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 846763051944411276) (lf 702640708586242064) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806492703664705568800) (lf 107758515421220) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1080992019110461608) (lf 9003056024455457079316) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3309867))) (node (node (node (lf 13355901063) (lf 3342691) (lf 13355901063) (lf 13355901063)) (node (lf 32438747488267) (lf 102265050841116) (lf 32438747488267) (lf 32438747488267)) (node (lf 63228026183699) (lf 1044953867785855064) (lf 63228026183699) (lf 63228026183699)) (node (lf 7718199347) (lf 118758396592166) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745239183) (lf 100066497314840) (lf 11745239183) (lf 11745239183)) (node (lf 7852204069) (lf 11677925422) (lf 7852204069) (lf 7852204069)) (node (lf 1108004270019068054) (lf 945830694713180168) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980598971) (lf 13288210502) (lf 16980598971) (lf 16980598971))) (node (node (lf 13745439023113) (lf 13087719478) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550600218) (lf 74773166325768) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315726437) (lf 101165002326036) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 1062950674377605176) (lf 3219847) (lf 3219847))) (node (node (lf 1269903) (lf 864785696119324688) (lf 1269903) (lf 1269903)) (node (lf 1613893) (lf 891817740988891178) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 655396) (lf 16040943819) (lf 16040943819)) (lf 3506491)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 837755296490422296) (lf 352291) (lf 352291)) (node (lf 963883583311200390) (lf 1564764) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177957) (lf 945857082320945188) (lf 16175177957) (lf 16175177957))) (node (node (lf 5033271307) (lf 3309943) (lf 5033271307) (lf 5033271307)) (node (lf 129754989961386) (lf 864785697729937448) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327403610195) (lf 747672307484622856) (lf 64327403610195) (lf 64327403610195)) (node (lf 112434676557187077582389332) (lf 134151828045866) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 87970662170764) (lf 878304192388087836) (lf 87970662170764) (lf 87970662170764)) (node (lf 135802102669491) (lf 119859653066816) (lf 135802102669491) (lf 135802102669491)) (node (lf 137453652033738) (lf 76971988254732) (lf 137453652033738) (lf 137453652033738)) (node (lf 141304224719085) (lf 134154512400466) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361547) (lf 105564055994432) (lf 10537361547) (lf 10537361547)) (node (lf 8389107741) (lf 909804096918732812) (lf 8389107741) (lf 8389107741)) (node (lf 7047274535) (lf 6936804515414115024916) (lf 7047274535) (lf 7047274535)) (node (lf 3391763) (lf 9002983988851651575868) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2483101701) (lf 3342673) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 1080963973643681816) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906463941) (lf 945863680263340100) (lf 15906463941) (lf 15906463941)) (node (lf 16175194319) (lf 1044942872669356068) (lf 16175194319) (lf 16175194319))) (node (node (lf 1206973497100812292) (lf 3441023) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1071961176664260750) (lf 131952670539816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045589) (lf 97865662087176) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 108863999754296) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 131955623329876) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 9002839847275296391180) (lf 778319) (lf 778319)) (node (lf 974943) (lf 7231970451485188653106) (lf 974943) (lf 974943))) (node (node (lf 85837127663781805736230924) (lf 16912449571) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516155) (lf 105013293219860) (lf 516155) (lf 516155)) (node (lf 66527500754985) (lf 7969903248337021779988) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522847) (lf 1098993765584617552) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3178845) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999369) (lf 981902372551442456) (lf 57728185999369) (lf 57728185999369)) (node (lf 113813078204559) (lf 111057050501194) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192107241) (lf 118753430536228) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 95118293049477) (lf 837759150552727568) (lf 95118293049477) (lf 95118293049477)) (node (lf 3825623061) (lf 13825835086) (lf 3825623061) (lf 3825623061)) (node (lf 1098997070629994644) (lf 6936804508817045258248) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 113643491687329514818043960) (lf 127555966140476) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 116558702747780) (lf 119858311487578) (lf 116558702747780) (lf 116558702747780)) (node (lf 105565532897448) (lf 8855401038958056620110) (lf 105565532897448) (lf 105565532897448)) (node (lf 1876131) (lf 909808493555646484) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 846777891189915704) (lf 8658034801) (lf 8658034801))) (node (node (lf 778273) (lf 954842291477086224) (lf 778273) (lf 778273)) (node (lf 9445602264933595545760) (lf 115455096930340) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131957033566376) (lf 1044926379994693668) (lf 131957033566376) (lf 131957033566376)) (lf 3522863))) (node (node (node (lf 13745036271623) (lf 3178861) (lf 13745036271623) (lf 13745036271623)) (node (lf 102816082665643) (lf 105563585773596) (lf 102816082665643) (lf 102816082665643)) (node (lf 102158438020455122562727954) (lf 1062977062656868447) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662547) (lf 134151559610406) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222791) (lf 107215269134360) (lf 11745222791) (lf 11745222791)) (node (lf 7852236821) (lf 117659958689846) (lf 7852236821) (lf 7852236821)) (node (lf 66526426882133) (lf 9002983960264349253640) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846250171) (lf 134153707094086) (lf 16846250171) (lf 16846250171))) (node (node (lf 48932092846101) (lf 1080963977066709046) (lf 48932092846101) (lf 48932092846101)) (node (lf 138001394393259) (lf 882810539452432392) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852630117) (lf 111060607123476) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 9002983986652628320312) (lf 3293443) (lf 3293443))) (node (node (lf 855771900466610318) (lf 819734305072136208) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 11953940565910645915652) (lf 12819251250) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772246187) (lf 15570108452) (lf 15772246187) (lf 15772246187)) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 1204359) (lf 1204359)) (node (lf 2751766533) (lf 94569274605592) (lf 2751766533) (lf 2751766533)) (node (lf 58829979639883) (lf 15570108511) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177901) (lf 1062950674377408548) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403029131) (lf 3506553) (lf 10403029131) (lf 10403029131)) (node (lf 129754989961356) (lf 95668786282536) (lf 129754989961356) (lf 129754989961356)) (node (lf 51132995624981) (lf 846751500763168776) (lf 51132995624981) (lf 51132995624981)) (node (lf 138554908754148) (lf 103366038880306) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5570256915) (lf 954870333855924252) (lf 5570256915) (lf 5570256915)) (node (lf 135801968418983) (lf 7896134310629814681664) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126020317460381850) (lf 97865930522636) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153060609606975724) (lf 134154915053656) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698111123) (lf 14228414548) (lf 14698111123) (lf 14698111123)) (node (lf 103916399599773) (lf 1044912086343999500) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040927463) (lf 7453331363877431509012) (lf 16040927463) (lf 16040927463)) (node (lf 3408153) (lf 7969903274725300846660) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3277139) (lf 4630618117) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 954868679756480536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15839346884) (lf 1062957271447494724) (lf 15839346884) (lf 15839346884)) (node (lf 16040911055) (lf 972886377069330468) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321394720907) (lf 89619861889040) (lf 86321394720907) (lf 86321394720907)) (node (lf 7718002739) (lf 8855392010868080934952) (lf 7718002739) (lf 7718002739)) (node (lf 119311307530389) (lf 108860778528776) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577650871) (lf 118759604551736) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946361877) (lf 100067102187574) (lf 1946361877) (lf 1946361877)) (node (lf 4362543145) (lf 131955757547606) (lf 4362543145) (lf 4362543145)) (node (lf 2097312) (lf 76971988615180) (lf 2097312) (lf 2097312)) (node (lf 2105583) (lf 9002857882564526833714) (lf 2105583) (lf 2105583))) (node (node (lf 88521223348365) (lf 954876383787122766) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564859) (lf 1044916484390510612) (lf 1564859) (lf 1564859)) (node (lf 108807751488355205487820840) (lf 7969939277134040809492) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260709) (lf 1098993765584699474) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79187223900077411688054791) (lf 3342685) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 128105521160329) (lf 7822176177757792567324) (lf 128105521160329) (lf 128105521160329)) (node (lf 130855776862350) (lf 12818546768) (lf 130855776862350) (lf 130855776862350)) (node (lf 132507124990184) (lf 134148203970596) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 6346382602072256233604) (lf 954870333050617872) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7852236851) (lf 16107536496) (lf 7852236851) (lf 7852236851)) (node (lf 103367511432038939215151126) (lf 7231970428395444469768) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615731) (lf 111063828348996) (lf 8389615731) (lf 8389615731))) (node (node (lf 3691192343) (lf 13087637624) (lf 3691192343) (lf 3691192343)) (node (lf 12886417576) (lf 1135020364117508174) (lf 12886417576) (lf 12886417576)) (node (lf 1892515) (lf 81370034765844) (lf 1892515) (lf 1892515)) (node (lf 2105597) (lf 9002893914660080746552) (lf 2105597) (lf 2105597))) (node (node (lf 188431) (lf 85771570872336) (lf 188431) (lf 188431)) (node (lf 565315) (lf 127550328922148) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 93463857414180) (lf 7315742795) (lf 7315742795)) (lf 3408183))) (node (node (node (lf 9740061023700435124228) (lf 3309933) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129205167038635) (lf 116558702215196) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605361361107) (lf 7231754255613330292744) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315731) (lf 8560118003799113007142) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 117658683621400) (lf 1187857) (lf 1187857)) (node (lf 11363716799950966112276) (lf 954863184614424630) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1549304248486510676) (lf 666609713080860684) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 68727732084829) (lf 129755928952906) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 84628054252200188107210760) (lf 12483584058) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9224227824150619963546) (lf 74773166784520) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564517) (lf 9932865556) (lf 7852564517) (lf 7852564517)) (node (lf 3457287) (lf 7748515319844572790844) (lf 3457287) (lf 3457287))) (node (node (lf 2214797329) (lf 116557896908816) (lf 2214797329) (lf 2214797329)) (node (lf 15369543813) (lf 13154902084) (lf 15369543813) (lf 15369543813)) (node (lf 13429788193594314408036) (lf 846774590507466788) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3522881))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 90119) (lf 90119)) (node (lf 1319069) (lf 138548129792016) (lf 1319069) (lf 1319069)) (node (lf 12027664488512300269574) (lf 13556768842) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1639378441600868452) (lf 1062947375842476068) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 79174032212100) (lf 3482023) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913990596238000266) (lf 138548935098396) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8929206034056162730178) (lf 6789068426640514777096) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867123) (lf 97867943788586) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10035389081661512728588) (lf 138549404860440) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 65424633258007) (lf 12483231802) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398278171) (lf 765688905285795852) (lf 51133398278171) (lf 51133398278171)) (node (lf 68726792364093) (lf 15570108496) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107144219) (lf 102265521111098) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 105012755988492) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443613413) (lf 6936777493816350752788) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 103360267681852) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3490127) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 105564659515416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175328519691862294538) (lf 882810542271004722) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1957999) (lf 103360267517988) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 3391869) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 105564391079976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672078421) (lf 1062924286098178056) (lf 64327672078421) (lf 64327672078421)) (node (lf 2023543) (lf 118759201898546) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 94569275613224) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 117661569302606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1567320846287716436) (lf 118756651761676) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1153060609204256956) (lf 134155988795496) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 51129237020685) (lf 14631067738) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100905906333) (lf 12819005460) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040911015) (lf 8560136008302017871892) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 9002983993249698086980) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3178841) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 14630469656) (lf 57727112241189) (lf 57727112241189)) (node (lf 15839297676) (lf 108858027245638) (lf 15839297676) (lf 15839297676)) (node (lf 62129856946281) (lf 118753162035236) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11610988683) (lf 113260637044803) (lf 11610988683) (lf 11610988683)) (node (lf 837769598262853778) (lf 100067101835318) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311307415701) (lf 127552476479496) (lf 119311307415701) (lf 119311307415701)) (node (lf 70926621122649) (lf 107764756545596) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 117108525670547) (lf 1409187) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639513) (lf 138553095848026) (lf 8120639513) (lf 8120639513)) (node (lf 942183) (lf 765693303332306964) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 8707809056576439468082) (lf 2023663) (lf 2023663))) (node (node (lf 720662262378037388) (lf 117660831383638) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11806492703664705601592) (lf 105015708942372) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 132506789404841) (lf 9002983966861419020308) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309863) (lf 1099008059235991644) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3228003) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468488) (lf 1135001674567352348) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1513271052884099088) (lf 1062964968028889170) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7852679219) (lf 103365233573926) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 92369915805720) (lf 5301985295) (lf 5301985295)) (node (lf 4094107669) (lf 116559776251988) (lf 4094107669) (lf 4094107669)) (node (lf 119311441649815) (lf 9002893888271801679880) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599027) (lf 127556503011396) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 864791194952532022) (lf 12282159239) (lf 12282159239)) (node (lf 67623924883483) (lf 127556167467103) (lf 67623924883483) (lf 67623924883483)) (node (lf 1990819) (lf 6936723450620822208532) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 945857082321141816) (lf 3162371) (lf 3162371))) (node (node (lf 1319055) (lf 92368640737296) (lf 1319055) (lf 1319055)) (node (lf 1630403) (lf 12819185706) (lf 1630403) (lf 1630403)) (node (lf 16846266603) (lf 13153894436) (lf 16846266603) (lf 16846266603)) (lf 3359035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 756690501989793816) (lf 1335331) (lf 1335331)) (node (lf 118211393151111) (lf 14093639762) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980484331) (lf 891813885987192868) (lf 16980484331) (lf 16980484331))) (node (node (lf 92368641532036) (lf 3277173) (lf 92368641532036) (lf 92368641532036)) (node (lf 130303739125901) (lf 8043744272225569259548) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 7748299118475156291592) (lf 1744981) (lf 1744981)) (node (lf 8389599349) (lf 11409162282) (lf 8389599349) (lf 8389599349))) (node (node (lf 720655664502898824) (lf 819744752848519196) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 113262583201856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 909804095509135372) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245805) (lf 14093615186) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107389979) (lf 13087801408) (lf 6107389979) (lf 6107389979)) (node (lf 4362575901) (lf 9396019212) (lf 4362575901) (lf 4362575901)) (node (lf 7449944167) (lf 8560090972305744085012) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 972880879779774524) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3244369) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 864791188308672536) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893197963) (lf 1098979471933300792) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 945863679390810148) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944059559947) (lf 3539325) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403384938639) (lf 116559507521576) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610133) (lf 6936723444023752441864) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147447) (lf 134152364916786) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 11274616867) (lf 12013756563) (lf 12013756563)) (node (lf 3825655833) (lf 138552290541646) (lf 3825655833) (lf 3825655833)) (node (lf 1567320846287667228) (lf 134149814779916) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 1007735) (lf 828760193340211250) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280084) (lf 16107044931) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9298023808194401632412) (lf 882810540257738772) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9076870068535266164902) (lf 7969876226739257507860) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359007) (lf 9003074065242245660740) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 31338833158153) (lf 963883575726948376) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929432590) (lf 111063492853834) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323242064) (lf 115454895603748) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 95118293082253) (lf 756694357259911184) (lf 95118293082253) (lf 95118293082253)) (node (lf 8929061901273685835922) (lf 954868685662224448) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 972894631594852500) (lf 7453286321284087955464) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 66527500640313) (lf 115461338054716) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 116558702747794) (lf 116561320181844) (lf 116558702747794) (lf 116558702747794)) (node (lf 66524279021593) (lf 8043735292514105196622) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925349) (lf 846758097832935444) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 7231970454783723536440) (lf 8658067577) (lf 8658067577))) (node (node (lf 846764701413179532) (lf 819734300642705424) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115557171361) (lf 108858027065380) (lf 106115557171361) (lf 106115557171361)) (node (lf 1080992019110461608) (lf 11140382756) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3326251))) (node (node (node (lf 13356032135) (lf 3178857) (lf 13356032135) (lf 13356032135)) (node (lf 58827831894059) (lf 8855274910680699322396) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020456222141603906) (lf 1062968266563772504) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 111830139851395719213236274) (lf 11140825126) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13892722831) (lf 107214597963800) (lf 13892722831) (lf 13892722831)) (node (lf 7852204053) (lf 138550143057966) (lf 7852204053) (lf 7852204053)) (node (lf 1108004270018969750) (lf 9002956938666584981512) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16846315739) (lf 13288308806) (lf 16846315739) (lf 16846315739))) (node (node (lf 48929945346057) (lf 954870335600754742) (lf 48929945346057) (lf 48929945346057)) (node (lf 103916399648939) (lf 860280996443275272) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852597349) (lf 103364025614356) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 1098979471933440056) (lf 3227907) (lf 3227907))) (node (node (lf 1564827) (lf 11543904272) (lf 1564827) (lf 1564827)) (node (lf 1459221260487139394) (lf 105014769614890) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040943787) (lf 14093533220) (lf 16040943787) (lf 16040943787)) (lf 3522875)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 864776894657298456) (lf 1368227) (lf 1368227)) (node (lf 1035941177349128326) (lf 778332) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507057823917) (lf 972878680487821348) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2885902347) (lf 3375481) (lf 2885902347) (lf 2885902347)) (node (lf 129753983303820) (lf 11544100904) (lf 129753983303820) (lf 129753983303820)) (node (lf 48933972369429) (lf 765686706262540296) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664576213) (lf 7969822195638356869162) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87970662170760) (lf 864780749122306076) (lf 87970662170760) (lf 87970662170760)) (node (lf 101717107859607) (lf 131954281152576) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410617757850) (lf 1098955282677268492) (lf 120410617757850) (lf 120410617757850)) (node (lf 141304224719037) (lf 14496268376) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12550643867) (lf 1135012670153392192) (lf 12550643867) (lf 12550643867)) (node (lf 106115557187757) (lf 945832893937762316) (lf 106115557187757) (lf 106115557187757)) (node (lf 7986798663) (lf 828743700665794580) (lf 7986798663) (lf 7986798663)) (node (lf 3227925) (lf 1044938474623041596) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630585349) (lf 3162451) (lf 4630585349) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 100063611633688) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13624713357) (lf 972885278027612228) (lf 13624713357) (lf 13624713357)) (node (lf 16175194287) (lf 1062957271447273508) (lf 16175194287) (lf 16175194287))) (node (node (lf 1206980094371930122) (lf 3473791) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1071961176664227982) (lf 11275272232) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135043605) (lf 101164197019656) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 111063023042616) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 981877088682983464) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 14228062292) (lf 66524816023607) (lf 66524816023607)) (node (lf 17248755873) (lf 7231970430594467725324) (lf 17248755873) (lf 17248755873)) (node (lf 115457138689183988937637950) (lf 846774591849726002) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86322065875085) (lf 16912769148) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 945837291984273428) (lf 516151) (lf 516151)) (node (lf 66528037642341) (lf 945837291111841812) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178789) (lf 134148203970640) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764803079) (lf 3244381) (lf 4764803079) (lf 4764803079)) (node (lf 101716168335497) (lf 119854821228568) (lf 101716168335497) (lf 101716168335497)) (node (lf 130855776895174) (lf 1044946171204460618) (lf 130855776895174) (lf 130855776895174)) (node (lf 141303419347177) (lf 1062968266563715108) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10537246853) (lf 864780748316999696) (lf 10537246853) (lf 10537246853)) (node (lf 7852204083) (lf 14228488276) (lf 7852204083) (lf 7852204083)) (node (lf 1761367) (lf 7231952413996934955016) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445145505848) (lf 129754989428796) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237015) (lf 119859855065178) (lf 1237015) (lf 1237015)) (node (lf 12886417590) (lf 963883578008715342) (lf 12886417590) (lf 12886417590)) (node (lf 1925351) (lf 81369229459476) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 8560136028093227171896) (lf 8658034753) (lf 8658034753))) (node (node (lf 221207) (lf 79172890460176) (lf 221207) (lf 221207)) (node (lf 1153027620231151776) (lf 118753631862820) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925227) (lf 11408850980) (lf 1925227) (lf 1925227)) (lf 3375413))) (node (node (node (lf 13745036271621) (lf 3195245) (lf 13745036271621) (lf 13745036271621)) (node (lf 96218878664843) (lf 7822284264148849655836) (lf 96218878664843) (lf 96218878664843)) (node (lf 120410953392339) (lf 5460866824533992112136) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662515) (lf 6936777503711955402790) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706439) (lf 1335320) (lf 13892706439) (lf 13892706439)) (node (lf 7852040213) (lf 131953610063926) (lf 7852040213) (lf 7852040213)) (node (lf 48934106603545) (lf 1098953083654471688) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846119099) (lf 13556645962) (lf 16846119099) (lf 16846119099))) (node (node (lf 48932092846089) (lf 100066497855542) (lf 48932092846089) (lf 48932092846089)) (node (lf 7010609527555859234970) (lf 891817738707189768) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315693637) (lf 9932767252) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 1098979471933538360) (lf 3318163) (lf 3318163))) (node (node (lf 2214830105) (lf 837748703581650960) (lf 2214830105) (lf 2214830105)) (node (lf 11953940565910645915652) (lf 12819300408) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941613) (lf 15838576676) (lf 1941613) (lf 1941613)) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3260747) (lf 1335431) (lf 1335431)) (node (lf 10773348921001831055364) (lf 864783491727163416) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 50033081278475) (lf 15839256684) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980484325) (lf 1098979471933243428) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476770955) (lf 3539321) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 7084369471799921393704) (lf 1433647) (lf 1433647)) (node (lf 64327135158341) (lf 882780298319003656) (lf 64327135158341) (lf 64327135158341)) (node (lf 138554908754132) (lf 107764085456946) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 5570453523) (lf 963877533110681628) (lf 5570453523) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 8043708263219759530048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605909) (lf 101164465455116) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345131196) (lf 15570108508) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12550627467) (lf 14227767363) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021037) (lf 1062926485121916940) (lf 139100906021037) (lf 139100906021037)) (node (lf 16577798375) (lf 846758099175309332) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 7969939303522319876164) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3342675) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 105561169854488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13557596300) (lf 1098986074036666436) (lf 13557596300) (lf 13557596300)) (node (lf 16040911023) (lf 111056043720740) (lf 16040911023) (lf 16040911023))) (node (node (lf 95117487743115) (lf 13087637539) (lf 95117487743115) (lf 95117487743115)) (node (lf 102816619585683) (lf 954855488033030184) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470319301) (lf 9127460872) (lf 134704470319301) (lf 134704470319301)) (node (lf 1112522164304265398) (lf 12348784696) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 46731190542357) (lf 107214598930486) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543129) (lf 14362280022) (lf 4362543129) (lf 4362543129)) (node (lf 17181638816) (lf 945832893736435724) (lf 17181638816) (lf 17181638816)) (node (lf 2105535) (lf 7969876243231931924530) (lf 2105535) (lf 2105535))) (node (node (lf 103914654638229) (lf 963886881576763476) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564855) (lf 1062930883168428052) (lf 1564855) (lf 1564855)) (node (lf 13282160193960349040680) (lf 945837291782946836) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309861) (lf 9003074072938827055186) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 101166412513416) (lf 8855193845887406506012) (lf 101166412513416) (lf 101166412513416)) (node (lf 1071970524325265550) (lf 134153237332048) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 140753663541484) (lf 1062977062656868388) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1171471) (lf 963859940119330832) (lf 1171471) (lf 1171471)) (node (lf 3422855189) (lf 1409144) (lf 3422855189) (lf 3422855189)) (node (lf 103367511432038939215052822) (lf 8560136001704948105224) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615723) (lf 13153992772) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838675991) (lf 138550009159804) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 981902374564741206) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 1044916484390027284) (lf 1990891) (lf 1990891)) (node (lf 17249050817) (lf 891813886658396216) (lf 17249050817) (lf 17249050817))) (node (node (lf 778263) (lf 7822122127965194256400) (lf 778263) (lf 778263)) (node (lf 581699) (lf 129755190755364) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 972870983906312228) (lf 7315742763) (lf 7315742763)) (lf 3424567))) (node (node (node (lf 9740061028098481635332) (lf 3342701) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 129205167055019) (lf 117658213859356) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410819158163) (lf 9002641686692668473352) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315699) (lf 7231970444888118886438) (lf 16846315699) (lf 16846315699))) (node (node (lf 9346855575561) (lf 117660831105048) (lf 9346855575561) (lf 9346855575561)) (node (lf 11363716797751540088852) (lf 105565599039546) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 14564384981) (lf 81373255860236) (lf 14564384981) (lf 14564384981)) (node (lf 70926889558109) (lf 134153975529546) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 84628054252200188107194376) (lf 13087752250) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9224227823600260169882) (lf 1044909887320743944) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6778560549) (lf 127553281785876) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 7969876248729490063420) (lf 3178761) (lf 3178761))) (node (node (lf 4362346521) (lf 117657408552976) (lf 4362346521) (lf 4362346521)) (node (lf 1026937276495052932) (lf 13154115652) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13429788193594314408036) (lf 882803388063301668) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3547567))))) (node (node (node (node (node (lf 155655) (lf 3293509) (lf 155655) (lf 155655)) (node (lf 12953329809) (lf 8043735258429244735504) (lf 12953329809) (lf 12953329809)) (node (lf 12027736546106338197510) (lf 655423) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104396091627) (lf 1098976173398310948) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 756683911430455428) (lf 3539313) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8633913991695749628042) (lf 8043708243428550230044) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929188018558074372242) (lf 6936642379230459625480) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121131123) (lf 101166478721066) (lf 8121131123) (lf 8121131123))) (node (node (lf 10035389081661512728584) (lf 756694358065217564) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 65424633159703) (lf 138550948364346) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626072694811) (lf 9395535884) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672658419772) (lf 15838576720) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3959644179) (lf 1135009371618508858) (lf 3959644179) (lf 3959644179)) (node (lf 4094124061) (lf 860280996711710732) (lf 4094124061) (lf 4094124061)) (node (lf 15906676933) (lf 7231925398996240449556) (lf 15906676933) (lf 15906676933)) (node (lf 3244301) (lf 1098981670956695612) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3539279) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 1409048) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385788735498) (lf 882803389875388466) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 1044938474622779428) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624500363) (lf 3416479) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 7822284270745919422504) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133264076821) (lf 1098953083654012936) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147507) (lf 11946131506) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161191059) (lf 819747502097350696) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 119860592590926) (lf 1515577) (lf 1515577)) (node (lf 1567303803656110108) (lf 9395994636) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 1056887) (lf 134156257230956) (lf 1056887) (lf 1056887))) (node (node (lf 51131384569877) (lf 14631329882) (lf 51131384569877) (lf 51131384569877)) (node (lf 864795044787617948) (lf 9932890132) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16577781959) (lf 8707709960891962720276) (lf 16577781959) (lf 16577781959)) (node (lf 3473693) (lf 1098986069003305028) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221568645) (lf 3211609) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174537) (lf 16107044888) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 1044943972181205062) (lf 1695823) (lf 1695823)) (node (lf 62129856913489) (lf 6174670884) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 86321394720901) (lf 89619861536784) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089973376620322978) (lf 864793394579767354) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134704738771093) (lf 129751499767816) (lf 134704738771093) (lf 134704738771093)) (node (lf 66528306077785) (lf 108864268189756) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 117108525670533) (lf 1597612) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953443865) (lf 16107110512) (lf 35737953443865) (lf 35737953443865)) (node (lf 942187) (lf 9932406804) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 972875382221635634) (lf 2023615) (lf 2023615))) (node (node (lf 846764701413228692) (lf 119857707155546) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 96718788228421268288241696) (lf 105015977410596) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132506789388457) (lf 1062930883168403476) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326247) (lf 9003074085033454960744) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3260771) (lf 13355835527) (lf 13355835527)) (node (lf 127555698237576) (lf 7822203199355556839452) (lf 127555698237576) (lf 127555698237576)) (node (lf 184725470322704) (lf 1098993770618060882) (lf 184725470322704) (lf 184725470322704)) (node (lf 7986896979) (lf 107763280150566) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731956875) (lf 11544059928) (lf 9731956875) (lf 9731956875)) (node (lf 7852236857) (lf 1135023665873649748) (lf 7852236857) (lf 7852236857)) (node (lf 1108004270019068102) (lf 9002920909869565952008) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16980599019) (lf 129755526299716) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 878307492667850806) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665770) (lf 860268901815189512) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8929278100447367282850) (lf 93468420816916) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 972878680488017976) (lf 3187075) (lf 3187075))) (node (node (lf 1564833) (lf 7822176171160722800656) (lf 1564833) (lf 1564833)) (node (lf 1663171) (lf 11409285162) (lf 1663171) (lf 1663171)) (node (lf 15906726091) (lf 13288128548) (lf 15906726091) (lf 15906726091)) (lf 3391803)))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 94568469200920) (lf 303139) (lf 303139)) (node (lf 127007486173319) (lf 14497079384) (lf 127007486173319) (lf 127007486173319)) (node (lf 15906726061) (lf 909828284765110308) (lf 15906726061) (lf 15906726061))) (node (node (lf 1138699) (lf 3342709) (lf 1138699) (lf 1138699)) (node (lf 130304812884109) (lf 9298239962830412316700) (lf 130304812884109) (lf 130304812884109)) (node (lf 51133264076883) (lf 666607517815701512) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121131093) (lf 118758665027626) (lf 8121131093) (lf 8121131093))) (node (node (lf 720655664502898824) (lf 878301993364799516) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107957927) (lf 116561118134336) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 945832893064970252) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245757) (lf 127557442535506) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85232590957988797898440714) (lf 927847087293972544) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8389140541) (lf 846753702135431180) (lf 8389140541) (lf 8389140541)) (node (lf 7986815079) (lf 8707664924895688933396) (lf 7986815079) (lf 7986815079)) (node (lf 3490065) (lf 8560262131081817030716) (lf 3490065) (lf 3490065)))) (node (node (node (lf 872488965) (lf 3260753) (lf 872488965) (lf 872488965)) (node (lf 100616656707719) (lf 12214255640) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772377291) (lf 1098983324787834936) (lf 15772377291) (lf 15772377291)) (node (lf 16175194347) (lf 972885277557686308) (lf 16175194347) (lf 16175194347))) (node (node (lf 15944059559941) (lf 3359103) (lf 15944059559941) (lf 15944059559941)) (node (lf 855780147877691534) (lf 117659019165736) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045637) (lf 8560036922513145774088) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986667575) (lf 103366441533496) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 11275624488) (lf 14161240211) (lf 14161240211)) (node (lf 8120639543) (lf 117661971955796) (lf 8120639543) (lf 8120639543)) (node (lf 778331) (lf 6936804511016068513804) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 7969822200036403380274) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736280076) (lf 1335416) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135012671898615964) (lf 882786897200971796) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1908841) (lf 882786896999645204) (lf 1908841) (lf 1908841)) (node (lf 3440927) (lf 9002983996548232970314) (lf 3440927) (lf 3440927)))) (node (node (node (lf 882786900221427845) (lf 3391835) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 57728185999397) (lf 981897974504865816) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644899552838074382) (lf 945866978798223434) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577380161132323209296) (lf 1062964968028782628) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10537279629) (lf 94568939913232) (lf 10537279629) (lf 10537279629)) (node (lf 4094107699) (lf 105564659974208) (lf 4094107699) (lf 4094107699)) (node (lf 1098997070630109332) (lf 801715505831755784) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 113643749955258445950943288) (lf 118759872987196) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 116558232961156) (lf 117659288232022) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115288719529) (lf 954876378753957966) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990885) (lf 882786895388770324) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 846777890384609336) (lf 8658067569) (lf 8658067569))) (node (node (lf 270363) (lf 864770297587499024) (lf 270363) (lf 270363)) (node (lf 141300197728441) (lf 111063492804644) (lf 141300197728441) (lf 141300197728441)) (node (lf 128108541542568) (lf 828753594659684388) (lf 128108541542568) (lf 128108541542568)) (lf 3359023))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736874783047434250) (lf 837755300651417628) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102157552558725185994768402) (lf 127550328922204) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577896691) (lf 127554489745446) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 102265520603160) (lf 11745222795) (lf 11745222795)) (node (lf 4093943829) (lf 7822284278442500816950) (lf 4093943829) (lf 4093943829)) (node (lf 1108003719927611542) (lf 8560262102494514708488) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16846315707) (lf 127556637229126) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759285257) (lf 981884785264377910) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648923) (lf 12818907144) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047258181) (lf 107762072190996) (lf 7047258181) (lf 7047258181)) (node (lf 3252619) (lf 945857082992246840) (lf 3252619) (lf 3252619))) (node (node (lf 1237135) (lf 1135001673762045968) (lf 1237135) (lf 1237135)) (node (lf 1459212463387459588) (lf 93464864456746) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16846250187) (lf 14496235556) (lf 16846250187) (lf 16846250187)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 10469212184) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 15570108479) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980517101) (lf 101161244229668) (lf 16980517101) (lf 16980517101))) (node (node (lf 5033517067) (lf 3424633) (lf 5033517067) (lf 5033517067)) (node (lf 1062952877763674252) (lf 954857690277511208) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 51132995625029) (lf 9127100424) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664461525) (lf 9002983978956046925866) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 87970662154376) (lf 10940022812) (lf 87970662154376) (lf 87970662154376)) (node (lf 135802102669479) (lf 12885884992) (lf 135802102669479) (lf 135802102669479)) (node (lf 137453652033690) (lf 91268860657676) (lf 137453652033690) (lf 137453652033690)) (node (lf 141304224653501) (lf 127557845188696) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698127515) (lf 13825761358) (lf 14698127515) (lf 14698127515)) (node (lf 106115557187741) (lf 972854491702034444) (lf 106115557187741) (lf 106115557187741)) (node (lf 7986798631) (lf 9002839851673342902292) (lf 7986798631) (lf 7986798631)) (node (lf 3293461) (lf 1098981670956793916) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 3195219) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 12482723864) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15906463885) (lf 107758515617860) (lf 15906463885) (lf 15906463885)) (node (lf 16040943823) (lf 1098986069003108388) (lf 16040943823) (lf 16040943823))) (node (node (lf 1206980094170578948) (lf 3506559) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1466419) (lf 138549740404776) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 103363220307976) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781975) (lf 12348686392) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677893651) (lf 92369916461096) (lf 1677893651) (lf 1677893651)) (node (lf 31339772715033) (lf 138552693194836) (lf 31339772715033) (lf 31339772715033)) (node (lf 2097368) (lf 846753701128798220) (lf 2097368) (lf 2097368)) (node (lf 2105595) (lf 7969840214434912895026) (lf 2105595) (lf 2105595))) (node (node (lf 103914386186389) (lf 16912449603) (lf 103914386186389) (lf 103914386186389)) (node (lf 516143) (lf 972858889748545556) (lf 516143) (lf 516143)) (node (lf 66527500738601) (lf 81370035126292) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195173) (lf 972892974407680082) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617434119) (lf 3277149) (lf 2617434119) (lf 2617434119)) (node (lf 128105521160359) (lf 6862945485923151052828) (lf 128105521160359) (lf 128105521160359)) (node (lf 113813011087502) (lf 1062960569982378058) (lf 113813011087502) (lf 113813011087502)) (node (lf 1153054011731837160) (lf 1098997064119549988) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11610988677) (lf 10939924496) (lf 11610988677) (lf 11610988677)) (node (lf 4094058533) (lf 14362706006) (lf 4094058533) (lf 4094058533)) (node (lf 48934106587207) (lf 8560117987306438590472) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955257345633878072) (lf 134153036005436) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1677910035) (lf 131952939393136) (lf 1677910035) (lf 1677910035)) (node (lf 12416630952) (lf 9298122896727891165262) (lf 12416630952) (lf 12416630952)) (node (lf 1990887) (lf 945837291111481364) (lf 1990887) (lf 1990887)) (node (lf 8657969217) (lf 9002857885863061717048) (lf 8657969217) (lf 8657969217))) (node (node (lf 221199) (lf 6198808649475800924176) (lf 221199) (lf 221199)) (node (lf 1153027620231119008) (lf 12818546724) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449976939) (lf 828755793682972708) (lf 7449976939) (lf 7449976939)) (lf 3424565))) (node (node (node (lf 22541666230281) (lf 3244397) (lf 22541666230281) (lf 22541666230281)) (node (lf 129204361732267) (lf 8855301932278463594524) (lf 129204361732267) (lf 129204361732267)) (node (lf 133605092925651) (lf 630578717038575624) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880275) (lf 6936804525309719674918) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892968591) (lf 1597464) (lf 13892968591) (lf 13892968591)) (node (lf 11363464596172407341076) (lf 12214796342) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 66526426882073) (lf 9003056017858387312648) (lf 66526426882073) (lf 66526426882073)) (node (lf 9298289549712696230074) (lf 118760812511306) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054252200188107210772) (lf 1135007172595253302) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150620029098) (lf 909801897895477256) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693605) (lf 115458653700116) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 8707908139066776682552) (lf 3326211) (lf 3326211))) (node (node (lf 2214830097) (lf 105562780467216) (lf 2214830097) (lf 2214830097)) (node (lf 15369674949) (lf 12819333180) (lf 15369674949) (lf 15369674949)) (node (lf 68727060930667) (lf 16375513124) (lf 68727060930667) (lf 68727060930667)) (lf 3473729)))) (node (node (node (node (lf 1597575) (lf 3293515) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 11274616856) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063694914) (lf 15838576735) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15906676909) (lf 882808885621522468) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (node (lf 25841409253391) (lf 100066832859176) (lf 25841409253391) (lf 25841409253391)) (node (lf 46734814781461) (lf 909801896485879816) (lf 46734814781461) (lf 46734814781461)) (node (lf 134706416615636) (lf 111062620389426) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 82814444134824463330082835) (lf 89620667629596) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653869361651925158) (lf 954868682172563520) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398294557) (lf 103363488743436) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606975676) (lf 15838576732) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698373275) (lf 14228676692) (lf 14698373275) (lf 14698373275)) (node (lf 106115557073053) (lf 105013292859412) (lf 106115557073053) (lf 106115557073053)) (node (lf 15638257863) (lf 7748479269057321205780) (lf 15638257863) (lf 15638257863)) (node (lf 3490073) (lf 945863680062013508) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 13825064984) (lf 1384489) (lf 1384489)) (node (lf 129755929673868) (lf 909835989198389318) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040714415) (lf 972888576092618788) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731940491) (lf 11544059971) (lf 9731940491) (lf 9731940491)) (node (lf 133603213631667) (lf 9298113868637915480104) (lf 133603213631667) (lf 133603213631667)) (node (lf 117112149942421) (lf 115457848393736) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528440393833) (lf 127555697705016) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5704458261) (lf 102266125443130) (lf 5704458261) (lf 5704458261)) (node (lf 8120705081) (lf 138552827412566) (lf 8120705081) (lf 8120705081)) (node (lf 843877) (lf 9002956940865608237068) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 9002893911361545863218) (lf 2056439) (lf 2056439))) (node (node (lf 103914654638221) (lf 1135023667417153620) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564847) (lf 105014769303588) (lf 1564847) (lf 1564847)) (node (lf 13282196222757368004648) (lf 8707809040083765051412) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326245) (lf 1098997064119582808) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 10134560903) (lf 10134560903)) (node (lf 127555698237606) (lf 837764099160358940) (lf 127555698237606) (lf 127555698237606)) (node (lf 62127843434513) (lf 972892974609006674) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541480) (lf 1099005860212703268) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1140973575) (lf 981874338628845584) (lf 1140973575) (lf 1140973575)) (node (lf 7852154917) (lf 16912842876) (lf 7852154917) (lf 7852154917)) (node (lf 119311441748167) (lf 9002857859474782650376) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615707) (lf 115461874925636) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838921751) (lf 11678277678) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487979) (lf 9298140915524447191126) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925315) (lf 1062930883167944724) (lf 1925315) (lf 1925315)) (node (lf 2105585) (lf 909828285167910968) (lf 2105585) (lf 2105585))) (node (node (lf 86441664369572614215221262) (lf 702640714760290320) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 614467) (lf 129749620613156) (lf 614467) (lf 614467)) (node (lf 7449960491) (lf 11945787428) (lf 7449960491) (lf 7449960491)) (lf 3473719))) (node (node (node (lf 92918464454791) (lf 3285391) (lf 92918464454791) (lf 92918464454791)) (node (lf 6862972516324592599178) (lf 119857237147676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 133604958691475) (lf 666607514057605128) (lf 133604958691475) (lf 133604958691475)) (node (lf 16309182643) (lf 8560136018197622521894) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898505) (lf 131952334995480) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499191) (lf 8855301948771138011194) (lf 1499191) (lf 1499191)) (node (lf 14564376788) (lf 666609716033650700) (lf 14564376788) (lf 14564376788)) (node (lf 68727329366109) (lf 14093533264) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269787) (lf 927843788759089210) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 1062924286098661384) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 129752305074196) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 8560172059089269456956) (lf 3211529) (lf 3211529))) (node (node (lf 4362346513) (lf 119856431841296) (lf 4362346513) (lf 4362346513)) (node (lf 1630279) (lf 13289119814) (lf 1630279) (lf 1630279)) (node (lf 1639371844329750628) (lf 97861903990820) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p27682 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x122e1f4848a846b085411a441787ca105a18ec3bd06390c861de8320859b086416642c784320b1a165c21905950a1e10b8286882b0f9420a441187ca1042209c3e5082512261f4848887a70ee41e950ad842e42b2828c21920a140761de901ca1e7160434d50f18c6a197a877c11500ca08e23cec8990f3943b66fb86ff1be143ae0938150a1d300fc1f950e78aae1a6a421c85f10851f7644c87dca1cb06540e150e38c0e18442b342ad8e960ab40f940ef81e603bc01543f387b60fca870cd7b1da2068c69350dfa1be124c25684a91b55437e86f84a1093a36b286fcdbb096a3e7286ec6e90e3d121e1f48486a1b712847cf50d98afe173a3d5c7fd0f55435e375837687fb011c1fe50d58b42173a869c6310c5e159a44bc899112d43462d085caa19f37247d3849f1f75433639c873f0e35121e33f8486a19736a47c5849f1f01121e0988486a193292403b8a02a18f0f9c2f9856686f30eec1bc47cd8fde1f32862c1270911430e00b801f010543068608497091e38ba860ce4b094638b2584c5a90b4a1d2a545ca8b16120e0c58f50bf87d2049c24350bd8dd60de2829c75920a542ee1f484868f0321743c050b9808a022285bc3e50b3e105285ac2150b4208da859c0e1054919a62cb866906061524113877910d50dee1dd837aa1630eec375837aa15f06540e450ad8be6029c14250ab8e9a1a3438450a98402033408942b5877e0ad2853c56f0b7d429631e86390acd0fbe1ed83eea147084c048827087af1d8c1eb50a18ade0fca43bc5dd0426024443b82710f921e1284fccb50202347284ecd6b196a05c475d509b8e9e1c2284cc3bb0ce219d41be50978426025c13850958d3a19cc26643f58aea0fd2403c85d100d1e5e42e8796a127161438c869a99d733ac259849b19d933ae67584a119e942462aa85570ded2aa62d58aa8a11f05040d6508d81da1162845c3b90ec6082c1e950898ec614ea843c76304160f52842c629076e0384151508381d6044a840c75d07a941fe3a883c6a0fb081c1ea507b87b615d41f84877812221da833c20920cd045e3b1907a8223045c0f28110a0f7082c29e4fada0f615ec2bb8faca0f738d42b98e36a0f337941218e66a0ef04c4245430b876a0c2a3bfc77f100141d601a83f0a0e70c3c55442c180563fc41608320a0e31fc43e7c8b10f9d41be0f381f1021d41b66a382431ac51e9645387a4a0d71b9c3728566a0d3081c833c0eb022941966f58e69048632f211cc21504712aa610a8aa8a0c70ee41eb50618b02172a82fc6e90e4141760c2850a8e4b03dc392505b8dda11ec28b5059840e045282bc6e3031a0da282ac3bb0de6414e317874aa0a319fc09882c8839b19bc34f41cb839607840e650318a9240c4301504f8b320164204504d8486412e7ef807b20931edc3bfc8a10efd411e31a865ca08b07040a450438dd61d2a820c7590e3540fe81187b8a07b1ba438d503b8342052241fc83f11621e6281cc2511fbd40de37f860290ef00bc08080b28edf1dbc43b85fea06b1d9c3ff50338a9240c6439889f10c140be07d8084a05b1924815c5db0bfd40a62ee85fea04f0fc430190259006408e4488876a04306fc08580daa03f0b7c7b9501d8d7605a41904817902e227c3ff501b80320044042421d8076084c2be821ca03315e401f84b507e9405e32a86530e95405635d816909d5404e40b889f0f0940460d280b8a01f0574355817b0daa40363cf885f1135402e263814ca01318cc32e500783ca078c15a87450645181631a82b482a71ba428b414d82a6004c0a6408d813a036a045c08d001e022a300c6050a821802330cfeb0291196e32d873b0cc140162ed8602a007150c2de4feb824604840f947258c7e1162159c3bf05651c8e39187370e491f1e10c8fea8ef31de43e3481390ba204a800c7350c9e22bc45888809017227c40b47678ece202a3e4c89f0f913ffe40688189ff717747fd483b81b600840a447718ee220ea437c591080d1dae3b5886e8a8b16fc2a28692901b1dac4064ffd9036224441c4ffb90e6180a7fcc817113e21ca40fc74f0c9d1f0e45087c2855f0efc15747758eea207a7fbc4c51fe91f0644f87c09feb0f8c1fe4ff3824e12ec0a8478d910a1e320b3c16302ce00aa7f8c16502c200aa1eac3b907a93fbe3748fed832e145a578c0e1020d2aa6036823a954310a422c43c987620f2254ec12505911a8e03f808100551a76351854f0d3928f651e833f06520cec5504a3d947a2bc41958aa8947b0cbc1a18a9c945b3fb451e8345065e28b251ecfed15e20cb451e4fed867e0ca419e8a349fd7049433a82c89fd3078c0f481c89fcf06540c98fda9fcb085400f855904793f8e18783549fbf083c10e4fd7842a155c15f823c9e633cc47ef8fd69e5b3cb47f182cf05c637fa7f1cf3505a238827efcfdf1c560b4479d4f319e620b9c16782e31c0d3f667ec82e705c637da7f0c73d0e6e06541bc4fdf85aa0bac6fd4fdd9bc60b7c74d4fd79e623f5a7edc1250056158c1654f319e620b6c1788df89e63387416b8f309fb337841788ec29faf382479482df1ead3f5676a86491da53f4e19e833f12053cb67968e1105ae3d3a7e8c06500d207ca7e7c737033e145a7e6c04902a13f2e24884a31b793f267e48fcb005e00cc67d4fcb9f9231fc01c8c749f9300c401b803d18ed) (ReplayFast.packedGroup 6 0xae418587e310cd46d624584d0a36703bc15a51b187d20f9c28a51af81ee0ad28d6c045010a46ae00d8148a35310a439b873b0a32469e0f58458a3330d3c83187390e7646628d2c7ab035d468e3d487eaa3431e743bd519f84720c8a046c0490119467602480daa33709d4159514b84520ac4157874522954566226844b0b224564212519984520ad48a5c1ef06453f3e0cf914b1f9d465e23a9014a32b16ac0368416a2430e54890519384e641d607b907483031e2c4044139827206028c8c76b100144ce89983caa31f0114808802aa31b3e4c6d084b51ef9462e0f58114a3131e743fa83caa30f13247fa5185824a053a8c1c54d0aba1a7a8c0c763041614ea8bfc3c9035e45f63d487f8a2f7038c0825179a26e0fca8bbc75b222d22e63af88b8a29f1d6430c9046a243448413983d503c207948a751758322064c351514d830645328b9c191032600aa8a6c38b229945c6068829aa103081c840516f832e07228b6c84f10412206440864ca2d706440a281c6a2d31ce439f8720a2cf180c8b2c78b10f9458e3ad86eb0e414586359874aa2bf18b422546798cf21d2a8aec2030ec20f52151c62d0545456e3b587b6a2a306548a851598eea1e828abc063010945562f88286a2a70e443a883c8a24309cc39b873b06f607ac890515184e6453e890874106f54536370836aa29741441bc51498ebe14ea8a3c5e9050145162c48ff4a2871d7c88b51418ea244fe1e4913d8e1644ee43587f281ab03540a381c4a2731d6c8504639855e0ad431c8284a26f1efc40440c9810203240885135878e44ce83f817aa2633fc4191512f81ca1132896c6f50a3506060c081aca25718542b35129819202f401551278ebe428287fc62721fd44961e491030209448e377819905860df2456c6291159448613982b2915b441c859864c8f571eac456478d835e1e34082511f81d642a288ec0610471446e2d08238a23305740bd5117840a14ea88ac59f08a9444e0cb8518a223189c225510f83d6043a285c1850a421b7c285510da07e180a885c0cf022544262148729833e1bd428c465181a2044a325c6510e52192a883c1f9220b1d5c1e451038f1e1fe2880c1a51af943fe071844aa1fb16042e750fb90fe193a87cc6e90a3142ce3fd8886a143082429d507f8f3e1fe283ac63f0565417627e8416a0a718b415247a78b06167c2e74791820e1e44327478d8f1a1e9a826c771100940de36f8508a04f092c6f943d787720f5a810c7cd0f59404602e805f03e5403e3b987a0a00f15fc2e54fe783be21923c8c791110d195e31986569fb7038c0834af19bca15e46fb48b98c36411a45bc635056122d6098867f059522ce38485730e150ab61df82ac85830ef416048b187b6409a2a2c56d0a8919a61088668915f00cc82648a789ee403a452c037202122862b99036913f08647f3489984323f6a449c035214122463739052911b0edc8594889876241fa1fac3db07e922161ed907491071d8432e486f8a5e417242fc1e7200d21761ee886e90a3010c81043cb87620f2a151c3b7054509c6109827084df084c137442787be109a3fec1ff15e1100e1ee840288130f74204430d876a0c32113c211044d089610882248447084411142a5876e0a92211c3df08450c261da830886cf0ecc1b343c787620f1a1e2c3b107890f0e1d883c287e30f6c1f843ed87b60fb2238c3e108e110161ee8404880f0f74203446d87c211b2237c3e108dd142e297850a889714cc22547938ffa1e4a3fdc7fd0ff51fb63fe87ec8fc71ff43f147d38ffa1f4a3c8c7fd0f21077e42f81de8f53217c3d4482590be20923f7c85f10a11e3e42f878e8f3f217c3cf400d8fde00323dfc7ef0f7d1e2e3f7878a8f071fbc3c1477390ba1dca42cc85d10b120c642e88308f1321743c4405b910a016a43fc8851105208e44288228faf22643eb48419132210208fc8a7023d21ae45388a4909f229c42747e7914e1f9a430c8b110c11dde4588776909b22c442647e591621f923ecc8b10fb121a643f888c90af21fc42b484b90fe212a0c7c891031d21564488854905b2244416481b9122206a3c3c8910f0d211e45088469057228441547af913e1eba3b2c89f0ec920d644f88348e6b22d439a486791721cd2432c8b70e69218e459873490c322bc39a46b191261ac2336c8890cd9152643385488f6721942a447b190c615223d7c8610a911eb643585488f4321a42a441df8f62077a3c9c7b303bd1dee3d781de8eef1eb40ef418f8f42063a08fc793023d016e3bd805a801b1ddc00647738ee600323b6c76d00191da63b4800c8ecb1d94006436987660da21b5c3b306d51426297850889b714c426d44dd8a621372227c533089d1136299844c88430f7c210442587be109220fc3df083d11ce1f084729f9712ac7e550d78776435a1fec3e307f90f5e10583d6a18f085c86350bd877642f2862c3e9218941ce2d59072a12f178484b50778cfe41da80cc3db203143de102853ca0af0ecc82b504f87ba413a302c3bf0c0943d62c18ff685630efc158427f842e09fa141c21705050a0610b828088630f9c2184a9d84322a7218fc3bd063d0c8e1de8322864b0ef4192448587d212121bec3bb06f90dde1dd837686eb0eec1ba423b842a08ea11bc215046d08f610a823c850b085c14242c584320b12164c2190591)) (q (ReplayFast.packedGroup 6 0x2022166cb7517022e141668bc907760ef41df83b9058a46e41638021173e157433a828717c22efc5c38bb307520a3c5d28bd70dfe2f725d9cbe117a22f245cf849f0e860eec39e83b90df22e941d38fef17ae134438d8437179e140c5704ba5851e2f742ee8b8b976621ec3014b8797c22e7c1798bc697032dd45c0857917912e065ba83bb077a48fc5f04b75856e2dd42be857b18792dd65c08b75174a0b345c5849f096a2e1c6334b8b97c60bd41dd83bd05d22e2a5f1c3bd07720d4c020823f24252ece4039018971748fc6174b8787760ef491f4b8196ea2eb417a82b718792dd61dd83bd237122862ee88a096e7024c281842496cf2d9c5f9927517c517fe81f85fe96db015494e4b67978a30642b8820f16ce2e045b6804b086a2dd41ee859116e63f7c3da87b90f6e408c3b58b8716de313462d85db200a1ebc37f866b18ba31642c484bd1fe92e1e5c0929b16d92dd65c08b6d086a10e45b38bc5183215c45f1925b1892310c61f86490bb617fc43e87bf1fbe08fc128921d16e92db65f1925b16e62db45ff4b7398322f145f1823f04a230aa5b6cc1916da2d9c5e285711fbe1edc3b58c0916df164432485bc96db30745c581f1170210cc5b38bc5183215c45f1925b077a0efc7f2821503da2db490e8061008e08fc11e8fdf0aaa1ed43de880b0f122dbc054802b17ca024491e8b73188631345d985e1024e1094930842296e702445f1925b17fe2dcc6014b6f96ce2f8c1dd83bf04fe0a2c143808f016e304c0d48bf696db2d9c5e28c190ae20eec1df8b6f04a2497c7ef87bd0f1249b40598b6d011e4a2a5b6cb67178a30642b88be324b62e1c5f58b6d17da0154128810120952e065fd8b67178a30642b88b8104a244dc9474b8196ce2f1460c857117c62e047ef823f185748745b74b81978a30642b8922e96e71784224842296cf2f140198041005a0b4416f8c2b16ce2dcc8c38b8098572f145f183bd077e018493b823d1856498c617854b0aae475294ec449080d4a3e5e2803307e130669478c18a53710e460e52998b2216f2948c44910b93ffe7ff8422a4c749d49318bab05ba308a931c2e925212d9e01e926316cd4a5e2c084c31fe94a3e1de8be3077e42d412b928f17e94a5632e85c8a5270eec1df928ca5230b4493a8ba8a51f0ef41dc8a2ca51b0a6c148928b8bd20a1a944c041047e15f4943d22f1fbd4a1640987a0a04317848109096a4af1e0c03e427f87760ef41df828124ae09fa941c7dd0ef516ee3b585baa50305748f8927fa01a05da5e2c3bd077228b45e2527d8aae08da93dc55d0d352f161aa8bc4a4f3003c00d814ea4ef095490e527587760ef41df9273858e0b142ab9271803608f261ec3bb077a30f491f8c24a4df0274143526d812202ca935c3bb077e49a62f980a7050d499e8ad85bca4cb17842115263806600c45cf52618892316c2818c589767316c0d28bb2a4bf04046045049a0923f7a92ec53301ca077a3b4c80d0ed127364e68335139d496e1de83bf24b316ac036823ca4af155400c823ca4ab1ed43de87b910161e2481184230166117c2ff52478126491a929c5910805494626f924f80c6105a926c0970bc21092925c093016d49263f0879f02ed491e3de8789016d49163398698859b0eec1de81310cfe0b3287ac04d21e917f681185fca4871e1c059524187760efc8a3523f8cea0b1a91ec091016d48ee010814e8f0f1e1c3dc5239809a461a91bc5831fe948d638c869ca46719cc918c5810d3d48be3de880707e148b61de83b906a910262c88055081148ae26f90bea453137c2cf841688e319ac08e8470a44f01142609225824e053a911c58909860ff28c3c589230d2f8e1de83b906aa28b45f15221809a3fd290fc58307f948761de83bf00c208d226dc4f709b5486e1c78888a4330ecc3708860a42f0e241c78afca24b1d5c0ff9124a42b0104909c3ed226f44dc7ef5211842e085415846798cfa19e26cacd951eda0bd4708519b805603bc8cd520f8d2a1a5c852427785660ad413b822d0acd483639c84eca417079422c515f81ca457a904c0cf240f08040e4520580a600d403e877f07dd480e0cf86f50a2d480607380e9005547fe3ad853aa207440c1e551fd83061b841b451fb8eb618841ce8720a3f31ae419251f7873e0f5226dc15d0d56136a8fac24d1be53f1e2be83f29ef332d475f82511bc10c3619c815b0d5a0c327bbcf791eee1b2c7e34f798d8e1b347bc51f382d213ba8f8c6ab0da104ae097812b03e547be0238088a3db004400c8088a3d71484212509b8dbe147484d51e983fa0e3c3a8833d078d479e1dd819503e547960ca837aa3c7280c5a3845f165510be0cb842f0a31035606a81910055478631f80f708b510b6061842d0879477e0de8feaa3bb0dac8edc7e70fe5476604e91d78bd20a0a8eac4c90d3d474e33a869ea3a30814857508f83fe42143ab87cf0fe20f2a440c1850a3e423a2e9c861110117462e8854b0ba53f3e39b8fcea39f010c06d51cd88ea13aa8dfd1bf03360b128e5c5850d3547260298226a35f18fc8d751bfa0a246fc16351c78be20a128e2c13b03ea06b2385c6df0e15470e3cf87e0a3830b7c66451bf8cfa145a8dec045010946ee0b0831c8d5f03641cd90ae832306440a281c482bf057c35751b9824a0b128dbc16909d91abe29883b30d5e) (ReplayFast.packedGroup 6 0x4bce9799363803602129b0c2ff06a94a1e02092868bfb17f43dc5343825a4d0a9afc1f9072222229aec84f0fe54d6e104811299a300e4668926ca34b00e405a8cd18f0e3f7a571cc9105ba3342385c185234a1c2a0d9c14115c506c60d881cf03654d6601e8fde82fb1b5c44d879f02f305f40e88178a6af07540d65317a69201b498b42258b3201644098224a6ab2bd41998a46a6a70664351535180d208ea89ac1fd22694cee04d933aa69f017c277534d943e04ec52c534b833e0df29a4c06d04714d1e0fe9345878e2e9436a477f80a61dfa3b6c68d23e1063e0c7876ca6870dbc16553418f3a1f7444b92ed02ee0b84368477d8efa01ea99fc74d0d1a1b42996c06100be0c9289bc00f226d2b169968ac506522b3a99ecacb067a289a874c77921d14cee0dc80daa653012499448138f8a204c827533989e2045a99bc13b14c14cd601a88b0a23313dc88c533384520d52998c4fd082132760188c9ca65f1f0c2ec87b0a65b0cbc19f8ac2a65705dc0ea81aa821b07bc0864fc38d923f0a994c1c110754c9e01080da817304fc53140b58172000c05a477f806a1dfa992c063216d1dfe03d877f11094c8e1a68a24a64303ac157531f95960e3c56f531d85521902564d31d071e0e04564531d958e0e24568531b8402045298cc06308294c5e31f92da985730ac1f85315801202da989c20102194abe18792af17c94c4644a86d0a61f0294141530d8e821cec390502187be4082940c4f72501466e908919a84ef429413b42c18ac60b02458c575116141c60ff9070a61700e45b746938ae61a4a984c03b07e12fce0178bf2a42b15f490a48ad8eae22b2983c4a925e94c1601c8fde96eb126c5ba50e98ade43a2617c3bb185d4c0e01d83f2a60315d4802502d8ad640b28a8c39b22a14a962be92a4a5ff096497852fd8ec2418a96bc16525ad23f635d88fca07300cc81c4be384962f8a61ec58918792f260208bc8a3fb0e2c8fe522b897648aa8fdc6eb23f5454e0fc9152a2df08148b75089840e42228ecc28d23b1261e0f081eb0225244697e8911130e0e0c4904911870a0e4448852fd92f226541c58914a5f70ebc0ca837ca5f315bc44252f789560fca97ac57907e54bce022814ea36f1aec8db52f18b024352977c59b0b3a1d2a8fbc20323ed4bb6356830aa5d7081429c52e9808e0212973c2e905da329a972c7450e821a0486952e3886210ea970c06b08254b7e2408516a5bb17ac21852db8b46105296cc06703e54b5e1178322a3eb094c8fa5071878641c444652d5829e0712074c20101d207ca7a5c5930449372e6e58f4b05ea36326e5c2df05ba372a969c67905954b4607681f2a3e707f40bb48fda3e605a425c84ec91f723ec47e8566a59f07e40ff81fd139529d642a8838947729d40a0813b147529d650a813f14e90bee15c82fa8c6f18dc2b352cd88524b2e8d4853b03c2079428c874108b11136071845f0c4e1132964c09d05094b1e39d87410e3519461038650a58b080c1e94b7582322dd2961c4d708e14b060e0809d0512467295fc06101094af644b86d0a57719d45ee52b98cea1a6a2a3c5030a8e2dca95bc30f06ad2fb65f688130f794ad60e0919ca5670c3c54e52b18b1213248e952af80360b22930c04724c14ab604e8282a55707047e652a980c247ba953c30f058d4a9602083f0a5470cf48c8c17720fe0f1a853d191214d1a4e37f8692a5430c3c11a48af80a622ba94fc8090f1649b294ec617075d4a6e0928148a51f11248ea50398ae240e2945c5711fbd224e2f4828487c30f8424e8892a4ef06041f847a18f3205ea005c50307be2dcc40e87750ee21e840058472a4eb132c0a75263808a498612a8c5aa4bf013492ec5871fe9496e2f48622a4ab140c335522f8cea48b609282caa43b0c3c3e35213a47a06041fa51d580b2166420351c98a061bfc5a248a7869a229a8c3c589098648828bfc4b707f945e605385f3086144fe33a82caa26f006406d510fa2761c1a87dc36d075143de1928354a0ef0134262814ea087090c90242a381ca0a8a423c8471001403e08c8663201d3fbe3ab862703fe117c7f2cc7b07953f1e3ab83c498f743ec3fb4c67a2761c2262ec2ff06ad316e030808898b30fa483b4c4d80c6104a624c75b21ed310e3a886df227d30fe1c082e120ad30f625e83fc985f1d648214c2ba32216f2614c1e1221d30961878fd70591308e2d08be4983b0bfc11147e78fce0da22a3c54708e5306604985db24a9304e1b690ac98130db418782c498071b1c27d4bff8dd2144a5fdc55704752dbe2b58b6f17ef456c7ef4bf3820202e25f5c09317d52fb62c88055080d2fae2ed842296db16445b64be5861e08ea5f1c59323912f862c885be97bb0c3c1644bd78d7647ca5e4c039006631ea5e2d04d07e52eb60208fc697570f1c5d4cba50da10b365e282cd1752309416e8bac97532f141668ba917562f225e8c6730d3d2eae16e922d05a22eaa5e7c1f922fd2ea62be8041179e2ea48bc8bd08cd704743354bd18afa01041de83b91fbe0b4411f835317552f3e16e857d00820ef41dc83f310121efc7ef82e9047e0d4c611466b8cd611ca432d25d10c92f265d484b118512f1e2ee8602977f1d543688bb387962e963fd889c973f1fec1e54b878eaa0f2a5c2c39115912e062ae869896eb140c23947798ef2))) (q (q (ReplayFast.packedGroup 6 0x32ae2bc8e5e995309346544ca38af63c9a649cdd31956328c6498249193132ae655824f048232ba655ccab19ad374e1258253048e09346e9424b9cf6373c1258e189cf709441218e7a9cbb15d42b78e5c9f5315c42bb857d1f5151b62d28238995709146554af195e215ec2be8ee8a8d7127c72854699e3612d46bc54659dd23b842568d6ea04f409c6629465192d409ea3490271b9951a612882431cdd519e662824f192d51961288245195132b6a328cdd193609146565465a8ca389c1258dd0a8cb090c1288e7e9c5b38b46a784a11c6d518e6608e6b28c3090c6f7545f8b725052a2eccc11bde094478b4ced892212a467654378cfe50daa2dc03d1911459e2ee809122ce02caa24c5751f59297e52f8aca98f71d5c63d9106a82b1d54a2483caa68b07f41a586ab268928ce19a834b1465290e5219415166a13d459e545983fa07e450b54579b7a12746d74e8f8a06269a692cd251e2e37bc747857119a151563ab83caa8573b844f88dee91e750ac1a588f2a8a71d5c32654519d763c5c3648f1aa89f10a422b53c5a1ae4f1485e45098dbe06142908508a34703449ad48818b0a4ae21c3c38720ae468c44047db8fb64bb23f6c3b30d5a0cbc15c88670fc61fb4a26d2ed289707541b45449974a1b4aa23c08504c1511680d8260a887085c148422780b2089a9b5c15d26d647c28cbd41304cd464627b91908fcf13f48cb47db8fce1f6a9dac1e30a7906b61c981aca71b4e349da90d2a4371a343a681ff067e486ca20cba523e150fe4ea826093b307f40fa89d89e53364c79482dd1c1150f63108720a87704949d95439824a03649d9543782621222a1ac34514714a1e25c869e93e74fc427749f18afa4a1a4eac043010927364ea89cd06960ce44f849d593f2275419989f2a867078429d532b83ea04ec995543183aa45f2824c65327f501f6824807ca85f049c265542d916a48bc26646158b8e185432d542b91e60cd4476542980721c9a57ec38715f9509e1aa825ea6db04a49b6542584f202a29a9c19d26a5508e10480ed0225508619082550649507e10c812d0d4550763aa83c6a8371f045f154199abe0b8470253ed8cea0b2257fc0ed08ad29de9f68aff070e29da6c7c2df1b1d4d163aa9344a82f0154825c03320954d1e3aa9346a82b13e427b8b2e9487290452184f3149143de16590f6a8273f8c13054118b024ea2a07c583275150362d18410821b078c08653f98a964fe2a05cf571b260b8479454098eaa07f49405407827645f2a02c17715e705740ad8af285834b5c1604a7187020e341c78a70a783078c9e0519182ba4642a01c14909a1500610b8294a7ff1d543ab8b46a7fb034408853fb8afe4ea29fcc54d0c814f461c68a84a2fb07e41c693d122fa06aa9f6c38d070229b2547c38d071e2a3a3a4c7490e821cec9f653f786fa0eaa9fac09b013207ca9f9c12d06de0b129f8c06708294aae09392aaa7df02940f953ed961208f28c5c1e123154fae26684d30ce61a6a9f4c3e907c6132a9f3c201130e07129f2c217043226449a58978a77b078c9de53e3869613e43d553cd827607d43a6868d27994f860aa8324a7bf06140ef41ad8dbe14840c281aca7bb078c190534190861fe231cc01901e618e293fd27f0da9259e0ad86ad268123ce479833912cd4f6e1c68880a7b3251c4a28566a7af1c6435053d5904a1fe29e9c01d08294f460fc838d078d4f3e10a825ca6af155c2ae86408f5704f40fe83910a4622243fa87f90f3a1ea49ab41ad835a1eac85553cd82b61ab49c553cb8cea42f252fc38d0702297a9e4c321063e059411c53c788d2210426d530f86ee4c3c1bc53c5833a0a0a9e1c7410e764ee29e0c1ef02294efe06781110226261c0c881c5008a48029dec1ef02254ede3a08745057e4edc1924ba9869647a43468ba8a7770e3456553b98c2e1c6a9c7c523271d4ede0f4837ca76b1d0439d86950e354ece0248148a763178c31153af842a086418f53ad8e821cec38f5357a6ae05da9d5c59b0b954ea62cd85c88c6f18ec31b53a78e9a1a2c36853a5867a46429d1cadd144e13e456a519183fa46424a8c68d250124f61f483e512a22f5c49e519182760e348c853a1845209829cfc3e907ca139a8ccc21907d219fc2b3485f869e4664114885ea73b239c474856692b725644ad8566a737010c044539985e6395a507c6e3031a1422393c5771fbd1b5e10b8215264105f609f85b90ea613e4347817c817302e45148141141d1b4e36b87270da54e5e0cb8488a72b1a2c3844abf8d1e1a3455f539381420a0a9c8cb4b0d1e2cda8e1d1c30615296e09f8a5aa71f1c243d581aca26b057489a5383912e21ac3469382a1df4474877538d8d2e4b1a0d8c13d03614e2e93f86d0a7130db414053878c26196a9c2c34515b94dfe0b48324a6e7082c8ff4dcb89e246da544c13b027e2a2205cc13b01711e7e6e5937326fe397a3cdc68d0e9a1e6c3cf886b11364e0e383872d0da14e060318456a6ff0b8417a8e02a2170804885537d83c2145a9bdcb4709f22cca41fc83f02f54b56010819325a94de60f48324a6ef056c97644dd8d5613729bac15b02ed4dce6e58d5ca6e31a345a4536f830646868d08176a6d31d4489a47e18fc2056c9b4536d825a07ca9b5d00d02f54cce9998260a6d31e7c0bd536782d20c8a9b2c047257d) (ReplayFast.packedGroup 6 0x31b4423c4df172210ec2148b6a906714cca7e421d8a6212a4363821d07e5000e2a785690a6614bc27d8b7f0ffe1d9c4059253108e106402884210006023c04b8bd5178620cc5d18c0090670bd441982f1051e0a345f44ba38ad22f5427d8c0d1822153c2a6922b09be2e44394828505ea2e8a5c8c52f0a622ce25bfd2a507da12bc5ec4847980215a427d8c0518222dfc5c88e4d108e2f4a5c8c04117aa30325bfc52f0a62137c5b5842916712dae29985311649211ea6c8771100a0fb2407c80f0ece206c3ff842100060fc227dc53109521b1c1f6821d908e13ea028c5330a5e5402000cc210002306c2bf8051043920ce5ca8b83172248ac5cb421d8ad222145bf8b6b008241ea028c80510ae01445bf8b7b095e2e72028c7ff0ece153c2b485330a6200d45ea8051095212bc25a8c6918c22ee491594f3188901464028857183e2e7460a400180023082016c52f1661000601685690a6614c4000805100c608741f687ff100a1d9c42b8405173a311210ec00100c6014401685330a6212bc10e87ff0ece10144198bcc843b4a945ec4001800246f410e4ba7895e31a210ec21d17852e762979502843b0bd45d3402d800215a4016804117aa4a943ff880910161efc3b38bdf0afe3194a75821d05ea2ef210ec5530aa214cc2978045024e00ac047842118ae027c0538b9d17e2087411f8082a9d714cc298805100c610146254bdf805a0bd45dd856900822f546318045254a201442b852f18de2f7c257852718d606847f94bdfa54a201442b884b0a5e14c425484fb0d1a14925eac49d2a1100b65ef8bda800303ec000805100c614cc29894f108c620a43b384051799000607d854f0a6614c4a8584a9096a127401694f108c620a44158767100241ec0008405179a2e845e9922b17a900b607d85690a6600b4a7583f0aa1703ec2b48b64aa130fcc82694d98a5e14c4331846c805b01040168bdf8afe2f7a5b2c53308c653641f6402d807e00ec01685530aa22d945cd8bbb021604247f580bf005529d629785310cc61264a848a7508d9542629786ff09321492a83c09f00555416104808490670104297883307ea201442b8c452a071bfc2924833895e311204cc099013e11623c1c5330a5e176c20f407b80f61e0c41952538a6614c4929550181261082a7fc1a50a4d53f63248460a9f7049c01554f98ece1022a7bc1e309d153d63af8536a9e7015420254f18a664a94a75d4d908c509c63e4809504e2061c3b2512b8bb61092305c60b2255229e0fd8077114d01b603694eaa9df482c29c54ed8ebe18cc29d81e508b5538e7e8823c9b0f538c17a82df1b0d53ae2d58414a9d32b7ca73c68d15b9539635b84eca38f0dcc8e354e39a9e0b846fe54e18cf20b1a9c8d3910d221a3459a54df94b201dc50b467b8cf619dc3a554dd8d661d2c33d84ee9c9b12bc24e8e4ca9b7119ca6cc82d1005535e338866f0e95535612b90d4a88307fc3aa94410795534e375837ca0a7039482954d18afe1722326c62708be1932083c1ff020d533e0ff80e30eae189c22f8790a99b1aac27b86d4a99708243b19062a20707fc03b8107a206041aa64c63320ff1d7c32f44dd82ba13dc26e4731a0fe5152327c7310c9d531e10081c4a46f012c91b548b9e363c842518ee89cdf522c737824f04923732a62c5e70861530e2d3874aa9834bbc2e454bfa94e1742a5ec5a104b92afe3b191f6957b2afc55e54b3a42e52caa5dc44124ba10f2a5ccebd1d821bfc761540da32a0ad431f940c9583484401580ef00c20ad255ecabd0d222b02a5bc1ff1cf55276a4e8ab6a96b07fc1e447878f0e48f2a59cb1907022c1aa58d103020952be2ab869ea95b16042e4855724612e062c28b810c4552ae1f383e30abe1544311843aa9533b7478184b11ae9529e12e94a58b421722a40c5570b9151a68bb869ca8cb5204a349464a7a7156c9e94945928a251c0155473a8e63b8c79084b51af5528e2588edea943152c2aa8622810f021c02e806308b5527e22f9124a9173afca458de0a93b2abc55a89e524362a92033c411082e019c22c549b80c6021aa25cee31e1a127c6bd47db874a07463108722839f07440e787da86171fd43f887dd0fca512c18546598e821cdc32c549981b2072aa4bcfd51d9552563a087370cb9524e1ad831ea92317142e3906aa91f095c2e8548d834a06a46b65101a20234a2a44c3e529114bde01892f6a89315bc984531d8bda4c7272ec57d1cb94dde2fa944893b307ec4ec536786724dda897c62d225d4c1e01a9306a69f1aec9b353498b564d22217c6f1085d4c5e031934e9cdf39bc1208df28b4b169498b548b848a398aa44c5a30acd521e81283eca53f00ec94f83f0a90b514436586cd1e49520e009801b01115206a3284a909563602a3fc015003a0222a3ecdef1e2e0914735547ba15a10f2a3cc5a308a24c62a3bc7410e8a13bca3ac1e90a2d51aea3a946b1ac151d624e84b51aad51cea398d81095e35baa39c4b309623ba2a38cdeb1e0a0914734546f8ea64a0270ccaa5156a0d2c50f4b9f9c325152443d4530eae07f45cf8886a63b169498e424b849632d254cca9314360d2c54c52659e46331c1288df4a16703ac0874e7b9c32441272fc4af07e5386685994529ba7025c9324dbd892a129c7dd4cd7895a12942498dbc995f39346ad84a11cb5)) (q (ReplayFast.packedGroup 6 0x20b2229c1eb08a6146a231c5310a5e2ce440b8462906344f41e34463805a118c417c4eb1057078c29c4817805a1ce429b4463805a000441584630a6e14e439c873b03c60fa4299852f0a622ce459389a508ee13b422c840b102d118e0168c210a5e14dc3ad8462905700b40f28538902f10ac2b346f188aa115c3a281ef09dd145628985150e82469a2dec19f225914a63ad882e805b14a45c8802d25962dac294cc21102e0004001802d09fa20ac2de8529106214cc378483188b211540f2840b0a761d7c2e445bd98420004001802d09fa205c29493a92092190c6028c1f0ae616f437f8c14905747fc29481e5105620c42138458906314cc2978b26905f50cc87c46f1905e2caa376c6ed0de2159a40bc00309e213f48c08b350e66074c3958a41161e0d2c5d986d4805b14c4299802d08522c940168429000230842998831102e13f44158b4f0d222d6a40bc831005a10a40018001184231bc40b85330a522d3a418c02d0852000c0008c210a6620c463788170a522c8a40bc003091a11d440b8c62906300b4214853309fa2c8c000882b184214cc417c68b165920ae8ff875b0dd2079c9dc94c0805b13c4610852f172213f4016882b0d1e2952415d18100063084297846316862c4c8bb834b14fe04f439981d303ba1cac93f402d89fa00b240bc003184229d4a6c8c730ee210cc21b880518722e6c2bc9302901f03b422d452998de12bc2598c3924422eea293c7bf285114969d485c90b3e116a27dc74508a213ba231cb31168a1a2c5a144278c664ea2202c5330a5e13f45a640518eb21972001c427000601443248c210a661014231848d096e3184a6c8853106d118e001840500a230842b6800108c510160288649184215b4000853309f61014230882f10ae2e7424684b31fea01345d044fb8002308427d848d09660ff45b444fb9842014432486ff173a215c43c860087db011c8ab4003984201441f68c37184201441f68a751866000c33f8c2705be2f2a213cc2100a20fb4324856d000214cc6088461105e212c294848d094a109c231c3fd16f610145ec4427905a14a220fc04d097e3fd21f6c56d106620ac4008b7e80a33084028841f18760fb42578c7087db15b461d84fb18da0fb43ff8767106a494ca6c8c4b108e319220fc05108c6149c5fe8437180a14cc610856d101e0fb4400882b08c2190c40288570ffe202c000852f1062107c21385d51092188c5f786f90a49203e2b684af096a12746298bb918c220c44079253188a48ac2ab855d24a221245bd8bef110a205c213480f8a6614bc407446380a210f42938051184215b4231885b07da1ffc3b39253180230845c6856d16ca04045b8856d07da1ffc41a94d9181a2d8c42a485b80a22ff242ac06309be494462685570852114c245812b00265412231cbfd0ada14cc25784b517322ee401d83f10ffe20043b3882b24a621542318c45008a018c8174839974e30d2416c4a5186d149e6088051184215b427d8bfc80a30004610852f105a307c21c843310722e5c6348c5100a2207440c877110ae20ac42d8b7907fa123429394d9034a317c25f8bb6907300046108839091a2ddc414880b16fa01445cc84b3165d2df62468c53096648845d84b77800220e424683fd184221542598b2f10b62da2597d221170521565cc885b16f520e60008c2110aa0ff459794d9106e20e4415881b171a216c0288b76965f2e341fe853116fa01446278b7710b620a43b38409165e31025bec3fd103a206442b882b10b62dec1fe852f0a4e06945b4d22116d1216e299885a90ab14bc26284b710aa20e4a6c8b9518c2313c5da8051034a207442b852690ab14cc2978531103621545be8b9917262e0c2938421084e069c0478b89171e0a2c8eb88930e4a1ca427e8b5096fb215440d852f00a2314ca7f8bb0965f137c59748498a6614bc96492ad0e521c94593484580963fd2416cc1f184214bc21c8433105a123429488451092202c41a885529b22e340288c53189e149c25f81a5176120b60008c210a6620b42528b9918a6014440c882b08c604041fe8b7a905b000461085330a522114424880b105a118c5c6805102020ff45bb4b558a6614c45aa48718bce159a42dc10108c520c62b68831051a216c1f887ff1016109c5f3485b80822f0a429c82b08c120c62b68b8d0076014440b83f0884f14cc29780970bc2109a3c1c75b0a6d16f62ed87831ff217ea202c2510c9214cc230882b106221d443885c30b7a1a342a185fa8003000420285830b0e216c32d864910a5216e2c38c1e90a714cc2978b29259a2d02294c531180510160008c211746160c5ed8b9b0072161c63985330a5e14c41fb83fb175e068463786ff0a52214c42d87670f161efc05b8bf3016a50a40028b7d01f608fc202949b188d2ebe5cd8c730a6614bc637844114ea318c5d78a79085229fa5d7c1a521d62eea5d1c0010b06161c6398569184210d46378c550dfe1e0c4058873200900060008bfc843b0704a1d40038a66192453a8461186620a4417876710ae494c5ce8c31096612945d7922b1869000661085690002000c10e803f177a12bc27d83ed0ffe2e8c41a94d8977b153c2b48c71177220cc27d8829105631a43b3880124a60fb4622849d2456318210ec0030ad22f5410e83f117471ffc40087671056494c4198c651896) (ReplayFast.packedGroup 6 0x504348938e899b05242664b97847e430a5cac3e707d22ffa22ec63f07ca0f9c07b845c97273edc7d1849d1f7d2e4606c8442971f065c8d84b8d87ca0fa40ad815d12db25b45eb89bc97130bc47004b83a3b6415a5bfd13f116a04b40a94b7d96fa0bc450e4b7d96fa358416d8d4896fb0b641798e0696f71d2c2868b7696f30a2c1d74b778cf612225b8c65d0cbe167c86c4b69873643925b2c19d28492d8e07691a296bf018c8f746cf9b0e1b3a5aec3792519178e2f185e50e952c2e58583d496b737146ac82df1b152d6617582e31f252d5e30f860f0acd2866544814114312d562a6927a96a7294c5a8c13120292d3e7d48e5d1c6a15ac7194b4d9f863f0259cd18d167236642548da8967312ac2568f80965f1cdc1bd4b278aaa10c2590d4870c0102862f480a0963b0a2c8eb4b1b9aba0b647014b0b83ca0ad2550c56f0b2630aa546c7590cbd2a1e14d809d05250286449828101420ad253fc8b5203920fe27b815d107e137253ac0eb056929762f4828d2591295654a89ed00ee289a529c6bb26fd293e75682dd1b01293685392f88d9f1b3c71b4a458aae153c2e44a2185be0bc417a8d84943b287416e82ef1e7528766d482d71b21112e07181f9076214cca2a8fef0ff24f7c3fb887f0ff220943c7875703fe193431380e30ad6112c08285db015a180c7fc912a9317056c94193668e17148438548a3a12a1a6a444c5f5088121e62ab854f0b9d21c6246814d28e51ac63b986b090b7117c73d485581d6468a429c1690d764074192884b84520d6a424cfeb029d211e7438e9906be3aba41cc25920920ad241bc04529f5193e3a987f50fee225c43f864f0da920ce25384a51b0120463a881850a422f3a3f6c0e3293d1fa61ad83228fc70e0c883818323b91f7e1708df68fab152c2ab86a080b70e2402d47cd81424fba3d6c241048632d23cacca91cc51dbe0bc818183fa4622058c18101611cce21e94c508891cae2ad85530b911b3e6c38f3f05ba36c2336c56f195502d601d9277016914562aa854d0b9513b62ad85530b9511ce2aa854d0b91114e8b981c2885300dc0d180b6880b15dc2ff942888070084008814886cf523467e81a71a3d0c2626b904e85f7112426b8b2485f30964954426f89ae10220ecc751067e22243fa93830fe5075e08c84a1039f198c239419b833604ca0c5c57104a240e48ad8be0830f288409d8a5c80b70cbc15c86ad0dc21d34346830b080a073c3ea88951146222417d82f9267e1b3c3848707007a083c253856b06121fa48fe905706d20d9c0eb81d503b2061c0c585dd25da1fb43ef87e30c8a16342148251048a016c0a1876f0f29016e27884f70806016c408880d0ee209bc3d84403822e262a02dc05b107a1eb4137c46f0cd9016e3e6800d04de016c3168402885300f49338fde86131a34370874d05720cbc20286ad112a1b3c3ea933f09e20be418581cf11120bfc3ee830926ce0914214821f0b5e045ca134429822e28720e7c32f0572073a202c7d90fca51320eec197040a071a0e9c3bf0c7a1d2a016d0d30cbd0006298872b03ba074c29785330e660004341802d08a613b45a88405149e2d6428a8a8708520d2c8c08b1c8a2b14cc276802d0a5e114c2988b5109fa51a400044ed8a6600b48c08b0d09da20cc28a44ed906e20cc01680010e6614cc0e9872b0eb61ba48ff81e125be1a7c2c2872116560cfc2764837906613fc229483388a600b4299853109fa2c92417c7830b1214e40f0882f0e5f19cc25e869888a700b4299852f164e045c01685330f061cbc29c81e1105e114c23a8b23165a2c3459593e3147d1cbe016853325d629e2229c783022e00b400086830e5e14cc0e9872b0a622c6c5ab8a4d072214dc5aa875f0696114c5a9482f8a2e1cdc29b451b8086541a214c13d09f24e2a016c429235200b2229c51b221e5072214c02d0a5e114c2148763148a0d2c58944638b021722214c52f0a622ce4016876308a6000434187330a5e1cac21484f10da222743fd8b1303a61cac1e54429805a1d8c000852f03b21cac58984630851146e00086830e66074c39586490a35118e2c2858925d6111453f8a450156501a214c02d0a5e269439c939f08521ceca778539085607942318566902f082429c44538a5e2d0a214c02d0eb6000422986830cea10a43b184f1102e13f434e48178e6614bc0e9872b0a622d7c5908b5d105e205c5d544538852114c5c8482f8a5e14c41bf8391070a2a347f08b0a905b1c2489d941c88a700b400086730e7220ba214c0010ce600b439d87370852114a415d13b0791114e22a845308b100b6415853709fa00b429792cd166120ae9668b90902f14bc2988b210696294a016c02d091a13fc29b44ed8d060dfca0e85370fea13c495e402d8a5e4b345a184ed03ca14f427892cd0059146e1e58ba50d9d145634e800089db13b455084ed0a6e513c26f84510a2900b6297802c89db14dc278852f168600b652283450a5e2d0c00086830e66074c0ee872b0059118e31d840b08b500b69c5813d222e29fa001c3e70b0a21c2000c02d0a6e0004016846310661ce4415882d184214cc28d8b22800300b423188330e7220ac4168003000230842998ff5001e013429c81e309da42dc40b8b22905720ac8e648338a6614c4592882da59a118a40bcc6b095a2eea28dc8390952)))) (q (q (q (ReplayFast.packedGroup 6 0x23cc09e81ff03fa232209ec68b0e9a04f41e3882d0fea147444b8443274d0f9e4d8811d07ce246c2b18551004a1a641ae813d0052005c1f283e902a2248c4878bd709fd007e3b2801e885300944dc43e7804a26e408e83e70a46267a1f3c11d09ea23e427a855913621d343708183076604740fa8b8d0abe10a44b0845d13760f9c3ba80e111b50f9e1f283e707d24b3437884550f9218947f3445d8a661332214c11d171a07d44d8845d174a26ec2de85330ff2077c42a84288abf13d408e894c89eb0e2c4d8868b0e9a1b8438488ab0f5222a444b8183027a471427a889f0da1007e08e813d003e005c27f855e917b0d2c432c1fd28a915664d8811d07ca0fa42ac402587c60f9c21e80250875156635586ad12d9110e1f283e90d561ab42214025804a005c8bb91390c42036a08ec9b10ab204743ad89a307ca0fa427e94f70a79157e04289328ab323dc2ac898d0eaa0d148c8811d22ee24622acd373023b04744dc4541864e0f5a08ec11d09eb3f4c5d2411d8ac6154434d811d120622f45d2411d827a15042b185510d361d345d2811d0d56486c5d487651191047609e811d0ac615442af855909ea13f447d44f5871e1d3409e83e307ce2ea447481fd09ea07642fa8b908a8321942a0898c917b47a43fa879d117923a601483e3002e0fa40d09402917b04f41f183e927d2134427e8135138a05748f9489f8ac615442af855907ca0fa435586ad11f62f5c47645418ea204f42b185510abe1564474895b0a822ea2432c3c11749216e01d92128a0b141426d47c98a6214bc4e04765a24e1d923bac3e507ce2bfa3b2c3e307ce10f406894aa8b7b0d2c9af45418d561ab449e44f587ca0fa435586ad174113363168864888727045eb8970827b13c41f283e9027a13a40f1939f0e7214f20a5c62710b504f627885630aa2157c2ac844311f604f46248ba7138a13e44de413d89e200a41f1801707d21334221891d0abe15642a8856311f600a41f1801707d226f40a5813d1f9636bc2478daa888713c427a8ba3088513d62788c49174e110a238cde113e23ac2221c8f709ea267a214c0e311b510967c584911f01106e36f87510e111006020857d178a49521ecc7c1044d0d7e0ca8374850b0bc41778dc4823b0a1408e83d91892158c2a8869b07c60fa4265837f126601c40148017029e248c4a689bf11f20d7c1cf8b8d064e4da44c643d98ac600a42a88017174605441ec86a1175d0f661f1828517460f9c1ec871908750f6600b802902a2158c491894d123623e41ce813b05962d6a1afc56300520f8c1f3835f05d60b447a48faf1f4a0b2c952835d06da1ffc5d88e9686bf158c01483e307ce0f647ac82cb254a0d741b687ff0f920d7a1ecd01f1e5d0d7e7b090971d290a1608e85630aa20f8c1428f7d254a200c811835f0d360fa47c483e71f060f8c7be86f9172a4c047c68f910a0618844aa435f87c600a400b83e91f260bd493a8da0850b0a141af890b071a045c4c6435f823a0b5c17783d913e20f8c1f3835f01a2110c3108bb312310f661f180171e7a4a6c6d6435f972e24ca142c11d1266007c1f1801707ce0f641af8f9b13e208fc16b82ef1e820a146d943d99266007c1f1801707d23e744f8823f05ae0bbc7a182851b750d7e08e8b8f1d1e24cc00f83e3002e3e8c4f8823f05ae0bbc7a38dc3050b227c90490c2823b00942af83e707d238fc725835f1bba0a141af8ddd023a0f6471183e91c960f9c71f83e31c5e00a400b84011a22024c20d87850f16202c40483f10a822dcc729441b885202dc81d8d5888030d7c6ee811d07b2388c1f38e3f07c638bc2b18551051a39542ed88b10df21c0434d8e5687b30f8c7178029002e00ec01f8d111ab20f6406c814887b30fa472583e71c7e00942af8285850a16f45da8954823b0d7c6ee83e31c5e00a400f8025002e047401d8d110512251208ec40106be37741f28e3b07d2392c1f38e3f07c638bc012855f07b2109414488bd05060a1422e85bd06da252c4aa8e01083a106c08e442587ce0f8c1af8ddd128e0a2c221440187c60fa4200435f87ca38ec1f48e4b07ce38fc1f18e2f0ac600a41ec8213012e178421287cb212e0d741658e0106be388c3ba811d08034304729411d823a0fbc3ff880b106a1d94211840108e11dd61f18e2f0052005c01d803f1a2241146ac442587ce38fc2f0809707d2392c3ba8425176b140c72945ff806615dc2ff8fde97670e4c4dc4bb18f92425a5d7c923133d25aea7c87fe926737bc4998ebb07ce3bdc1f48f0b0ac600a41688ea505960d745da4933998224cc1f38ef707d23c2c5d7868317623a9416e8bb312d60ae45dac97d0a063c525d9c32707ca0fa45eb834f134626c44c6940911ed2ec6193856300520b24187834f04c226c44c688f70b5e07f4a0a4baf87d23c2c1f18ee11e361274265899e926715444998def28c2094473590d51e2d28862be8fde8b33140c92642278b32089a491c3e307d2437c7d28dc5093e3ee221fc9d5087d244e0688290921f244c491805b121d28765108a1c8f231d4c071845f0c4e16e43c849a7862e08ea4bec3e707d225f42de89a697570e848434ba78ac615441f183e90d36132a5d2d18113192e8e01483e3002e0fa42664ba1921e2f5c48e4b9d8ea616e44534b9b9d4e3c8416f8df090df44448b6886e9733) (ReplayFast.packedGroup 6 0xcbc4b346a5864e5212297c34b23210da61a5934685831ad41604363865e4f321afc751175105f61a6817c8617084c8104305895a36f2123c1f927b500a60148dcd1bc2091c64b42219d9a125c762415582aa45dc1104303803a085400a9446853f007410a80150106409a0aac155053e24220aac29f02a90c06013801502910a8609d88c682ab0554467913904410556843829f02aa0d7c18281850a5e07dc1508219042a0c0449d8a53129e0574473430182b6239a0aac155053e08844a9861706c10a8645b80e1076e1ddc3f894b50eaa25620aac8b706be0c140fb80e10442086410b90d7076e08541808a53060605544c189c3030614c415087770fe20c2a150c219042a294c4e1815d11fd055610c821514a622dc0fb80e104421d6c10b90d7076e15940138757220a1fc45fc87cf210a05543bb817f0306260437481530e3e42ec25c878282ab22dc3148219042a0edc0aa83250d4a21841508219042e088486b897a8607086410a8301116e0d7c18281f701c2088410b90d7076e14bc0c283030c521d5c88287f90fe2077c0aa83250d4a2184371897a861752d43aa89c886070a7c4ab4301916e0d7c18281f701c2086410b822121ae0edc10a83630a5e0614181898312e627243718755066a1ab4a5a87f90616077c1808e648607061429788b703ee038410c82170442435c1db91050ff2077c181896302b623ba181c8b70c5244143f887cf111a42143f287570a5e03841db9057060625a21b1c35f060a26ac5fc88b703ee0c1488287f10eae18a4110875b076e0d8c4e3896f0d5a21844a986d928790d8e110875b0aca154c374871f0f0614ec0f0928702a50d863ad905e860b421c182838306bf0a7c4a043058432085c11090d7210e25e414f88fa85430d8c150429f8f2a088214cc6d90dbe1b849f2426d86d209b41b54221a10e086410b82990442257414f890307220dd40ca8908853f15942a9869b06be3b5a110c22105320a7c0138015060a1f24490838d0292241409d8d6c860b510c06c830486bf08647ee4305864e0e3c1af81f90ea21c2c10b8293288608647ee935f0fe621ac3a885f5060a1c1a1afc38f0aca154c34d891d123d0c160558219042e1b6437083771302034430d92cd11a6260c3f6897e85330a64182429f853e510a182d087132a15942a989930d362472150c2191d350a7e10a825d01a21b7214cd087128224348438941132a0d7c1c989148443421c14c8221132a25044bc83892886421c49580d11231088614f876505420a6484385650aa6158410a855b12ba24fc48187511cca2fe46f18241078a1fe43f8822103fa4e7214fc2a10532421c182895d127e233c481875103fe52d45fc829e860b421ca21891901b22442150c299116e0edc10c8215042e24e4492892912461d443b288cd1cca2fe47448e9b01c207fc47982a106c21fe43f881df2432055418286a5064a249a481c90312810a7e3fc87f1044322dc1db8219042a085c7328e891d360884150829f06c224ec90c81df0d4a4f82491c939070a24a2486c7c91221241e2a9855b0b9d156627e853885330a6449c892312ee086410b8375032a248445b8221210e265410a838d1cc90a6610c821706ea065484382990ab20e3c48a4559916e421c10c821706ea065414c85591246241c11084430722264429082151cd9241e4b28391121915664958391120d0a6684388b705321564110892f12490a6610c821706ea06541bb86d91246110c4b2893b12de24340fc85210531156610a8dd1043239d410b8375032a0ddc36c89230886421c2ac892f06560d4473b492f8432085c1ba8195088624ac49a89070ea207e4385429990220a648a04559928224944a989090662148416f85589247086410a821706ee0dd439f9378923b1a3476b491b89da409a334c18317310a662fa80ab053109b613686689233007410a80151bc639940418913848632da454c0ab1151243e06c940086070d8c18083031fcd242ea6983a692070e1449f48fb92120e0c49f48f994a613fa47bc5650aa61a6a0a5c1ff029523ce1c294b491db0d1c88148e98aca154c2b0855b27b122de4af86d78dae484410a8217116e00742a98215002a4ea446dc0851193409c130892e8e17085c14982910bea02ac38548a98bea500244fc7a50fe60f0a416c219042e0e7486b47c981b2510a3d6c52108350d7e10c821707360d7a3cac2170eeb18841494765842e244a398ce811c56090c66f4443833e110a04dc01701da0ef40b486bb28424b44a0f809b02251c2610281c48de306541d481ca8dbb005400e80848da30af41be45f186f20dd42f892ac8c4b189c1f245bd8962127c7b745638b2615c412285be8abf35e44198d7a8ab31d4463383c48aa33f7476b44f58bba4cd2266c4a909263e7a247c4a50946123c7d0436786ce438222ecd371f0a06946ce44438432085c37a837c885307e40fb88d482df05bc0b98cc087d34b3c1e143e58eae3f921f1c1fd0e6247ca08ec289238d00a63d68794804b0e5c962401f8d1e0cfca204017804a26e400b83e50a3a007c4be401787ca26c434583e50ac6154408e869900520f8c00b83e9029e433a1f3c6dd0db61ec21f2c11d133d0f1e35683350da104f61a4945e803f04744cf802507ce1d941f283e9003e2f5c5c789b108522e9437083c1070a)) (q (ReplayFast.packedGroup 6 0x7600a805700a2086410a87390ec2524c15d401584e225a400e8355135e23d40288027002a08340a48307122d08360aa8397074625ec02d89b4803b007400a820c84e309c410a821914a605541bf801d002a021413085af131223d44d789a10d5613dc1b44271803a00541a7820c84db0bd46c14139a0721ed43e0936117c5020e0ae92a280af235c09c805712ea09b4041834f07ad020e00e8215002a24dc041891a84db015c4808051003a00544c9833d04da0d6c11f829f010a09c202bc05706a50e9627b913486a74604028835b06a60d141364353803a085400a80831236239209cc139065e0cb4480413985fe014400e801504da0d5c042813886170864181cea11e120b7c6f543019a0e346c16f8d2c85770d4c51e826c853f055410c8027042e005414f8df71bbe0b846a381490382341c0808dea853f0a7c527814903820a8669681011e110a7e03a82df05ea15ec7428d69029207040d08d1b0f0e3f7a138c219035d09b610c826b9d86378416f8e98841b02149e740578aa6156c2e4830280a3008c00e8553042a156c00a80510b92236a028c63302aa15942a9909300a21a6a011c02300ad06be64b91c11965015e8c089888047015c4d591430046245c30d875f035e266c29b88f5135e13f429789a0835f009c00a848d028205442b282191a8e35a432d82df2462293a011c023002a036c1e08155075e0e9c0118561088610c430b844081cb054c218405780ae235c22f8996815f49344058ffa80af06bc45b80af01c2259c02b862902aa0dfc0728915296e44942fa80ab28022422072c0e502aa23a41cd81af015e259c02b88b701c218a40aa837f041a26d44c4899712f623d4461874f296e4494a5a85330dc223b419e85f90bee1fc48479071020e1f9490c826b005e014c05b826d04e21e120d7c057122e05541cf8967003a005404286430aa6156c09c85cd053e249209cc553042a156c2e4826081cb015c48b8155004e00740118015074a2512057c05712ce055446580af12da238a057c0af02aa0e7c46740af919e235445b8629015e1fdc43f94530bea243a057d1e9118d015e4b38057015e2364469853301ca238c3a788b70c5204e444a81af11a2016c47041af8432085452988dd118e238427b86ab068a4cfa09cc219042a1f9490c91fd0572234452988dd0d562382072c8cf030622ec0d088b70c5205541bf8219041a1be41d0842911aa0c0463d8757115a0f24150856b0ff21fc43d488250f9e06ac8af912f054617842c89167206200e415d8d48815f23a40aa80e50742259c4c488b701c218a40aa837f015d03964b3805701ca06840138015027223dc0a48307120904e609c81af034215940138553002a0f5c1a781490d360c1c475805b12010c1e10c813b053336046b482df1a8d06be0d08565004e154c00a814911de1a6c4c2813b0d1a360209cc6430342159410c80270aa6005434d8139126e1a346fb8149149d04e627688cc81cb015c0d083ab02a902bea5b88a92249015e02b88e9105a26d202bc9670e9e0d7445b862902aa0dfc05788cf01c207dc4a488bf127e14cc0c286df0a421e3443780ad00ae11344738139238902be4b3874f08860d7445b862902aa0dfc1db8395085206bc46c88df11aa14cc07281850dbe148462183c910de17e43fc87f10fde20943e78861206e44bc1518595015d06be22181af0a4226920d7c8b701c21d3c221835d0c5205541bf87cb1182263c4c882990a660614437841d00ae113409c91c511e104e63a788b70c5205541bf83b70f461ea43e7884d10c222ac84290370b2a22cc057c6670615015e0c288b701c205541bf83b7041a208441388230f4a213c43587d30f261cd409c81af206e42ac15280570b2e0c1c057866709b21ac23e5c8b701c21d3c314815506fe0834a5b9125296a17dc05680af0ff21fc43d4878f104a1f3c09c87fd210a0a9402990a30f961dcc1ee844d118924fe49f844312a525b61d288ce92cf259c10c83011d4237ac16e8d7492cf450c4d549658b0a4f5a4b1c57f0c4501ae03592d892c324ec0e2495f814e17cc141495d9c560b846fd495b81ea00aa4acc1db02f519a6370866892af130491946b389ce46dc35982c892ab4a14203494f8ace22442e4494d89fa14f40f191cc929711f40154813874a072a093c04d024e12fc0a745c39026089a2e0c673097a42ea29fc5c30a7e17024a3c5a32985005e00b8b569283005c8d94837802e20da28dc0170a351bb600b86ec88a7005c229402d802e00b249ec017158124ee00b91729273005ca484935802e44c2305c0170c1524ce00b938c925f005c9a9492b802e45d231bc0170c6d24a600b93be924f005c9724923802e483a490c0172335247e00b920084ef005c13b40d5802e035248ec0172149246600b918e9223005c894490d802e438a481c01721a523fe00b906a91f7005c7f84167802e059a351c0170d4500ae00b802a8acf005c2b348f38dfe1802058c0b107e51f7e3ef8dde919b08fc10a947f204d204628b87328f931d0432f47ad83da1d2a14fc23f053d1e561c887ac899b12942664401892e10023b2c37f16f91c2e1c888108a5f1d5429742c18aca0b02368c1990da11c1e0208a208cdb15f433646e98ec2411a371c1ff28a9047604e811c8003000460540ef802e0a7445b80ee8dbb) (ReplayFast.packedGroup 6 0x1f2a48dc7cb096a433a48bc5e5122b1bbc2b348e9801e23a2487d1610d6e159a484ca3700b628ba379c6f30acd241e7bb8b4c920b251c20a46b58d721ad42b345ef8bde1d2a050c0a1056124060a9873291ef2a2450c8a4091e31c4438b874a91df24e439046cb91de23c47cc86cb1f1d23c636486cd1f2503b607693f091df3d5c7aa86c71ea123b639b837891d716a44d348e9803624f20e3c1eb03ca071a473c8d11aa9212e425835491cb3d5c17a8d9285870b0c2b3481b90363e1a471c57f2949238638994d691bb164446e48df88e64ab246ec56f1855236e103811291b30c3c92c48d7898e1a7246ac2ed1c55234ea1a8b16919f0494015483d8dfe1c1476b47df907a1f7a441c05d27011cbe2c4872e90df21bc09f8141139521be4e9813b13b9209e0ca81c4904723fc38d465185d20bb46fb45138dda1eb219ac2e91bd5015e481865c801b0cd402b933d00190cd62a0800c83e3079c0f8811285f352842e4420d8b8a083202bd21f00ae12dc46782f907a20cd4068898708820a548bc92030a2e49a43a08a7487a3031422080a705290cd6023858305f2003419388cf0a1e220a02bc057001a0c9c2d78047066a0f44467921f008e0344a0084410a2601fc14a9179014e252a289c8cf01a25004023800d064e0be48f7882323da01742ce89350ca10f4602b800d064e16bc023846f00ba0f440688335866a022a23dc6ed0a250f4646782f9243e160c22082950e4e45e42cd9203056a49a20cdc05f10de021202bc8cf001a0c9c17c8057243e1234992819b086a11ec46884bd07a2209c1448f2c904f0ba47238e391c7a390c6ed8e451bfe140c9618ffd24990f460238583064e0314068850f11a219d406883d10591143e00a88fb064620bc286c7390e8a197223dc00d11aa015a1e8c01b13a9066e467800d064e0be402b921f0b06011c14a829b2802235c8bc8827014e24d41e888d303350f461b691be8337233c14a88d722f2500417c8057026a487c2c1804707a212f439392030b3649a415a894103de066a1e8c8d70b06233c14a882722f2487c0068327008e029c17c9401126a49ac14d8057026a133c23d850f08fa1434863802b25de40441e88a2c91af233c220482f905e017c04248d5a43e234e26188d185d20bb472448cf8c3610e4006832705f2160c02383d70b92156c2ce88cf203624d451648cf8b060c9c9de882f11070f5c516482f864616742e446518ca228f2006c00d04b6022c006825b23de01744178113040e0d6a417c00d04b61744006825b0872160c417483d85ea293a417c5cf0b36220c1ad400d801a08fc45542fb89fa2132006c00d00ae0bd46f0400d85f2160c023800d1d864a5c17d94f50b911c9e8bc90c72406416c93485c903d6181217dc047252e155417d8431003211be40b808485f7011c94b882e80b306942bb91a4801b015c90f848d264a011c17d8f6d252e12f473c8f5d1c223d7c7b48f671eca084402c83dd007a140c26b811908de20f43df800d012634c421c87271ed5233660c942885f74c9490f80471d663b0c75a9297097a3aec17d8eb8919740fc479433580e20f5c29b80850e721d7c96b833485f7213417d48c385d636e23c6c5e90f19015e455825b243e011c02b88c3098a205a463c1250cee0522461c8c3252e205a02bc8ab04b6487c02b8deb1d6e35d426488c585d63c22461cd6b1183351c45fc2eb1b0122ce78a86ff1e35015e45988ab04b64c9490f85830b5e011c03881170a7214dc42680852036078439c87370ebe4b5c2e4855500ae12fc28b8431066a3aec7598eb905f63ad219ad1e3139a22ec9aa834b066a533c51848bb961a117c58a4057a3c635e46b589cd00ae117c5198b14916722ac12d921f098643d46c08d4721ea22b61758d6a9157022c89385d08a8f18bc2a348a9a0b610c240dc2f51b391ece33c82c88f5b17bc21845118a221eb228cc6ed0a3115260e5836714c10f7e45a872918b100262b985db07be140c33187b30a92206c3b88008833b0674015489f85de0bc46c048959bc20b946a3486f81a24ef2043c58310de011c043486f8c664eaa427c76b0a7d213629c853703c64832416c16102650dde97d8376901f28744ae8d4c810f203c04348278e721d142ce92949047160c2e7482186da22d23fec1310cfe2f723e9c1b503e51f2e3e587d31b8212bc6d547d3892e12646d847cba8ae37223d2c6eb07321c7a3d1cdf71e4a0944664478d85164e223c3c1f31276198239ac10b021211940f946b3a9021a62358d1f528cd19de10089288ccf1d349ca424783f20e3444f824688cb06d4330407b8892015403d84648c2b085438687130c1a2c242b3460b8aae19dc1929421223917362f4828b0502257c39444238a86108a2e5d03f205516562ab85948b2f1edc3b592988b2b153c2e545478c121972299c39f06b5089e874822686a716141a944ed8922485226cc2571845110e00791aa8853202c41a8546883b0f643da43c384ba174219dce1906820cec51c43a3808a05221b4c58129a90d4e2f487190516188a004d12b0012073a183c5dd20610aee5c183c2810707f4041429f8c2a240c016865d0b8a182a138d41905ea363a106c6090c26159a02bcb25165613dc51f405184be022a011c6b302c613a200ec5812571005601180570c66005400e89070cbd))) (q (q (ReplayFast.packedGroup 6 0x35da4dacd7117763bca094d3ed0cea04b409489b5058d28d617a8dee8ca3194454c432b865628d257fc2ef15fd216e42d8e8695ff0b7474d4a259bc602d690a8ec4811329d49638bae810f021c045898703e202d402380890675021e05a804716be021c5e58b2b0866289462d8e6e816b2bfc2e880b517960f5a5ecc6750d412f5617482d31bbd03a6520813b14f502d619d808b277a261c0f88bcb01f603a46b58eb11d7e347475e81a501692f4e75d8eb1179f12ac6b54bcd9bc235ac16e8e98979746041ad4bc5811642241ad4bc3a6ae535a2f7c5eb0bdd2ef62ee8dd49183192478c46518ca223025ddc2f51bcd2ee66f482f51ae52ede1798df696d308045b440e9a90603a40454a9395262f5a2b1c5630ae22fda19ac3351ae92cae21e808b28fe2caa074d0b901d20e8a5cbcb971be52ed6626924f0c7642325d9cba51bd52ec617a8d74975f447c5d4c273075526864d08de28113081c8088088974f28c41654ba59aea2e8e17a8f08974319246fa4b99946244fa5cbcd7d05ea3c9214cc7df05312d3656b8a2709ee2b724bdc97b1595221e5a38a49110e2c5a49fc3bd127d0cce7c28d3b034636da198c33106652b0e0208b4c944b3b0468e8eb71d7e3acc9858de0866f3b0475b86491d7d0cc61988ac3066e28925cac19501492e466ba84b31e11236e48f88da971f1d143a086810c6d2e3676b8d6d096a3b125c2d03523a92e0e24b8fb896fb161c1fe45bd9d6216f46b54b73a9162dcc77084af1e292dce25484a51dc520ce419855f095a3c825adc54f0c451a9635294511d7e1b1c7614b57800610f25a8c63708b52d3601d8d069657520c0238b25923e4d6a1eccdcd07b21ffa1d2c75507492c3675b8e631d663a1c04b8eb496131ad449a4a6f8b7229ba57fd12701152b1e56382ef05ae3632563cf3905ba3692334cd7d1be60b747544615906a19aa279c61d0c290e961a583a487130e24334401f89e6007a229c15508a509fe153827e841b2b1c106460b8cfe182a454c577178d0f1e3aa83c684ef1b5c13b47a58cfa22a2043c08700191d763ae87a4959f117c87f4ac7a24e00524e2c21f1389112e22f844a93170ed44c54ac183fa4a8a05ac56f01692a666b58de105ea3b0a549d01d04664662548c2ef05e2365a1a4c34915312a2604e828924de00ac13dc19904f529fe6f38de91b9a37ac04b8dd494e335bc6f282dd1d3929a66bc8def05ea3c6a533cee91bca0bd46b748c391863652532ca9f156a2adc52c8363143d06b60fa81ac947f29c451f49bd9d8e26f47654a5186424ebc47d4a3fa42e2c6251bca39027629ca519c29514620a1a492c49b124a3e82518c29506da0a6a18ec31d0646086435a4935a75e24d2517c345163d28ae19f833d14a1288e19e8a4884f7055413d837a943b296455b8391154924be50e8a82906307e43a88830858724bc052427b84f60b0c1bc4a21a4b209820b3c16709d528765358a8500b629a2052c0a5050d286e6618e6d048637c248dd0cf1236436c3e5490da42a3ac2308c6110eb2243447f9160921f243c3a547df826a1f7a50cc1fd03b30e3c0ec4a118e764282489cde3122639924c6c98d04320df2454c371058d031e4548566817702ec063802a93a70dc49694347875e3aba198c3470662288a4e6c38d14c10e2e1c58ac69397535c918438387062e124e4c15d226525ee1c7838d14c9094e88783c8849309241298e27049a3372129c24f04a6326a124cf551c1209446694241848238246e882491c4d09064bd824f048239fa4e3c4b509423dea1e2c7550789242e48583ae86930d24567834714550d261a4932286672a4c50d8333152127165b38b088f571eac56a49c395be2b2c530870b15b127061218e64937f3a247658e651d8e025c76449bd88923b22087c209021d25ee73b82451ea902a60f480a911f50436067820120de0434614810f01d225ea358c6b11ef11a66a6b86988d6f1adc2d644019d623ad475e8e991d7210046f049bb9bd639a41208eb69373379477482df1d3926d61dd81f2936341e465c49afa9b64c224d3c4c30d391dfe2be82430efd26264c49202812f178404b84491ffe4a3a3d3c00d0f4e021a4d2cde31da6094465b49a3a03a28b238ec7590e3926866b682f51dad267e3ac86110059266e2b7856b1dcd261601f8d4691cf15dc65148d182162612461c8e711a2230a4cbd3f5256926560ad92490619264e24092dc84fb09f41b689918d6a0c92101c20325f9263e00790b6931b159c891891e9313414437a46d58ea61b524c2c1091fd61a8a4aec98512ba29024c2c13f028228424c1c5790afa4ddc73049818b021c3ca6046f386fa1bbc379497f8b02535c34d497d8afe5344a5087170e2253024bdc0e701a925e65a8901c92ef167ca72491587761d2c82a891492eb1bbc1be4973817e059a37ac6f5269525c62c28b550c4525be30e860d0d6915860cc81f302520df22a9c5610aa6188a0d6c13b035925b633d90ba92d32c643468b168f931cdc3e4496794fe40524aec13b14cd254e035841692973f4411a49498e7e0dc419249459612538a4a0d271059109fe13f81e527261554a71493f8d6a1d2a032c065047523a600c88e885c338746fc82e11a9524f60358412926f01347fb4023a0a2008a494c9291c6212cc71b4929896212d472d49258962) (ReplayFast.packedGroup 6 0x8fc069d39118d902969fe80a50c42034c130902701b22adc50f8aa5143a296451293e31499034e31085f5014a0c9c1308291204e09a440d80d29a172ffca59884b840a1aba40dd1af0522409c139881a814b0d6c42580d9014a188467bc23f1a15212e4258621052217a466c8cf69a172ffc34e8d05891a289267bc23f17fe3b144f88de2814b0d6c66f80d919be081442580a50521337e11f862117fe378c76b8a2505ea123466ec14d1ad902962f480a4967312340a68b3899b73b1476b8a2509523b3a66cc205014b072485780a499a705343b24cc1820232e2658cedf1dd212647714caba896126ca514ca9806a00fc63f4a9b851a0442069caa5156627948478a9a81830304069802a99470c3c9394c9b85b22bfc6ef4c85a8e6289263dd195202a49625f6cde31da632dc7638bed207131cea6383aa98e3485477140f588ae115407a946c98df27c476c4c6d9bee31ae4f88ee898d3341c90a8d20949b3b4c65b8ec5149a3992633cdeb13e23b7205bcac3242a02da632c0171fc60d6c30f83ab033a245c02784bb0d01318e0ce826098c3220462fcb5513220d520e1c1eb03ca070a62dc1eb03ca071262bd02704c2308a0cec355061e08bc11883ab0c3e005c379912303390dbe0f4836f064931566f58f0504a232f2464c2151191314e6f889f11dc531466f88f1d04a2330a625cc4b029e23ec092832497cf2f9c6284791956e28145258b2d0f222d22547ca8f162931461788cf704863a0a5f3c2f104a20914658477998a22f9c7138dd11c3e326c5f1877907dd2f9e5e48b8317cd1cc63988b1e8817102c8db495b8cfe132a320c6410e9503c6078895a94d70e0453546b78c6e1ada5f3cfdf242a1ed47bf8e7d2836336a2ccc59913e22f9a628cd0b242a34d235bc40b0d6d313e17782f11b61312e008923a8c832714320488795d62d1c3148886989323fc38f4be79c3e3ccc16f8f80972746e454e867d23c9137e47d8324890b137c2424b89858e1d92432c1a31a81193e3278864970719b42bd85711f552dc65028b4908be2cb258fce2b13e23e0240dc385184513369a084dc891f13342478b1f095e206a58fc48f17063e9257dc73915f513365c984cd1f4e12447dd4afb8e7e1d14487478b839642bc916459985ae0bc44f88f3e87df19b498140b787de1ffc404880b0f1602dc6868d0f1a26166468240b7a47a02dc0498dd895df2bbc57d82db17112bee7a482d71cad2bbe7c98f3705be388a3a3c73f0e8a1d1c487481b89323e7219fcbe710350ca6577833f06522bea577caef065e2c7a586cb0d05da0b546c24b0d9b520b4c79d4a659a3e3b2c0808cb691df1d644774a0980264c9a499c12525a51816499861b0c0a09945324a0793ba281c2908a0894cb18146498a949267196c302c25d186e24cc3028c1b224e186c4f6460592661d7c3298b710ebe10dc29d81e50c0a476458648efa24e0054477493384ba00a4a7a893309fe4d3c3af865d0b3653d487e84f122864b1c53249e393c61972623c93920812dee2708b7a926709743af94f509fa13c401483d7224e005432e89332939094e3a8825294473b5c76a86ff1da1234e469833f1445311667e81011ae927a69c28a2693c7402496e49d793c6275c1c889e89327449c00a89931205092e1258265152902a60f780a898831bac1d3406b828a06d4035802a987738346eb8e111b9e025c7074c398d2a1a5c2b34c3787ae0cea492c9251d6130d655a8a1f09ee2aba619ccd905ea3212242c67b090930c66fe82d51c6d30ae7c98f7d093a3e22614cf2b1c160b7c7ad4c278b064882465c57711963f7a2fec5db0bfd0d262fe8fde82eb05d43588a9482eb174489383d714aa0d2465a416fa13a05d40b74c2393ca2a94555814b1565308697583ae98232ab450f84f91569302e10490b2980b01b46084b5996b23012601cfd91806302c76b416f9d7605bc6bc4c1f9bd632f41268eb69837427c75b4c19a5de159a60ac6b5064530469a7841125c2169c1914c0d8afe43520bac17502e632025ddc58321a12aa69e490b48f2301dc0fd8790949b164c5264a9f9fa2446a196c5a923290cae195832c8b53405455484e709d216a49a8434186822eec55a432d943e0cb454f434385aa377a1a0c341068629225accb591c460b9c72b48e591ca3822605c2eb1bc5301670a8f5105e23dca601cfd91d5d0cae1a083430655300631b845497ff2ffc58c839314e52d6e2ae8b5a870b2adc552838515452ffe1c793d08b87135c2e14bfd9e6a0b746ce481b903638825fcd46b1c592fd63b391d4978b0c441b781f2901f12a42498f7a8ecb1d944074787959a0e445314735958e389a1dec7130e1a24fa043c087077a0ee45e28786810f021c9cd805f0116010c39a8bf49237246c75f4bf5a302022c89380870ba20cec067804318b62fe41ac8bf51ad52fe604580872736017c0218c5b0fd22fde39c90a097eb39bc9a64bf38c923c7a5f8c219127506fe3248d7e837306fc0dc81f291833c044608f1697df0ef49b691ba97d3152c8734be79aea0bcc78441878c92061a5efd2151add2ede5db8d46924b48546f0491b8c923b023c3ca3d17e90c5610a83150f0d1f2e48d87cb096624925edc75b0d392eee1a28a1e975f2a5456e85b915b52ea62c285e30e1a188a5afc29517520a6a595cd6f092e)) (q (ReplayFast.packedGroup 6 0x48c29b83550e6e08a45ae41e9a4be005a0e1c22b0de503566f980d385be3aa2027c9bd17d9005e0278017017b096c0434017809e005c043409b97ba155c5f24017a302005c31081c3017a026c3108017019a034a05ec621002e0354027828b017a070e2b291ca817b095405e40d58136034406a40d38b0a034c02740d58c42005c2c2804f02aa026c069c255277a318204dc04f0c42005c04d901b1222005412a80d3051e0e6c89f858506aa2d54630869d0d6a4cb40f481e301a9034e04d80d9009e026c00b858504aa188495c8bfc8137013c00a801704aa188404d828b017b16148498be90cde0dba04dc62119ee005e00b834f009e034c1468255013602f40e1820700fe02040aa907d0e721cdc39d85ad0eca0b3413c861f11b6039c497928c817b005c02780d3051a02f40e1c3cf214102f610383b90102055405e82c311b6008409288ec802f034c00b828f03864f9c310801703860a2c147804f01a6020412a863d07564ef41aa89490da22c92158c8f906a9070e02780d300fe070c85480e70102005c1cd8899051e4ef41aa8bf72841070e06980170516013c04082550c424a6c3258354802f055402780d301020a3412a809b19be0334854892b01ce247c0e1928d024a0de439f87410dde005a069d181009e19b412a823f013618841aa82ff05620a3c069848d121231a41ec8de51cce00e420e8fde87b348541ec83ee8563013c31082b106aa526480d8911002a08fc02291bd029e23ec02e848d144a52cc10291e6856308fc8d68bff05610b0e0aa82910bd20b0a31ec219053109e6148815504f20084949936c84f31a8c13c82c487d306f40db9010802f16b400b42b1971a0fa2146c04f04aa0a341459321055e01748de82b1069e448448882c505310ac60278255051a0a2c15882af03ca4c8414781eb00ba46f40e2861f0c7a1b5c00b87450c420dba146c04f04aa1bd4021828d101e4c8448846f5809e0954310829104e624f488f88a30e7647dc37a48a391d246f445146f5847e52cc37a49619f260bd4711493d847e421c51f86f58dea2c7a488c01326c519b65c1866d1c6e15b471942cd8156042c0848911059a4db2497c39504f524266f392151db123b61ea88ed2519228e15882b5051a070a1b8c31306e21d2a3cdc0f108b5192e1d183ab024604844a4837c89cb366417a8f8089c73b9490a8df28137013c04d864b0f3502f605e88d083e3206c6ba8eff093e3b7204dc04f03e2021c12a879b14ea020431088a309c6139427e809b27a642248d1891f01ce03444c38355064a312c15e8c732519026e104808728460a3c04d908706a9228e5b18c4c8f37013c0f880630c421e6c5f4905d0d391e6e027806303e202140228013010e08fc310879b09fa034a443cc711be1206e76e92151bd51e6e27f8c4d249e4b342ab91b48e630eec162464ba8f2034421e41f18c96013c0438255010203440cd898703e2045c104935b28460d540c880e727a62d4c351464b809e018c310864b0b0a021402288a28c97013c0318085008a021c11f862109a651945339215272237da2d1ca351af10fa65ff8a2485ef168c927419d81e2146c22b4191a5a224f20b2c26106b501e6019807881ef503407980f70825057e4298354809f4ff4027815f040a1abc06c8abf0c1e0054310857f06b60d5411f82570d6a17242ab8be918da4e440c882cb064a07a40b280d5085a319c5b8868d23c5057e02782f709e218842bf85af0bea0c9c398837f051e0a2ca4785d10b92412411f82b117d206741dc8763072a0d3ca60892f0db2424496680d309fa2dac484881b03ee1e6c5a38af7167a2c14575874f02bd06765788c6d12d24e4424684fd033a31a41f487f710fe242466088870c964dc2398d087009e18842bf948f0ba21724685823f17d21cc437acd0527210bde97593fd0c42013c4e0828f051615fc2e48557022e472c2bf85c90b3e155c2e8823f06fe2bc41d58c6d12d24e442468a21099631a49f58135033a0c9c1aa83e9236e1fd424587d70dea0adc633896105ed270602786210afe17242ab91cb009e15fc31094d5210e342c4e04cff99ca0b7c665436f87560dbc1aa4cf39bee39cc1218cc899d313f48da4cdb83ca14ea035c1bb00d525de4bb94d086df245c1b782bf06f933464f88a669383378c65b89c119b533060808961192d31962bf8be90b912ff60aa8fe918bd2bce0d381a919fd2936386871329812886a1784d2943b33cc24e8ce892eb3b2c78482f11bd5258690a8cc119a125465fe82ef05ae3622484c9d113b604ec4e88a01140a280c4ed89fd03ea1d3c4a8404fa302013a3cdc79b121204eca02481b83ee292c57c8b07165a04ec57983b5103524861dc834f1193538c130481b81c64dba407c0ef055d1bce1548920884b0d3c510419d9d1648546ea415f8c52057a05bcee91bee1e8c4f840a5901e1092027c35b0c420294464828f04c202dc027828b051e067205bc0a50c4202dc464869d098e09842c28be925d63f8c14583ab0de6078429c40b7816e0d6a18ac30f053102de052828b051e18844648261016e013c0cec355033a08bc1028960816f0294130821f16ce08fc145828f0c42232440d848d06aa3f8c118822f062e005c4ba84bb18ca0684102814703220c5401580a3016e26e24bad2eb0a720eac0f089749037) (ReplayFast.packedGroup 6 0x1a8a51ac0d122720824043825b04b204245f788df07ae449c29d87370e7a15847f58a4521e628d2359c5810d652846239896291bf021c12c88df142229d246fcba901a2449c46f4ba9810e085c50a82590102096ca11800d1752082484194230042085c2bf91d7163a17a4584928d0a763f3c3994ba9a8462e460068444942b020448f86a3013a4d6a26ccee9242a37da1b4c3691722498ca3e942a86d302f4a15946306d23c6c6f78c0f05e2285476784d9061e1ff409293f3001e3f4426581bd02a12e46a2e942a971b125c5d6494d88ea253429e873f26f92e2e3a5831329c101f6019807c961b3aa465982511bbd04ce0f58132862f0c5c11b49fb96662c3c591814b13f529ae6838c7904a234a2531ca55175e3312464c75b0c3a312228fcab1155a147c52c477f956e2ab428e8ab085f3100c586421185f2044410893c121120124067929b04ae1bd61aa8bf706490be617c81108c7b25ec37a8a5e85f3084417c80d1019e18f40a68261047e1c5c1a793a1061e462c06885f1091a10e40678a6b14491c5e8c083548c7b1c5c46442f98222422406780d1224e44e41d7897b04ff525c56d421184fe084408880d1224e15fc89c82f88423044413f8b8b22e2095c89c9087019e25ec31e8211102d18f607d8a630efd084689380cf12f6160c21a9237096e17242c5863d14c608425c5d089022244e40678ac1a7fa0eba3bfc4e5190e35343bf8d6494fb50c4560427f84fe0442531d337144d09fe067827e924310e439144e589ca387a38bd18b04c21c5c38889c512420e9c1aa8fe329a608a48ec4921a316081c834892084ff44e414c8a6301a229f4103834f07aa41a482c826123161cdc939827f06f529f6a0982989283152c2a7894094c70a6406883af04c20c3c103906914f92326893828f075e5284103834f20d22322385c7170e22298a166cb1515022d043858b4884f309e41664ad189fa50da53ec3cf062920f65418a7d09ee285a381c703107a3c9a380cf1f0e023c82108cd9f1b4e36a46b282111b350e2e1c58ad0842308440044b898ae615ac7924b83a07a1eb438d48c9a31623225b5c9f119fd29ce2bb910d285129ae539838d14d52da62498ce0963f177458f4b63861e49f45ee4b5d9ada3b3424f8ec496a74e4476b498393063eb2593c71b18821c8a592c54b295d2bf637984ee825b19d4096440d881a46da539cafd14e52c7e2b98b8a96374eec5304b0d963a242a57fcb2708212bde3a3925a95e73d344f88e088e6b2b1c58d873495d71cfc39b8ba895cf15c42b6856b1cc12b8618790b48a5b0694296413383de04cc07844ab9dba12ac7804479804211e40b34023a36e008a54ec2d71ad12a463c18117184109f6388860d0c3a24fc2b3827d276d2a2611491ae94f332042af8cc894c7183448740d58d8e035251ac3a917111ece6b68aff1bc51cc639887b2942b3c6c75282df1bdd274e77e8f210a063c4a4e0c4af092e3c4a34cc5850d3126f69678a14895712ac6ba49ab9eb60b7c795499f8c36005a4c6cdeb1d960bbc6ba49819d323abc16c8d6a84f7008413d828685870b0c7814833829e489441949619e1a127479044658c36048a0f6c1ed08c9241e3ad871e8bdb1cdc48340cd819a2da213fc1eb04fd0aae2f682aa919f08644674955802a449c4d547278b021c9a4a4c217151125160f5898c927b0f744aa492f8e2a260213ec21704f9002624c800888cb0784232490989ee4daa483c74113a523ee4cf865a91f30c9c48348ed96b61e2a3aed1470eba496a474c2e725363cc2418c2e7153a3cc2054c0a918291e1e5738a6315c22b343c38521106123967658d2303523c0a46dc73b241523569d693b08943340c6a184a11a79228e49d81c88327064c0e4436f828e0514015433386de0cca44ccd931ea606946974833824213ba3a3c5e9278a451a37ad0d70bd24f121f7c3ef1ce504b616482c7025a42c235ec6bd05591b5e3ad90dc85570aac9c942db85b6377a179ce1d13e23d6a173c2f30dae0b9c46a8d4c85cf0b9c1728d6085e723945488e1d05e6352a379c7390e8d1bbe35890d100511b5e17482e305d636a2368cb0d2815187e39c93b4850b187c14293991ab10f7e1ef84ce8c97115422b873b19b518f66d18e2505ea3e5a30fc9611b41159622c84570c76105a2afc2f5192d025e6b880971acd09e613c84b3093236d220ec8330abe3c6c2598f1487b32e4478143158f4a4fcc4a2412382460d6a07ac725269203d2091c41d0516005c2c383150c4210cc09185650b9241242cf845507b115961308047010a220c03183d994fe2e948f18b710d1a0f6220ec017024610e41b394990c4210cc2b28047010a220c20e45658c4210e45ff8a6513b511769a181c4883b0d9c542856508ba10722b2cecb08bb276c540845f14f1107678487031e050c56091831506a90fbe6b182f51b990f667498e731de6025c77e43b98cc61994751436f95e61172166c2791f6212846db42c399860404693428d9e1a35ec2508f2084f336e47d9849b1f6907a66e18fbf09423eda091c35b002e048c02690f50b0e4bac12b8149253604841aa91f90b91048e0918017009a07a426292eb0516188400a91ad18c5048e00b804d0246461426292eb2535048e00b8439009a07a4262812325d646b2091c26102464bac0a441238042))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c07583bf0c22085c92d858726b6419c08a8a1514ba032c0cc812b1fd607cc26885a709fd15a652e947a885b0bac75b408fa3b244e4047925b12be161c21e408fa3b2023c41b40cd84ce15fc058408fa3b203244c3828b011e17a4066840325360a1c1bc873721410336066828b0c220b9a066c017011e0a2c4248611134102c6a538266813b3f5c2b382310591023e8bb808f01d6442a047c5e9172a4764903828b011e4e4c989408f813a12348ec81a10c2203ec2f4828b0d664e2458e85690b0e023c058409d819a47642f4925d19b2173458e842d013917368ec85cd22dd03362f48011008a475c06682868c2319bc2c2913924b6194c23e86110cfb488c40b466f8cde44e48e5466f8b0a44e492d88550cde19d42ab8653010e161489c925b00fe020411e819b284119e626f83548cab0d4c2c2835506b64e84a098af68ca7161454d925b06a6085c329811123b229748c593cb1239194e2c28a9b24b6490447084f3042e17a41de835314ea2bdc14180210591184600b8bfc8c1304ec04145a792e64ef2275c06d04bd105627584e90b4e10522f3c403119d179621c80168b5719242ff443f8c761154207908d25d210fc2f2863b211a115420792e90b3e16ac4cf8bfc8bcb18ec22c81e508aa103c846859f13aa47fc83f85550a96188c220405180a20992289d47118cd11ce18281e8831700cc7ef88af0f6a117c5fa40c39ba6404c66f402f812600bc08080c30ef901f61288055006601f47ef904b0316165c0fd87b50ea64a04a7c44058ae219248018404884708fc043441785a23ab2204c1012095101e02a876908110cce2ab9127002a1ad48fc8c2f059508361998a60813b45e404e843c83cf17142bf86530caa53d42fa9127002a14ec8a1918103ce101c27f86110d32186c10685e70ace243c33d86d90dda10cc20b8acd14522b941a58786882f05343e5420da286195429d81e303ca079ca7a840709fe186c2e28653224e116420b9137041a1054a6e44178ca6195429d81e508b2449c00a857f03c2171428c81e303ce53d420384ff0c22105c2bf85e5122e1bdca6e898f2975105e304890e880f195429d81e70ca6449c00a84070e7e105c211897f224e005432a853b03ce101c20b91810afe194c304820d0d6a19e41aa8f30884729344834417a302450c30d929c880f195429d81e72302450c2e2857f0ca6449c00a85e3122a1d2c2b38939082e101c32a853b03ce194ca6b867d0ec9105e2bf9127002a171432a853b03ce194c3a594f509fa450c87a84430806105ca7685130c3601ac21e44078c360eb21b7c4c728d20532061c80b0ece01542248423080d01ae024883b0e7a06ec0da801501860dbc7e8804900d607048b58919098a12ec27884fd2302445c8bb91430e6e1cec7f6879b0e0611cc50892e28e074c7c656826129391c0651187030e01343e02481ed83d607b239ec73d03ce14ea424c4c5029903b668784c507fa152c100804521421ce439e84ff109203b44194d0f922241da686c9d51a1701845fe4a4d8b0a181c5264d05898648da2ddc91113aa16ec7e64d03a82216043398902921b1944135814d25361234026890c99ef03ac08a4b938ebe43c21bac19517260dd207bc0f723c1338622a82ab08ad0f4e1318174840f081c1e94cdf807249b2122c245261533062ee9033205132c601c92432851296e09d8a5a862f1cfc39c89c5062d321e39c83130e612bee57d84e698e72f942d0802898e31624261884498d319243004bbb84ae2eea631d289010d31862cf84628347068c5304c4f897642fa625c5d121aa1812620c04d098a461261dc71912e1109e006842722ae308600a804512221e6a5f7d4290aee176c0498bef0f6a29cc40591ea8b2f15c412885972071306612a8086976f110c2ddc05d001e07b40dd90108a8750a420287b70a8616ea590c8b514a526864d0889f176d28be0e6874a8aeb15d43248b20945729045158a2e90272f9423847db81b2204c91c87da820707fc081471da92a1c72272cc4f09c92d9e029824300f9270689390d5011618121a4c5770691117622e81ca8c83087c5b3870f230619024b0ccb11382258242dcec11a3a216c7584c0f95fa13fa5fec25f010d02c64dc8301158602c25fbcc0517ad2fbe01c924726092fb601c803318f1052e5698acb13da052c56d4be5847e021c3584bdda47a45945e34ba984220d6a584c04525e528d60228087257e097a4bbc54f0a964aba475c26702e9181e3ac85810e1a181c32988e11831237e8289203237d22ee53289ec8a6322ec4fb450784ae23aa1b2c3652109063e0fe84f70d560d2c5df411b810e05d204ac34b0ea61aac27b862901c207ec1db815d0a6222f484787f50ff21fc43ce884103be21840bd84db012a141c08d836500e601d40c7464f8696193a41bc0870221045604381148e5712ec91246cfa58641345d646b38516496a241c48f15a911f651a935b01ce508c992800d11be021c12d825900fe020411f91270e5600ac41b91270e5611cc9ad80e7277a508c1eb9139088a15fca688b090b3a11f44bb84ef09fa120c09886b3298a28b436789f1187511f69ad80e72846261c1048ba9087a0824218853908fa13fa41bca3526b6039c043807f224e1caca11800d130e082441b8ba98a761cdc4084a35817e021c8938a350e56) (ReplayFast.packedGroup 6 0x2c08e93730dd645dc1d383fb07ee153c2a680f3050e00845d38151053103ce30e875b0b121c6c391800b023a4dcc3759177074e0fec1fb858322720ad415380f3115e0214130873d15490ad61fb9177029a18742c492c7056a1d6c38d872305321944159c30f0f49061e146849b09663c4a005d3730c3a1624391875b0e361bac8bb83a70b064e1c1bf92c7219a40f41fb854f22720a5405584350a76078c0f282b308b2002c0438d0d1222095487b400b829a16242c1800b04c2099c6518298801716242c1800b030e0f6655c8abb154e1fb44f341878b060d6c5f2400b829a0f640c3851f001612cc3d1418798a235ec78f81871e391cf639e885511722acc310829504d21f6c55186f9143e05340438a5b19fa35fc6a38c8114e61d0c2ec87e28e7b0e74139877486cf1cf41b345e38e7a178a107c73d041d16ee39e85ba93e71cf45d449d98e7a29321f4c73d07d11f3639e87cc93a71cf451746078e7a181a4e7c73d15f51c2e39e870a84231cf410843158e7a0c524e5c73d1715271e39e8bc486e31cf41b841918e7a0642242c73d0909194e39e865292671cf449949bd8e7a272a4cbc73d153d25b639e896c932b1cf49b649938e7a2baa0dcc73d037117be39e85ee931f1cf45e148f18e7a23c2487c73d121d24be39e892e92a71cf44a9497d8e7a25f2482c73d1209252e39e894a92ff1cf47e849478e7a251a4a7c73d129d25ce39e8b7692d71cf496949638e7a530233dc73d0cf5253639e94d692931cf496849398e7a4bba49ac73d23bd248639e901091231cf444849198e7a405a330c73d0cc11d2e39e874a83e71cf40f94475a39a11d4a3a491780ee28e2477c34111dd24562619144921b351c6b88d7d19021f4c03e48ef94b22ad44f28ab3155e287c9a681f728dd238e0438a6289e707bc4f9438b8e7a13ca1c1ca6107060e2a470c6ad03ea403436a41f583ea4dd246cc34b283909d6114914b04ea24d2468c4c329e9211e2c282150cea22042b3870d0e26271231cc8470c7122be11f8087204d228e8f0895f19c11016202915b285121c62248ad290cb013494d424b8e7a092a167c2e3059e0b946a448539646117c599483b97b614ea41bc0390aee2f72418c04d00921112417c01712e11db61a2876c8fa715dc2b88f22884b099c130842511b2242a3c6ca41028228320c0c18123e51e1e25f8c26845b08b44ec89bc8efb096c3d340ed81da21223bcc99f05351da62d08aa88cff19fc95940af8df224841448df71d26274c7938efd11ce02ba3aecd2b02023c1a379c6f302cd1d4e25e8bd082874c540a146158a0218523a3c747034e069469c474790ca3e52239c9c721950c1623983050966126c7dc4743a9be276a31cca5714de29b2152c62905490a2e65a8eb11d663afc4b592f8841f19d410c8581129e1a6a005c23f001632043d3820e80170a2c11f800b1afa4354836428b8b06083e6be800b8016351a017c055005d002e11f8251010e3202004cd47041e0ff46bd917f1aee12349118d810532268432880bd24c235f46b184230b26002c67e8435087235cc0048d7e8017358c2c9857b0cc6011c3a18d7f086635cc00585e11ace023c1b6878d051618e404247438dfe50a43dc902318d235d22f1c56711fe178c390473f8e7a2342381ccf721dd158639e8bb687770eec2b04479802611e2377c1e711dd1bb63ad903c8d6b1d7c80446998e8a321a2f6c4fd129906ee3a185ec811f449c04740db8092036c0dd873d0fa5143e23e850e8cdf4ae462f465f92924ab232bc47d105d195611f86ee884b1094133419d80860672329cb7b12d918460aa88a28b9b0ce44ca45a799da28722b4c37f1935128639e8996890718cc4c943bf95264d3a1dec58507790d9e32b863313950d6627e88168557449c155829a85f330148db42ab811e0a42154c65f0507079c32e424b8f9a0a0a10bc4df06ad03ae9668ab081431d4c3a78b4a811b085c075861d06a6023427e80a122ee421c34f83530cea053432a874710a628b44c042178c3a023410b824b05522474075869509fd0aa612582ab0e8202843ad861d011a023c2f485f523b20a0c4af80190aca4c74154875d0e3e0dfc62b42a9a2ee023c1a9900b288a0d9c8138a58849703ac050861d248217a410b8353077a23848438a2d06aa13cc125428194121cca13ecad118b108b60fa81f703f2273a0e9c87113f503ae3ad808d014203ac8c0861d22ee17a410b81d30d6a1c7c1d3871f06da0d54516826a83a746043ad808d014203ac38f91ff03c607848bb83a706da074c17c829883a71c7c920874b042e074c154827d06aa28b4649890d1bc103ae8c0861d0bd2085c39f87410dca1bac38888ff050242b444980eb0e4a006427e84130b5a08b411983591061066625081991b02126c69f4199893212cc680412b8932323208accaf022a358424d8e50822b12642598d5681d729748568893002252ea050d3fb24821d6c07588e329a24bbc37580a081d749048a386eb25de5342046c7830a72081408b808f0bea25ec04692cd0295023692d85370e6e17a44b181170a7208142c3897b011e15a42c28b5b03c2045424684d31442023421e895f16f20de416482ff025603ac1148778825708fc1ad8248822b120c862841d15a9023e047881681d70d6c0ba408f811e03ac8d191390412)) (q (ReplayFast.packedGroup 6 0x27438a867504321a5c02b409d809619d410c923111f5012e8bb8161073a282489b804b1f9a02742ba8581055e4424a1b8597047250fc4578a96847302748bb8161073a28241b682af20ea15d42c0854b0cea0b2489b8219061e08e4133851b08750abe2ba809d22ee05841ce8a09009619d4164836d0e2a0abc187831b0c82452c08d42af8b020e745048fcd0cea0b241cc836d01561c541bf88af055e1cc41b886bb04be42ec2cb83d8855f1604504874527f2203c157804303de147a2bac04b23a502763f1804b82c20e74025809c83e332e490a8c96812f00cc04b409d8d2e19d48bb8161073a2824164913707321c5438782190d0610ec28d809d03e215d461c893f2912166c47e88af11dd15d62f5851506e2409c19d847083e31c543878219138a0c6c2f78c38813b086428d86970cea0b2438a81f1063608a42f7809c83e324bc1304161801645dc33a82cb14120e84010801316fe0b1c45a922f0e2a1c3c21d89e302c21cc44e5831b0d7207c42cb90611cde0cec49241f184ba097c2c0865682c345dc33a82cb14120a241d0843b16fe00840f88219058e058400d88b5245e1be43a285eb25ba114431b863b187241d42c087e9047e165c33284e30aea37947738b6f1db115d62ba851393e237d20f8c6750596006c0108b7f043221840f892dd0c6e18ec83a85810472144a0f8c675058e22d491787150e1e1cc44e5831b137607c2430c8b5245e08fc0f84855853a22dc48e482380224b523f6cdf105c63af23f4c35b164a467a3f1c58910890c5e18b88ae8ba73aac6fa82dd1afd000600085d28fb700048d047a58002262a3cfc00120011e4e00092188ef70004431477780021dea0efc00103bd1dd600087768e8700043c947418002219a39ec00110c11cc638a870f0e951c966bf84b11e3d1c2649089d48ccb19944c28de48ccb010401e8d6e8ad31ecc2b48a9d1a8d19666ba861f85ea37aa2f6c05f2379169614c830f0ca1165e6558b2b2895162e11784de8a53124476641b983720eb227dc03304863f7a277c18718c912662c287130c1a251c2b344138bda1ce4209447589ce187c2744425898219cc4b244138e6e11d21c3c1970e110d9e2b783f2866333544f88c98860f1b8c9ea844c860b07fca5842bb80c61e6a146d3911b0109e6893847d042217420ccc7591379061e38c815513b103967598ec11d6e32d475f8de10c92165a04bc577221a3f7a005c09700161d4c02586210eb614dc29d84c3039a078c34f894d18e2245427f8441001e13bc27d92da80971d6c025853b03c2025c29b84c30c2e002c6388915088200441b3875323060392025c783012e245400784c3009613fc6389239001644e400a93730eb62c940e6875306aa23fc3a58bd7120a11442a487190881012e04b804b24461e0a0a8c00d00c2097a025c04b012e1c3c005875b02ea258c133404b812e002c89c801522ee4dcc3ad804b02a21c8430684390a6e14ec91181e314c209740148c1511ca2784198909e82a3012c0059139002a1d6c37288ff0236097c12e859f03d20032025c097227200548bb93730eb6012c39089c50c1a0e2c61c8675029a4cf44c0404b82a20134025854882a3002c89c801511fe168495f88ea822b0a340c38d770932360204bc097091a002c3ad81151fea004c8bb814d26e60544593861712c61d04375871112d61d920a8c097091a04543ad800b1fea004491b9139002a188438d88230dca167c0f48b83088103ce079830519ae3602095d023205904560a89177012e12340a6800b22724dcc3ad884507fa0aec37591fb0e3e1c6c219808d0a6e14ec29481e1121609f408a8199025609e4080886f1b021a3c17589df1416091c4fc42e1927e1cc215dc097091a002c7fa801307fa21148bb814d22724dcc116875b0a76078415d88b50eca0e9c310903d258e25ca15dc48d029a04540cc812b02a609e4080886f1b021a3c16f89df13ea0e1c50542b59a2a069472d4271a6ca097a0f4ccdb16a105469e18a8c812f025c89c801502a225bc8bb875b0a6e212429d81e503c607842198617087218842fa937316362b5415d84fd0296115c2b284590e4a0fb400c93ad163a10920a8d17726e60d5451681e8812f054404b9373145a1d6c38d87230f4a0d54119c2e10466293a136c2dd1d5908ce16f826c82a345dc0a684c50f05025e3ad871b0dca1bac0059139002a208c866917702a2168404b804d0569025e04b8150815f08fc2e840978eb6002c89c80151046167c2d093730e4645dc38d86eb074e1b9437392c7219a40f429d81e303ca26443f4845b116a25ac13b802108620a1c5198a7f015e0fbc17a8ba5012e2ee20a8c75b0e3619649b9872322ee1bac1d3800b22720054411858b0dce1b641bf92c7219a40f437c815107f2234c1388865116a25ac2678021003613f411985ad082614ec8d781e50aca10d451942338466328c54c4271802a09c40108a5109be08c41ad427182920a620a8c22d029a3fd45878a7b13322c045208b33133a004c19e813b12d636040a887e30f3e09c43328ae7060d10962a488f1084a16943f4451f82ca0c8a15dc75b0a6e13143108617087225f42a442b5a45a100c26f41e984d62194328412b99d636040958c8e82a32c3c59882bb160103ce18281e91b0212646dd400b8c3a1d6c2c4871b0e46) (ReplayFast.packedGroup 6 0x173a202c2510809118e231803121f911ee2f082510b5510a63488d8088231dd43d042db85e20b6a1ecc76900360b2a1b8c371080230ca1b8cc9925ce31fa1a4c13f0282285a101c3270406234a05dc20122d6055405d81cb028e184218dc39723c90b96018865a8587191c39e42bb824a3022154c5b9010e3312107c03104c1015e87985810eb2181c02b41e794b61e320ebc031115506660188266818f49a4220407ba03617b48de805d01b500c601894f480970ebc2a44043875628c41d740318062146c10780c70586010415480430b8a08fc02582e903ae01ec0cc41d78586012c17482dd0086171c95c8e9880970b0c02180c7047e012c15d869c80970b0c0eb804303ce449c377804b1ad60b446b442c383ae010c2e3820f1bc2351c16982e51bbe0a846f142a98586075c02180c70b8e079c11f820f05760aa2161c1d70086079c893869d0dde012c2e942bb891a4852154ce1b1abe0b4c1728e051c520a8604e92b8841f0aec02141d786de010e32181e70086031c0eb820f192e37d46fb803511e6409418d420f9be2075e11f89f1018f079c0188ee70062010c2e385c5047e190c7718de5197215dc01980c703ae17fc7ef85dd0f723a2c81186010e0a3b1489392c11bca15dc00a86430f72408c10785fb0df24ae4538420f8baa159c33a8a7083af379432188cb1dd1031e018851a80f7449c00a86430df230e42ea834880b300cca2d4031818e016401890f5008601ec6828435047e075c3218df10bfa3be20ebcca1191e0bd467a407b8062010c6618043006201642e385c500f642dc208800f09fa3fd203dc2c3047e37c47768577282d016601890f503ce01ec02c8dc680f700c40f3807b00161a74793407b89863f1202cc03103ce0bd472c4031a1ea079c03d80310d06143a018c07b0dfe171c018884503ce083c89380150d06311c2d78b4b09e246048a184fd16322a145258b3f034e4d12018c07b041e12cc0f39127002a1a0c623805900621d7437f81d7096e2cda0ebc07b03ce00c402c875d0dfe1104063820f224e00543418c470c860a843008873106a075c2809179052a2b7a150c20f00f60bd46f6420f80b200c487a820f096e48dc622420f83ce449c00a807b0d06311c87a85c70b8a0a8421a847b041d0a8602c803121ea3112107cd771afe47246b9407b80b200c42e3820f246e3fd4007801105420f6403d420f8062016426182a9041e37da154c4350541083e26190f503ce143c2618059047e190c2fe8efc80b343d402181e7047e190c02c820f086a0aa41b88d81194e339c2bb85cb26b10dc62af8c80841f016487a804303ce083c154cc9119f20bd4652420f8c86010c02c820f21ea08fc66488f3055221f42938c7e8553190c0218059041e069487a8fc909661bfc2b988f317ba21ec3c48859249614ac17a8c9f0a0232540639178850710a43c2924a841f43d411f8c7518fa15cc479887d0f7e4d6463b407b89c20dc202cc4c3050500c624181e7008643d401891270ebe14ec0059143292a07846638c81197e145c24d8a07098601ec6644031a1ea079c2e29127002a083c14184c3188e1d7c80480310506130c87a823f05521bfc6c08d2d00b237da154c1e7224e005414184c3188e120c2e39127002a0aa48238547124e27bc1e88a328063130c11f9127086a00c403dc6ff140900c63218d811e123bf4018807b26623bca141c75f090648dc2e38ff5001e004414184e183ce18cc96d844125ba51dc27f44838b8e079c2e29127002a12dc91b8ff50022004c3af84e10882120c27f420fa1ea171c2e29127002a083c25b8ff500260f643af84e10c5e466414c44e18ca625b44b9851909c214421ecc5c7096e3fd400985c5224e00542e08d03248a19cc27087590e62178a107d0f503ce083c1ec8c711a550f660f3850e841f43d42e381e70b8a08fc10783d90a1f35fc79382f51be90f6687a81e7224e130c6bf81a509361a748bb89dc841f43d47278dbf034a46942bd8fbd09860b740e6820f1e89031e0f386b48087449c2bc85c703ce406c12d82590086143c2e2823f07ae1d7c35a865d001a18bc0638a2d07b1031e893901b002a16ec8a4843b03c2031a2bcc1e70d6a2e422bad0f50889125e02291bd02930fa40a4440185d222fa1eccd6b1bc20bd44928ec304f62f4a1ccc06b14123f32160c75f05510aee12b85c503ce14341078717064a078c8a4427ba24e09ec200829fa036450c8e7427b87b2079c14f829b00860a4c2e2839909724bfc9119127002a1604a4a843b0be61c9c8d786330cbe09ec15d429f87b20e648938015092e0b043ac8695053d0b062c0912707b2100480d8575008602f434d82c1230228b22bac3d9047e0e6424680bd2446249228fd31713a9146e0f38444892f449c200804320364cec428870888030f640f3922308890f6605e858113810e661cc8b2521f90e6634e81e70d6a4c9428685c5224e00542c0894f112219cc41d81e3181d06660f38199047e449c00a8581120618cc6818de11d7a3ae433a8e99073248dc2008eb1013e2e3424b92dd0c2a1ffa1cccde10aee3af42228d1d260a43d41fe87bd1ad6306c3c488a486e3066434e431b8af2397a189c13b071a35b20b2cfe302c90abe81288a884730c4c18d825c813b1c6404e87152141058609d8d6a813b002c222804b8096))) (q (q (ReplayFast.packedGroup 6 0x205c216819b00c205545fe866f02450c26106843905560c22141c03705050c2610692230c1e186c2c3804702aa460497481230336018460a8a2d1d5d08362198439036610942628455041a13f4626830888ab1094911858708aa18cc46a4455886642341f68454884b10cc2128883085b205c9744425a9ea17d48c0881702950cd61f68c2086133b1c4388ec8841b072c106427b909e21d2099cc0108ae19cc33a81328367011c90f827b1ada4974a4b865b061210d40e5829b03662982184cd6d08822b6c06c88f68607525c32d829b15b509ee0a6808704f6011c979427b82aa24ac904425984f6174210acd6d1e520ba41698dfa829319d404e86a0800337ac00083031e1205242c48d75131a0b741508ea083af09640eb41498292000424d414980020cd46f58edd029212ac10a8c19115e485210ac0011dba0524255864102923c040008d75197a05c42558edd06063c246f5904305ba39a475083350cea08542c0825700ae4342181c6590003052478083091e0a127400086c70c5d000624e83030872127418184a31d424ac47848f030bea0c2421684251bd63c142b88c07000237ac6918039061210b49458f0480031eec3db88690ed6151429f85bf0dfa1bec00044a3893a37ac16f862e8607128c18181491e020c2478284a31e121b1c783849d085a10946f58571094a12fc77f8f030cc61a4c447888b0f7e1daca148be11a463bac2bd8cbd00c6219410e80bb07d915ee0a48f0106123c142518f090d8e1094783849d094a3c0c25f8eff0cc61a4c44787bf207237aa252c49d009a4612251d239093b0c242168425103510b611f808718a910960a48f01084a3b742518f02884b052478092391e121294781430982923c042128eff06121234248849c86133c0c2bd80bd085a15ec6f583091dba15f42128eff197a2eb440487bf0b1e3b2c16b8ea1243a18522c7c7ff106a16040a48f010c3e3a84961858e8af710b42c08deb1d6e0b441718ea105423b2a216cdeb1e1210b405e8f09084a3bfc0a48f0106123b7465e9307100a21a440190230cc6132c2d78c070af63c1c37f8693266a23cc36086c50bb2175c3cf457ba9ea005c56a4309884a3bfc6f581491e0253d491c8f09084e15ec65e82eb1d6e2eec73486071dd60c2440a87bf09f5181e2c186068c5f48e4784461589f639a22c7c6071dd5109e2c1804d08fa109a212cdeb084a255c78487871e063c1c37f81491e02129476e8bad1006408c17882df11523b2c75088211d1910960a4857f29ea10944ab841f002e25f44ba44259d6e37ac4628eb71bd610941718eca893b309c76e41bb8b0252fa0a4c1bb093a3c2425c8deb029235d44c682dd0d3a0274750458d8b121d4a24ec6590293185424e81bb0292099c130836f0cfe0c0a24ec58d093a37ac5d28d75091a18bca54458d893a0dbc7848647009a3b742578f02800316342c78000893b12746ba863d0c760134323c72b037518ee0a4863a8c8337ac62a92148c7b12746ba8615837612ec4ab8f09029a45dc9c8449d8c2a04d40a48c551bd606ec5d284b915590f8625b84fe837705241f081bb1e12130c246849d0c77315440d449d87c206ec78484c7093718546ba41bb87c237ac0dd84c5176106ee24d86831766052465e8deb006606ec7828c55251506ee6f582eb1d6e1a0c1818975024a08740dd8699093a1112293c97721a1127648c801712f9126e77f866307c212343da87bb106a126c2628d751e062dd477a84350866348c2938f0689371ef440383e1091a052465e8edd006a4bd21f0c3e11aea37ac24d8ba287c3052465e8deb006612747828c5525161274782849b1e123bfc0a48cbd0f7a201c31d83e11db918ee24d8c410605127624d83031dfe126c78490f51dba12740a4863b103608fc95b8c1e8c773c2487a8edd093a052483290f51035126e31d8eff06de35d424d8f028c77052431d90650b96315231dc63b06de35d231dc81b0c5f16246f582dd23a63a82185c46300161f520a4c4230616206c0a494a9061705249118bb2829318bc022814906de0c2c46383028c5f01141b7918506050526022808524f2131c00d8045029225d21b3c3670d8e429a30ac6151bd604d44c682dd1d42187e04e801c8c2b187c78446078b3e120a19ac3351d6d17f62469473218a2582110c71922ee1c4c386861d0c1a111c00a88a326e608842b3838b16a2300449c81eb086610dc8588a5f1d8a3b1c68f8ed31cca2e14a244221a3c24dcc32586750ce61a5438c9177086618f4768822115a917ee2bf8482869305346b580e9869203a21a3c97b068d178e0a685e28bdf37d42f5c2df1d55178e05c933d1ad5178635181091329175644192e883af075c86845738ae653422e7c6a70db61a143a6873d2621069e75781a71d790cc60b883308b97168423145c98b42171e2c184828b8b378475d8eb109da3ae20dbc1b7037a07ca2e0c041195116ee01f803d193916ae2aa854d0905165e84889388af324e42414573a97a17422afc7550ea22d822a3c29b0a9114b639b853a8a572fcc78e412f825e4e5a293c6ff10ae14b220bc2eb082d146600a80471222146228dc583281e44542e445198b061e9c006803101e214920a1c7890f2e06940a14511899e3fd2270c18303be1fac1b5428382320a0a259c037034a0a0a241c5c90062) (ReplayFast.packedGroup 6 0x4604a5085fb12f646b40b2855082e746045e58205222e4bac0a3806b0c22064c1aa87390f16162a0a5c01702462d6c8c08bcb047e052c0ee897b1909052e0b9830882474dcc09184cd0296023480d889306da125c14c414b899a1c449b981230eb600541aa861d0c1a24fc8bb83a706fe17d48ff81e112160afc31b814a899b12349b9812322ee241c0058bcb047e12dc51244bd9a8e09446be44b794be1bac4bd44ab8a5e0252251c45f1fb511d655589e508be2aca22bc3af14c9105e37881c4882722bc55a4333806213ba0d4c1fd099a2e1a099cabf15bd015e19981a905260a6c23a85ab24de525402b81b5002204ca02bc057006221e487989a08667186c0d44057835200c443c8619224e005402b871c835306a42518031224e421c043878314aa25ec65b41a98352449c19984a308ae43d41cc8444835311d40d4895f23b216bc209843d21ea26820d4c333077a00c460684a3035210dc4df908712f506a601880bd0946449c5308a55196e31e40d484168667185c2d7871d06160cca251c03122ba0d6a23ac4750c6a00c43b086e9181a2c2a23ac03106b50cce23a84130eb21c8423186eb00621604a6a85ab261a0d6c3ac9177224e2c2c1ea835724de078c1498a09066511d620984a309560a6c2a4836f12ae0da4231859f08ea2d32255c7590b0212963878578894743cc01888788827128c20984a506de19a2252d4f5005d104e2c2802f0c2e4ae2017c02f002e104c61d8ed312e245dc8438b1a805f10e401784a324724404252862122ee2982252d239110219a2251c463030e2fa2017cf1d077a3bb4000877d19861614a6a84330872286c77c802f1a4d02960528c2a893b3b3c2948ec4892f244424b443f887e2ad2127c24f006640e45b385630f6a0ce4a0d4317847e145418b42f38d160bca24dc155189106de0db8442877b167c2fd42d58b3a17ea169c585077a188a119c23305a60bac16a4491986a0d04558447fa2a64d74285447988c62fa42ce859b0e6111de12b867888df01f476c41b5a5d601ae035846f09fd01ae0da80d900d506d60e081b5241111be06c846f019e01aa237c049230a45dc1b780d9038206d423785f1210e2b245a9446f8382421c024918502bd06662d3819888af15a400e89a088ab0a4c0e08294887f3ddc47c8eba884b05344378d6d139a27aa079c48f24be03ca20dc92f0175105e52a8cc2806b00d40208c968827061c50842db85b63f72203c4910d9d01762ad805c8133026404343dd8eae157a185c4c3061501660208058868707f446c4027804e11e21a0c4fd08250cd64c785668667152c199421384263302184cce909a50c0e1ee84068327064c2014291882e26aa06dc61d0e15017e0aa88c880bb152c35b4019810e00648de806104be021c00c91ad22ee46f4030805f07d2158402e82910bd2021c41c8cd880bf097c0188a1080330bdc1b791bd0036006422183e9133e45dc8a1908723a22d6c1658ac90aa100668de805d00be00644cf80da85ef13145be42d585aa0bb46a442d39b023ab41698232852f2d6ca508b56800725340014271888600442f342418b12474a10cc219242904ae09587b884332f3c75d419999c62da46724011802201341204011852e011410c825d00920664009801114620b145d3822904e10a5e022821904ce0a5c12e4219808a086435880490332004c17b8879174d0bde02282190d6200a414bc5a108c609aa10cc04d068211c20ccc045052e086414b80450afe0664a5f4297809a0114409827f84ce30da135c26b082e0d0c6fb42718aba28ca120c99f106108662bf8c4a841b25ec1d7808483eb021451241ed8b9e1eba0d9cbe908c506763a8882b0835066e3f68ed082e71d9409884d082cf0ae43d241518276056c35682b9238607d2099c1ed25360de2078c2dd190102ee52290f281330864184408581320834042800d292e109204cc09901761624911804702aa30640cd91810f0619ba05dc133134202ec07880d9235904ce4d080bb00f603c6042800d041a0c0a05dc1b313420214043807f0176449c006820d02aa100c39f829b04fd0266042800d0132022e138808a813306cc04c9223098a0554078808706121b42078c133010a02640d984b7098a488c006820d21421cdc07891271faa261c28b9179052e2b6a099c20d088103c66b68f8705da3d3a04cc1b301321324042800d0d9604cc03080f104822ad2099c099102e46f2078c08502a10266023809900c611ba04cc085001a026440b8d0c813302646b68e2305d23aea04cc1b303960834042800d05ce162425e80f11ada20f444c87470d9a02646b640f182aa139c22a89ce813305cc52440858366055419a8099026602141fb8047086a18dc4418167099e11fc23b80f10ac9059e21a88830e8a011c25f8b8f02ce049417b819c810b04cc04c83350366011c0aa84b707ee10d45c78883010e0214184c10b017e1782099c335008e10d4441830881330cd4106804702aa488c91c8c3d0b1210d4099843f249e059c3a2809882cf059c05f851e8133055404c81670de611568b48b54884f15dc2a1433588aa115c21391270c660cd222bc20d0535109e22a8427041a09fa22ac20d0a8d109632d8ada86134234042420d861208342198439008e220c15580848613083430d86210b0e011c00683092302)) (q (ReplayFast.packedGroup 6 0x12446084007802e071c17b800703ba071c00382f505ee072c107800705ee36042c3917f002e039c1748f7081cf0bdc6c0801701ce0ba47ba40e785ee36042c383fd091a039a003c1cb05ee161c8bf83fd091a083c21c80071cb6360472882b50505001e04984330b0e0ff40e9848d22fe0bdc10b8d5b1aaa355c6ae86630a0608bc40e88190ee220340e7846d000e135411392911aa108be17b8d5b0b0e45fc6ab85031aaa108492684491a8a354404783ec842f005c10b82ed1c2d089e5da83ec842f161c1fe848d22fe005c0d282ed0506384a107c439002e083c6848cfb05da3452107c439002e083c2008d32841f005c17a81dd880235aa0e9c00d08fa17520e5c2f70866005c0e581d305ea22b20e9c4011ec5072e7078d5305da39020e3c01706e2161c49b41b9802e099a0d5cebb1ad612542568f70832704fc2144191836a4eca0b9c651043a09aa0a5c55d0ce219d498741478d3628fc3388378828b2f7c6a3412f92262892091c1fb22f502fe05f858109062fa459294d5002e015c3ad811722c614f41aa81e323f2002ca1640bf88361604018835b079e12940d940b3800a02ca05dc1eb03ca14b428b405780ae0ccc018830b088a10ec04f85ab017610c4091892f06c102ee02b8031017e00545228c610b0207a43ad80ba8247015c01880ba823316ec6a7405784b216042e88c4b08f2015a065cc8905ba332a05fc0bf224e11f40dd40bf8246449c08c80170b0211e40aa8445019602fc0979169028a434410b414582aa420423b412fa24e02ea091d1390039046626194ac822b00e446640f98c0e2132073c1190965037e06f858301ce08fc23840df8ba2037c2bf854f229e14341ec911a81cf039c1d088d281cf15fc39140df8afe0e7439140db81fa06aa051c18307660d3403b874d03ee1aac0ae84f72232229c41f890908221e642d985b70d0a037c07187e50f2624f42ef914c80d71e74420889700ab06a488c805500d502360a688f71ad501ae3a883b1299a13740c786ab0ada4a642c8868510da1dac3b387af07ce2174315874080cf11fc28485031885012e21c85872442072a017c95f005d005e00b9143002e186c00b86171796005c01891270ebe0b045c9804b226e460429b89d50732083c1d78749061e15a2025c0171796012c0188643000208fc8c0897b075e3b147698d1f007615bc55089af1cca0954532404b802e161c21c875f230214dc49b804a80bb0d4c9fb404f947e0212017d1d90879005e017804f041244e4844808f1796428439c87370e76005c2c3843900ba020423e825507fa4ef49ad898706b206442d680670c1e0aac4a283aa80cf00bc00b82090a72161c21c8937009e44e4844804a80bb005c01782090a7244e45e5821127fa130c5c04017805e2f2c850873b0e6e08240279139011e005c2a994a100ba02fc21b908d00ce20bc1084067a112095408486a326320eec1d68383137d01760179139002e154c8508737009e42240478bcb052e0844040942326b6261c073891f075e0dec408838302621542027cbcb019e4284975873727ce0dbc108808105ee1caca11935b130e039c408402f80ba00bc00b8621009e269c975404f80ba2f2c2c28333005e179400b8621230210cc91c80150e5e269c29c85370d3a4ae45f4835503c2078c0f287390e760fe44169421202a0c94033822f00562d941d58a3f009d00be035800b26e6017438c91770b0a1e0c8ff836f03c200bc8e990bd14be1eca017c71913262f2c00a823f091a1a541aa838b09320bfc0178b1b1cca35b476382271d8901ae4b8805d80ba46042328439179601ac0469181001625ec246823f014607d445d40a3a302002c1d7408da302002c10292eb098a105a035d18108ca2b5402e9181001611942fa84390866161c9d88b5b24be01ac7fa8013022a122439483af0596334a035d181040a072c0e28c5b06fe04bc22c811513f501768c0805c80bf0dfc25b871e80bb0d540518017024605a40a2806b00ba017c5a9405d80d601740a2812302d22f2c05180170bea1d6c8bb861d09361b5c38f814d046247e425b827d0f9627ea035c05d014617d41bf806b22ee074a035cbcb002e25f402e8145024605a435d80a329420ea41d7820523ce13cc035882318b649e48de93a101f101ae1d7820507520dfc2fa843709421ca414689fb272209f4136892880bf25ec564820523a2479c03581c680bb2f2c0918015002e05140a5805d09e2028c046805f263e051a046d2cd002a17d40468b5b0bfa2cd45878a4114322cda046c1690d7645dc30e860d23fe1c4406d83a70ace078431f82bf0d020df4305808c829715fc50883bd148a1d6c0f4414782462f2c051805d00be2d4a02ec557046201720a2c1230146005c80a8145259a50dc9758a9119a505163c192eb152225ec0a684251672214c19f41238146005c27f8a910146290c27f8aef148613fc00b8285029a08148bb81b511d9028e00b80152302048ca508b5b029605cc9948a9106aa0ea41d7843d09fa313c0ca8205222e05140a3920312a61cdc39d879b102245e405189c706ed05ce0a5801702462d6c8c084d309a205cc21b81b90a761cdc0c9911304fa0a620c9c193075906e60f181e5040a06e40c9ca090e520c220b9c0172302048c0a583af040a105a0a5c01702462d6c0a5801502e6) (ReplayFast.packedGroup 6 0x2a3c9f183a516660d0459d40818a021fc43e787f9104a1fd442080fb0012043c605846701ba02ec5748b47105211a431682a320a61d9c40584db249a413c227407f80fe1be41e092cd059901fe22381fd0ea21be41e08a8f07921fe43f78a8108c24b344148b411016142c5f58066809f04d40b58148808f3c8c79286ff1e3900e62fb81ec801301fc01c8017088a002403f8039002e1102004c07f001200e40e585f3014e020401c807f27ce021c00481cb014e17cc12a82ab21124ef40238273018d011e023807f010e002401c81cb04aa005c84482870132013a040c04700fe021c00480390396095400b82ab21120204044828681334b1c53a4081801201fc155839b1092205a01cc087047e01fc023800108fa020408480991d823afc68e8de11d86192401c88cb1d79026604080990213001c40b409988fa021c11f8047000202646f98df71bea1b24324827b0c9223cc6f84099808e11f45fe807f010e08fc000809905d634b4793930b1de6508c03640c9824e3c4204cc04708fa023e1758f248103021c11f847108fa011c3368087047e31b404082eb1bc90206043823f00fe000423e80fb158627c41f88df31a0e2004364929f0ed6375429f808f174101fe0688008808f002406880472996234c043823f0cfa11c4023c009010e032403f820e80130024023836f102d011e04080470345020633e8008808f033c023407f922a205a023d139211202641d78568801344e40848009019e422410640098412021c84193bd021208fc23e80fb001215341fb824b008e4e8c6924047a77a261c1048949021200241fb81130a964fc489c808701024224106911718b61ce441984fe8013449c56d804700020424043807f002e11f41fe842d098a00249f38a6080131314004852b034a074c88041098346042408580870102442c33081a301320a620d1c20f008f068c023844522720f5c4698282834744e41eb88d30506021c1eb88d3047e011c1469139224e011c0438553052e0f5c469823f15ba2b7c1798ad4808f01c4043823f07ae11f4000912711a6068c023843903bd068e469847d0002449c91c8ebf1d86068c75d80071d82192456d41a38d8e2b72023c47d1a16234c23e8001224e068c02381df92362b6a023c047042a2fc4a6341a391a6068c4698d6b144e2b2c56e80b9074a2b5c23e8bfd284601b417d41a39ad62a5403f81df0402068c68e41df86fe011c2298b1a801b00b400641c7855e0fd20e2c589054106b62618240830f00b432e405b80b605560aa8bab169105565a0876302aa47dc5404155968e06b4523405ba6e62d245a3820b0ec614f4278805b148e0f5c1b1834f15e9016e8448a01259a2ca4071876304162d1c9b98b490e9a07dc1ea83d706fe0e54581838907661b8402d8b3304d20d042708b3b02ba291a0a4c0ab01fa07140bf81de818700b432d4051805a0b92025c7830c1a061c310871902aa1c348bb8713005a005c025822101860cd44e2802d002e000402888af08e9030e27f890f0a7621540f1867315f9012e103900b01d2071a018c021050100b6a7a861b006200b454a8087002e1ac2016c02d224e0a7c0a4403b802e0f5a016c017005a00ec1eb80170c2e0b3a01dc2d90062030c3218017040609f401d402d80620b640168017047e030c321820300773474758803b009500b60188613224e00543af914903c20c943e4802d0a2e416c24084fe864b0b6421e8419018653b430b801707ae25ec8938733064a406c22b42d98c2e001c018801704ce0b62018c031010e00c430980171895030e0618031067d030e04380c3002e01b4302433f8186005c27541b99222122a003c071000d052601881b881870ef4a6440a989fa2cfa025ceb31d7e2374758400d8016052400683f90096005c8c083af12e223a2006c14907f2005c05480c3001a022a061c5870152030c00b80b08187005c2e88be508e902a62c39181009610e421985d5002a111c3078017067e1acc05880f5015228b46f08eb51a3a306c0618e86867f005c058865506763abc60d89d68293161c10a8bd924be005c17391810b0e0ff40258433002e0eac39480b1002e195419d8abd0efe3dd2025c587002e0cfc92f804b042a0524328433f8b0e005c97589370986194216cc01707ae1d7c30d911712f60ebc106824915290b3e4bd83af06763aba10ac017067e08cc16782150e321a7419f8017059e085411984c305b21c641a981170a724bac0f083ab2132424a1a6c2cf04290b6616c833f802e48e413542d9802e0b3c10a823311a20cfa167c2cf1ad60bbc16c8df8867f005c91a8232865702fc014432593b627dc502847f13fd001e9118006818f005c063836d0de905668ff94a08147055c0ac877280b72d1c3a68ab3140226a4192839f1502016c0fb8af507122ccc52380a3035a2cec3f38b40864b005c149430b8016111217bc18303bd0bb62398d6c8583005c2b942b58d16426a146c48d124904a618881288507033c1a3427d802e2f92132c2650655058e00d8163082909b65218eba83e70e5c1ba40ef81de24ec0f941eb83d603bc4a542598ac203444ea423196be0eba117c58329a9089e1e287f5112e0f1a10bc011119d083e00b844483bb005c12f41d38c9234aa0e7c5370a721ce49ee41cb802e0a520e3cb1b1ad9013e1d5804e81cf)))) (q (q (q (ReplayFast.packedGroup 6 0x2c44758065046e45441254061802e01840778650819b00b400b81ab036203320d5c263003603cc11d8555046a41441168125002e06c40ba9121147a16a400b88470356133c136426384c600340004263836203cc1318265002e0972131c125002e06c40799051005a098c12e900718e61712131c01704c5099608b8a3c84c7098c6498265143e3aec1988d6a8497005c12540f38f06045c00b888125d603cc13c827b09a6234c138834684f7005c00684bf118509e62658865099d03ce29b8117002e03cc17c897912ce40548d482bf091103ce00b848701e609b6515826c84e700b45c04255802e05d419988ea8033005c00c424b84e2194200cc0190ca1053e008814e848f2a1c10b4119823235f2120c649000108b616282c700362fea114c1b504e106fe5258ab700ee039208cc1bf000101662e080590231089e3e993588443309465142158cca084c53889f1177a22c2109c5131dcd0026004853081130024044400d80120032045c009011506e600481b8806300240184211801211d2106c009092d00560048398800700540014209802a0b4a00cc0090031081e004851880f7002403d420380124b02060c0150181080600485ec83f3005417041f7802a12620f4c01503d107b60048b0883bf002411641d5801234320e9c01509bd072e00a89ce838f002447141b1801224420d2c0090f21068e0048b70833f0024504419d802a30e20cbc0092191064e0049136830300246114173801246b20b5c00910dd05a60048a5482bf0024a4e4159801227520aac0150c6d052600a8922828300248ce41318012478a088c01511fd00ae00a802a821f00244fb40e580122812068c00913c9033e00489d0817700244f6405b8012280a00ac0090029007e8aa829280130394893801f01ca02ec89c805b150a422458c8a4b0012205c5a580cf021e084413c8ab7022216e4068897b1da5043e1b78312819f02ec89c908900122b0205dc0e52112002497580cf2636316c1b789f280b702ec087805b14c102ee02d80bb2745043e02d80bb01ca42241938a270f562b2a05dc00927fa2b740728327021e04c4a2a87f5112e1fc41d880bb06b21d3c0008ad9144e2b5c36f86ab05865332098c1fd28b223d433b410fa1122b2a05dd0890176034456580bb01a22b7405d80d106b22b5c07283270176033c844913901a225ec7e387f5112e205c278874f0012449c35591f10daa1a0c1088bae81770d6440b80e5002e0024087844507c202ea089c1731805039607281130012099c2e480e507ae08fc469847081cb016c08982090e0600248c58cf7132e4d248938c3702b20392089c0090226016c1e941138012449c1e1410d87660bda085c00914690426352841281f700241f6406380c603be00491bc81bb127451240c780821bfc25781c68167014402a40a78c92015204cc033020202cc204408d99e629e417a906c8113274427b89fc80ff27c4762406b83f628e202ac07f00d6007c02a88d3011901fe00f83d680d72d1c5238345168e015400f8a4726f645dc5a48ebb09fe01fc8458b15071e01aa03fc055148e4dec00f8ebb09fe45dc5a48b4706fe01ac1eb8b1480d7081426a805516661a2c523801f12aa0f140fe9415177e089c3f887f30b5e1cb457a87cf10d6199c80e8169269e147410f8b41085e065c966897f165230145fb905302622ba41df80ef04520fec043828a803f2b6c5a3801f16921d3402a8b330d1e01ac1bf8327135a01fc1cf839b148e2c54581813f26f607f41a186e106be0604a0a8a190fe21aa435381d50ad61f94109836a80ff015400f869d16922d1c599868f1502148c790401f80aa2ccc0358017064e45dc5408141003e0e841ce8b1516064ffc0c1917d01560c2a00fd177150201ac00b832700aa2ccc9b98b15074e091c5a086ed0e52067c04e890b12be007c89c8a00803f2d1c58a80551666007c0af8b3a80d701ac5408055148e51a48438b1500d62a0402a8b3301022d240c981b500fd020600b872280ff07f402a8b330d220e3c02a8b3322de45dc5a08b490a3a0672035c06b071a421c58a406b80aa2ccc0a081a119b9016e00493fc80ab016c5a4875b0a6e2d1c02a8a8100d62c5452384fd0a5e2cea02dc06b162a015454081f9168e016c5a0852107221a340ce405592aa015433b8a0080ab2d1c0358b15148e234c8bb8b49135226b402a8b3b09fa4baa02ac1fd170e1fd444b88410f3a1fec88c807700a901ae02d815515b5016e040807f1692016c547806a80ff01fc040834116764dcc00583610c422c6c044407f86822cec1bf807f16924dcc0058089948e057458a8b4711a64ffc27b818f0686060434187f5026a4f1c268407f86fe01ae03f808100b60d040358b3a810301fc1a08b3b22ee2d24040837f230201ae5a3874d148e07ec4d489ad162a234ca5a83a50fea1fec03b806a810345bc06c8ada80ff28040408b1500fe44e45a4408180b600244aa810c80ff2804523800100122554086807e80b72a0402d8ada80ff07f43a886f907822a3c1e487f90f522a0403f808901022cca044c52303610206540807f07821be41668341167614bc5a3407f83fa1d4437c83c1151e0f243fc87ef150202ac03f8b410a16019c20c888880ff02ac0fe87510df20f0454783c900fe2ca40408a0102022d1c54086f90782) (ReplayFast.packedGroup 6 0x404002823f011a1694116835d06da00ea002d429196246943de800502761e0403c4113800200b432880170082029c79240f5801a03b6053804081bf2c7c6ea40c9805a174204bc0c907420a3c144802d010e0d6c04b865517ca037c01440978676021c1ad8cb50df201047438de10bba025a064c6210e461a5c246802d210e021c1ad833b0caa002c49240c7805a3afc0d386388187010464b8de509ea375205bc621006102be00a814d098e09aa00ac36f002a108c07680491dd20bc41068ec48093485424681ec802b005c020836f00b601240da8849029a4a6c00a848d242a26e200ac1b5029a12349d981210886343c00a822900923fcc1b78577043626e45cd83f30ffe20d40448203015e0b7c0638e84815f00b411f836f1e261e8c6798ead06b6141c88d85150b2a19ac1e783cd072a0e8428086f70559022616d855100db0b5c756405b8082016c34182eb05e201b463c83011a3a347c6208d211a4e12bc06392151a32090c15d8d1680db016c16f8683008215d40448c411d5201b40d740898aea016c16f82eb1026022411f88af256e2c32044c05b05d615d4409804128521ee481182f10d0627c44dc8ec518a622845f78e8b1db60aec60982610a6609c202dc04100b60dbc04480b7005a02bc6358089999243d4792806d880a000202dcbed008215dc63c8d2d00ae29ac7ef87bd100e461c4428d20808337d4020803f00da131c793805b198e0bc41068ed480db01b4793803f06de0102036c05b198e00fc02291850bdd010602d8cc71e320104773806d01f63bc2036cf1900823b9c01f80c907fe016c663803f08d201b410084e880db3c6426b805b198e010477382071e4601b479386c7167901b678c804101123b9a020c0411e4e37d402d8cc7007e021c913823f09da3c42020cdf50082016c66384a900da39c40618ec1010e02f411f8f230b260d9a061c2eb1be901b66fa803f00b6331c93182eb1d81016e0368d2b00b637d43e9807124ca3c8c81c87bd0f120264000406d80b601c4932803f0186084c262814300b601c49328213086a3bec0008df51e463b04133903902921ed4738876701ea2db40368ef08187016c0389265042600fc02d807124ca030c1339239087d030e01f8df5036a02240618f26811348e401f405b805a016c76080711bea0bac0dd8f2680b700b402d8ee71bea4a9440487bf017e260c793870709f608fc2f785271ce1016e01f90f51e32044c87a875d01f2022402d4113807e48e47938df505d63b040da80c390ca17aa01fc0c3007e3c8c0898df4807f00fc2d792651bea061c4f88ee683af31745f141879afe37d417a82ef0ba63c9c0e28ed482df030c089cd7f017e05ba01fcd7f030e174c60c8e71010e00fc78c823f022603ec778850f036230f49f68f1105fe170a089c087047e044a0c3cec105d237d201fc03f017a030a01fc087047e35fc6fa803f10121efc113403f9afe37d401f922302df0bd479341139bea3b9c90a87251dcd030e6fa8d7f05d23b0201fcee71afe00fc80c8f2700ae3c8c4cd83f080a305bc0148a1e805b030c3af8051005a171c318818680a3014404381132302075a0eccb212029075e028835a8227181406185a108c6044a0e7c25900f505060da8403028106ae0d58eb0838f2b6c569845f017506ae0d48cb4822b15dc08a41a9840e022a095c56b02563f7a0c5c32b1362518c2548cf282a30e041c6833d142505262b8824e828f07940f54143836a053206fc58101bd00b60168444825b06d47e6405d805a5282003c007040e0172084c017174d03fe2e881c6806f00dc0a140cf86722382041c243031501ae1978150807721dc74940318002005c1eb803100c2005c44088d711a62f32018c0310076077c5ff802d00aa01840358b19161e28e451b874f09fa2c444698b1712d24a02035c02d00aa018427880170bea1d5c03581d9166e2a1452584fd0a5e2cfa035ca4909e20cf41a484fd167a1824541403b806200b402a800900c213c400b85f5040a0284469803b16322c3c58b810f12d228e427e806b185a3dd4588853b0eda057448491a91136227407f8b13108614143a1403b89e200ec072805b1432033a01dc8d30142068437187f1259a1f9401d8b37136e26cc5a58a4b09fa2cfc04a81a915da0ffc8f0403b83fe0814278838f03b22cd45248b4309fa1b7c59e8253010630fc58286af29d100c624680172722234c7614009805a0004098803100c213c42fa803b0346002450c81d903fe033a018c00122ee0034030862123fe07840188015029a100c25d8900806300c4032c0170ca100c63ad8017000245dc00680610b0a1c64386853b03c6402c310834d0cea07dc306838b0062019418e8149005e04b2079c6750e1a07da018c8810c1a45dc389802d1326161410481f911be00c2066c02d058101962c2804b04e5018601d805d0afe018401680170582174416a81d7040e08fc18f8a2d08e1017602e8061002e0194798820d0465019602e801704ce1ac4032405d80760174066917701e6110c077825481e7018402e8719002e0d32066c62100bb00b42c2869b0ce20334030801725d614e451681e100ba051c75740cd80c2005c0e7406181e60334164855727da005c2fd806104be0422032c6a51569018607980cd0592155c00b93ed0bf6153c162802d00c2)) (q (ReplayFast.packedGroup 6 0x24406d84fd088a33c407c864919dd024600b8055017a025446084fd01d101de03980e503f6015475d81ab07ae2c643ab86e30ede272407187f9167e022c3f784fd166e4b34258849f141e2d12039c0e5037e01dc0708073163202445a280a1160e06341eb80e503f60d3c57c8167169502860488b45037e01dc0398b1901ca038402a8629076e07ec051834f15f22d2c05086ad02b61b743e8877b0eee421436c818504d20c6c54240a381222d1403b807316321d8c07280e1076e07ec75d8025150a0d2409d818509fa1f6c0ae8b3e812306fc03b807316321d8c0488b0701463aec0128a85069204ec6b584bb2405028e07281fb00aa0d3c57c8b4b01421b743e8908504d22622048c1bf00ee01cc58c80e501c2015431483b703f60f5c1a78af91696028435682b90dba1e943e883650ef501ce02a80e500ee423c0fd8629021a2e7c2ee86e30fe21f3c44683e50b2615ac07087f90f1e0414048821f0fe61fd43ab807300ea26dc4d98b4b019e1b742558af917c62cfc3e287c30682294c3b980a30f622d1415b8137031211ac08f410d81ca015437187f90f521fd43ce8077136e26cc080810d06fe4cac54292eb1696033c27e84ab167d043603b89b701ca26cc02a8b4b019e043425581e10ab22cfa086c05500ee18a407286e30fe21f3c446821f211e09a43fa875703f626dc4d98b4b0dba12ac57c8b3f019e13f40ec8b2f0a6d033e07281fb00aa1d5c37187f516961b7457c80770c521fc43e7888d043e26dc4d984ab167e294c15b934f112e1f5c1e08b37272204fc369813905f901de0df80e503f60154576807716321d5c37187f5019e022c5a586dd15122be2067cb4b00aa01dc58c864f019e041e04a8a84819f0684072805500ee2c6437187f90f521fd43ce875715da01d40df81fb13662ffc9d2932b0dba14bc0ab80ad15f20c0c1838a89165901de57680e500e606fc03b81fb136e26cc02a87630416217c57c9063012a2d2c05083b50d5a056c00b8a85008204ec06786dd271617342d885b50c8a1dec343932f1e95036e09f8b36816f1ea40c180db021902568bb8b4b016e45dc58c80950001038e0fe83cb0fea1e744ac8106812b45dc0729177031e0d2c9758095010e06fc0648035196902568bb818f00aa4bac278818103fa0d2c1e587f5112e1f7404a8af902b64bb41e383e3056e1a0c3ef4095a2ee063c02a92eb09e226cc4db80e3030207f41a583cb0fe21f3c3fa889703422a24576809501c20a9459f821f09fa4d3c59b80170d1e010432486d281c745dc0c0818f040a0154072808b03fa0d2c1e587f710fe1fc43e787f9104a1e3c3fa87dd10820ec40d089b71366044c596823f01c63f6c1838625159e1934182807500e60ffc2da85b10bb62f740278093054604cc1128b3f06060c340ab8af91b960f8a0c7d177149504ce1a584f702ba063c26d900f07c502de8bb813280d300546f9405b802e1ac413380b71529011e01a80011236015201ac0170082000402380550c923b946f9801502320bbc7698669172e19d404e869b0d3a123401a9215024208fc4bb4047802e01040008055037619246f9805b008e06b43344047808e01a20e3c00b134d06ee63880ec805b00b40e34055805a01520dbc02d166506d60168210834f00b455941a5805a0c5a0d1c02d15b5060601683dc82df00b447b4149805a146a0a3c02d297d050e016852481ff00b407f4131805a2912089c02d034903de016818081eb00b453b40a7805a04c2041c0a70286110c0ac80828133045c1aa4083828e1304264848d002e0dbc05f80f50082026404184e281eb02fc00b814709922d3c09a8683064e03d401a83f10ffe1d9c07b81131bce3bbc1288cba828f029c0a64143814e0534264820e8243005c5a788af1fbe1ed43e0921504c2138c65c81d71ccd044e6378de681ef0dbc2648369017e005c5a784c1091a04d43418327024203dc2718f0f022637ca090c36f09920da4260848d017e325c65f81f10227101c457921d161903de03e826f1bd903d67728de508de32e2053c017036a51a4264844481370104041c0830001026611f832d115d020e01680a680d333140768d291e4a019400b8041171237cc0418f17172e013417882df024e3b4c7548f0f024a198c2498f1d013250a411f88af061e026c0a38069036d026660b801700821ef43dd87b90f1221a48118693178e180c30086c50d823a442ec85d705761e7c4578098810737cc0768f2500ca005c04140ed816201940768df3002a2e5a076c02d0002019400b80ec8163019400b8435000202c4047800b011502c60168041014e011a047c53911b614da045c02d0345020617a800480cb022c0328081011b023c75f408380b60bd46be4081805a1ac41338ab30002003600680798c920102032c02d000203d46f9403b99921bfc661402f853600bc4d08a610726053400c8ade805f1c048bb829b15bd0066016803b22ee1d6c0059373164e005c03080090e22187427e853b0af203dc0f0827d005e242c032801900020874058827f213e034201dc0811805001608980051dd237dc94480c8800b044c1038cc90ca237dc00b88e702de00040028d2d086a3bf42ed803b00f239cc2ff80830c0e26d203cc22f0ca100ee01682070b0608fc868808c800b194400b8df711ce268414c8cc91b02) (ReplayFast.packedGroup 6 0xec436f80090f29019e045839101ee019c075405d88fe1064047405196b20054173403b8eca414400f402d88aa046a011c627103d004e064823f0006004c01d801700d201741038187022e000401680bb004a2b2c97592cd14c22b644e1847f0202045464b401380d2172402e8207002602fc12e80508027160c1038147026201a402e858300460a6416588b500261442011c0170c0e017414c806900ba008c5189237086a0f7a034c06900e601dc02b805d0b06005c06482950536171c0988003011a15e41b98597070e0eac1a782c7053102361e780170a6a0a6422e804280e7015c001805d00df53a4002406980ae194402ec5c900d2181c2c1841f21ea48e42e385ab0396000c02e8041169a22cc56f4069807604c402d90f50b8e167400b804d01320f440e9405b802e48b41148a308077160c1038146806b065c55a4015807600540858069007600543588267034e016c0004015807600d4041801700820054876820d0e460092034c03b00de01a4085406f807637cc00a86b1011a461c4f88ee4807700c4037804100ae43d40018073004a52e401d90ed049a31b437f8c5280e7010402b8003002a43b4012406f80ae03bc0b9809507d21c0202dc5af00b601e2015c003002e025c050918107560ebc1b680d7018a08741ad8fe306aa08fc18882bd00560104002806f00ee299ca398887028a0bd437f80de80df14e40f2809f00e602c4303806e813f1074269809e8143025c06c81c1012a539c002409f81d2051204bd181038a020c1ad803f817e005c04b80b3048200fa04bc23f00061a7424684e28117022c5528917021d00c600180308117021c1ad833b196901ae16e8cce80c706d450f8aab0246034202fcc29052230c2025c2e91ad9011e34686890d25007e5fc889f05d9002e048800080131afc39e40038eb645dc37c937300161e0c8ff81e50006002421d8445013e007c27e8047207a1c6c9638b2717061bac372811d012e116c8ca804b09a202a40dc801b24520982025c933015e018c06140478f06007c27e800b0012111421d809f000647fc0f0875b09721c3c0a98047128e2bfc215819c808f1d6c001870f00160024222843b013e47fc0f08783003e12e40a986950d2e02843a58057013a45dc80581e526e61be40f488d300aa10c48bc890b012e09dc10a81a5066d007e0058009088a02ac001837f0f0613c49b99177003e06dc5158b0f14f601ac520401fa2ee05340058009088a10ec04f91ff03ca1e0c3ad801f258e40f45c187cb090a116a00fc783003e45dc001937300ae027402383490562306401a4047864e268a00fc4ff0f0500269b991770012188400b85e28013000c38c86210031000e8ff81e503c24dcc3ad91770006123400f80090c42028c02386eb216242f438f80f31145011e52f805b04fa07d200fc783000647fc0f2800b26e61d6c21d844506c21c849868723013e1eb422d86e700ae0674207815911a6011a001d3730eb645dc0a680031ada007c986872322c626f408c80f4803f1874310805f14be12dc045814b0d3d000e8bb800303a202e2001d1ff03c2002c3ad9183164a000c00f86eb22c647ec858808b2559007e3ad800b164a000c3c180570d0645dc9b98a3b02d605bc0a691ff03ca078c27881df0096187421d83610e424c348b4809f0f5a116c24280b7247e44fc009819f003e0c8c10f80bd12ba09d419d808703ce16f409e8a8b049102f63ab81df0c5222343e787f107960544a5a401f86b62a2400f40b780ae0d341ad8355284200d2025cb2500ae1a7c0e681110cea1c8400b8621011629741908193047a2b140ee80c68007111421e80090c3a012c228800281531d6c37692c709a219ec18440a783de04a2051c57f028502860aa92dc812301e40d1408b8b0a002431f89d280ef000421a8c71037643d40058149014e022c346800480e7081c0764027a2ee020c013406b82761d5c53e402780320532012ca4b004a009c19e8b18804f1504012cadf00ee01ac5a58355004a13dc59f84f9166e0d045a2807301ca015403b8b190dc61fc43e787f90f1e0ec4035801709e207ec35d9015236e009c1ff8307165a2a24205840d15da0384152821f03b2294c048816d0eea05fc0c28a85040a03041cd81c88123039407081030156110422283f708564662039c055156e06fc0394077a6720092039cb4b01920aa2035c3d701ca015458c86e30fe20ec401281fb00d632d40b8816d00e601dc04a8a85075e112c596919315da03843ba8185259a2d1203bceaf012a2ffa039c0e500aa2c6437187f9160e52cc05b810680d701aca5980730276041a039c07103560fac043823f1ad60834579406b836201ac6b583a301de08140ca892080d704d409d8a85040a0654413892102b1009607281fb00aa01cc03b8ebb004a2c643ab876f13922cfc27e80da804b01cc03b8cb500d62c1c3b1908b004a08340b08a8480ef01ac5838091210e0e5456f406b80ee02440508087012a0d3c5a58a8500d62be2050c077012201cc07281fb01462cdc0548af90fc20282054c0e500aa0d3c55b80c9169616e45ce80a919dd028e03b809100e6015409f81790f321f64050834f156e05f45a540a195f20ae49b38b4a8123005c03980e503f6015458c87570dc61dbc4e480e30fea1fe459f879d0f1e05ec0ed81030156))) (q (q (ReplayFast.packedGroup 6 0x1c0d74037802e0a5415381c3126a000c118401b802e00bc0088083024e40e43dd8869001a3ab42d7804107723a9475180d509261a4c7534011802e002c01b8435051216bc00b801105ba046402a4011847e0034003803b0036320c6668011007a04aa01dc00d00823a1474f847b000100de00385af266600bc01b82dd000e00bc011858d0d0616bc13085af002e0c9c0038c7b121900de003800d196608fc0038fc925161ef40068ea51a3635a47538171094e00da017c23f005a001c00a805925161ef4403802f003b27c400e402f8ae2221400a800d14e100b600a81c70047003414c401f801a27c402f401d801a001c065401b801a001c5714011801a001c0358c8a801f0034178806c801b4604007800d0026006c0088072803700340098065001e0034009804906ad00460248350801f00340098007232d00360038011003a0c9c00b800d0d06020c05f800f047e22bc4d2907305de2432007c0090022003c00e8017001a02fc00393a120a2020c5a7800700b23f7c3de880700360bbc6be8c8125f235ba00dcb5d1449003600e80110036007c011800d13420054003818b0059008e004801f8022007400b800f053a006c11f8257003e008c0a0802f002a28942468b39014a45bca1b4023824a06443bc401f9306001c02c889f09ca3f7c65b8d6d0f6a1ef417a87c1100e3a0497b805304460a1417f803b0085006e00880070036269417887a28037002400e8017001e0044003823f27420984828822b003600541238141005e037200dc03b007d003e0088007003a007c00d800f004602fc4d0801503160022011c01f003a004400d800f0045006e00f801d0022006c05f8ae1005b001c01682f11dd233cc90a402d800e04ba00dc01f003a004400d812501062d8c022802c8037007c00e8011000e01644d081212542006c95d4045800e2f9c004402d800e32b4004401f803a005c0088007047e00b4246800f04c202fc00f8125025a00bc03f401f800e098405f89a0801f12343fe830f1282474c00f8125230a003c110402d847e007400b8011005a04940418a25032200ba021c057007f4854272402d847e004490a8a2505de35ba00ec011007e00b4008800722ee099c00e8c02805b0044016803f80e6300a016c011000e099c016823f007e0534246892505c602d201fc04b043201d2016c4f100ae0142008c03f002246e41b68045005a010a022c03f002246e41b690510f8e00540308043034207040f984cb091e0ca442d4043807e004482887c7002a132c0a6402d83e60d52008c04300220c3c00480c9115d0046021803f000e05d4138803f002a001c0ba8011230a0184016807300cd010e003803f008607045e49177034208fc00a8061008a020c1a789831fbe1eec434804f008243ec5b98887242a13640238e8b106e3482027c083002a049402d895b029d011601f8043037a001c11c801500c2097496b8319008a0f5c01f81c122ee068400a806100d243ec99e8b7310b5011610b87cd08a9010e01f8045002a01841a7821d04e2009c0214045807e0534246803f047e09c449283d7267900fe01f8071017e011402782a080930c3c0114045807e01c405f80450cea001c13087fd25760c3c953836d0542250483a816502c60122039c00700e501d66b782e91d6101c6003803f00e201ce004802925e21ac2038c03f00d3027433a800721e6099a027c977004501261e680a7079e02745f486752686001c130834f05661af418a4045807e01148c08057000e0592022c03f00ae001c13386b1001100fe328800714ce29e404089f1097a08fc003808114f241b4006c97729a9001e00381cf001a01a40228083007e108c91c8049009d01a6022803f001a0d3400b80bf05362b1c0488950808b00fc0068088807f00fc0038045230a13242468015244e020c0068423124a0b8c06e4007801a01c404282ef000e004c211811900d101c6631800d1ade0bbc762403f807e0054030800d00e202140e7802e80e300fc022918500e250e403d4071891a00fc00a8061001a108c01780b4807f00344d0402b81a63c92006c20d007e00ac0e28423002619a4000800d00d302cc0d3402b853201a4015803f00e2001c0098423008200145cb80810b461b1c67e8119084d01c6034803f01f6306403b8007002601041f78b97136a020467e8245000101a60d4803e80cf208426540638cca299ca3283f2807f00fc106842313e229c201fc20d08460024031803f00c6027403381b303a9019e21181b100c60274018807117321a74246921513d206aa031c20d08463342027c07103560b8c1688f3280970b8c0254023915e00268c080d1001203fc1028ab5143e022c0d388bd0fee21fc3f9886b0ff220943c787f50f3a1fc41a581fd0eae0ec4001892d156e212c5518067036a018c5558627159e113425180230f26024c03a804f0d861aac181815702ed019e07f884b070a2adc55a81a7259a4bac55884f1056a2ab427e815e801329640048ab5143e022c02e93e31559017600180248013000c0128ab5143e022c0d388bd0fea225c1a5875700123fbca668aab155e4b3427e805d156100260d38a1f011607f455a88bd0ff21fbc03385f90bee24c449688250f1e0d2c3ab83b10c9219140048ab101ce4b3407185cf00c62aac07e80ad22b100263f9886b0fe2) (ReplayFast.packedGroup 4 0xee02c80230036018c0058a691012014c0b89256806f2f540114007800e43b2019c007112900be14e8a32805b001c6f9402b800e2f02014c0071bc9008e0038d46803f001c6f8401d800e378a00dc007192d00460038de0801f001c6fb400d800e3752005cdcd000f0044005800d000e003c358802925e209aa008c0110016020c007800d000e06bc12880c9003500460078023017e0034003801d161a0944078400f8012002e003800b04ce004c12e823f0b96007a005c23f001a002c008800f002602fc2cc400f801a1cd47698083001d004611f801100560054041802d005e00340038cff242a12349558198805f005c008802b0106260c11f80331fbe1ef440388850056020c008800d137100b6008820e8057002c00ec00d053202fc33440118016004c00880830037003401540118026002c00686688017002c0088083047e0072008c0110017002c01681168017002c006801b0106022200dc00b001a15a2005c007047e0034005801b01062dac041800d20721ef440392f91371007600689f11371006e0058011847e0074003805925161ef4403800d25f229c2005c5af0022020c07680110106001c00d82df1992005c0058011026a15c4193801b05be01f4093804d010600bc00385af04c200dc63d8ef280370044041801b001a)) (q (ReplayFast.packedGroup 3 0xc2b581a30c8a0054011802b09e200a433283db09620fd43ff8add0b62250c01c80248013234c0084007800e032401680550016006c00485b90069002600380088017021c003c0030016001c00e80310082009438087050106066a003c0070016020c23c820d04cd001e01880070081002e11f803d0026002c05f858108e200dc15080330039002e01e823f0ca2096c12b80310026008c014800513420fbc0208a79001612d490280d9051204ec0068a830d1a2c7a005c0cd0b5604c400980230052002c002829900364064029810914621ffc01082c70f8200bc60e403d805a00c404d400180f20002003c0070049) (q (ReplayFast.packedGroup 2 0x45c00a80070d1a001402b81c700620024020802d0006007a004c32707ae000600080870012006a003c00715b9002600381688003001c11f80090002004c05f825704b6003c578800b0076009ca74400b800e02fc00780130052005401184b515aa0064003806e8003001c0048017034600040164003800e) (ReplayFast.packedGroup 0 0x5d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27682 : (runProg 6 (evenMask 217) (s27682,get4 s27682 0) p27682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h26 h36 h76 h82 h88 h90 h100 h102 h104 h110 h112 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s27682 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),(R (R Z4865 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1783,(R (R Z6367 u24 24) u88 88),Z1783,Z1783⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7222 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z179,Z3826,Z179,Z179⟩,⟨Z1071,(R (R Z5154 u36 36) u100 100),Z1071,Z1071⟩,⟨Z2121,(R (R Z6734 u24 24) u88 88),Z2121,Z2121⟩,⟨Z2961,Z7352,Z2961,Z2961⟩⟩,⟨⟨Z366,(R (R Z4114 u76 76) u124 124),Z366,Z366⟩,⟨Z1355,(R (R Z5665 u36 36) u100 100),Z1355,Z1355⟩,⟨Z2295,Z6895,Z2295,Z2295⟩,⟨Z3195,(R (R (R Z7547 u24 24) u88 88) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z619 15),Z4494,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u26 Z1501 26),Z6026,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2569 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3357,Z7696,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3682,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,(R Z4934 u76 76),Z922,Z922⟩,⟨(R Z1893 u38 38),(R (R Z6399 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2799 102),(R (R Z7241 u82 82) u104 104),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1142,(R Z5245 u124 124),Z1142,Z1142⟩,⟨Z2146,(R (R Z6760 u82 82) u110 110),Z2146,Z2146⟩,⟨(R Z3016 u90 90),(R (R (R Z7494 u24 24) u88 88) u104 104),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4186,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,Z5738,Z1390,Z1390⟩,⟨Z2358,(R (R Z6949 u24 24) u88 88),Z2358,Z2358⟩,⟨(R Z3227 u110 110),(R (R (R Z7563 u24 24) u88 88) u110 110),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z671,(R (R Z4566 u36 36) u100 100),Z671,Z671⟩,⟨Z1541,(R Z6103 u82 82),Z1541,Z1541⟩,⟨(R u113 Z2624 113),Z7123,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3445,Z7758,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z972,(R (R (R Z5014 u36 36) u76 76) u100 100),Z972,Z972⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z6571,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨Z2855,(R Z7271 u82 82),Z2855,Z2855⟩⟩,⟨⟨Z281,Z3931,Z281,Z281⟩,⟨Z1277,(R Z5312 u124 124),Z1277,Z1277⟩,⟨Z2172,(R (R Z6801 u24 24) u88 88),Z2172,Z2172⟩,⟨Z3074,(R (R Z7510 u24 24) u88 88),Z3074,Z3074⟩⟩,⟨⟨(R u26 Z478 26),(R Z4270 u22 22),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1408 26),(R (R Z5780 u36 36) u100 100),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2510 49),(R Z7031 u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),Z7607,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z714,Z4676,Z714,Z714⟩,⟨Z1606,(R (R (R Z6177 u24 24) u82 82) u88 88),Z1606,Z1606⟩,⟨(R Z2672 u36 36),Z7162,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3498,Z7846,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R (R Z5078 u22 22) u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R Z6659 u110 110),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7292 u82 82),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4042 u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1298 26),(R Z5398 u22 22),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2218,Z6842,Z2218,Z2218⟩,⟨(R u63 Z3128 63),(R (R Z7526 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4344,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1464,(R Z5872 u124 124),Z1464,Z1464⟩,⟨(R u113 Z2536 113),(R Z7052 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3299 127),Z7662,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4768 u22 22),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6230 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4888,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1789 u36 36),(R (R (R Z6374 u24 24) u88 88) u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u102 Z2782 102),(R Z7227 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3841,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1110,Z5175,Z1110,Z1110⟩,⟨Z2134,Z6738,Z2134,Z2134⟩,⟨(R u26 Z2972 26),(R (R Z7400 u24 24) u88 88),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z380,(R Z4126 u22 22),Z380,Z380⟩,⟨Z1363,(R Z5691 u124 124),Z1363,Z1363⟩,⟨Z2318,(R Z6905 u82 82),Z2318,Z2318⟩,⟨Z3200,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4514 u36 36) u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u26 Z1507 26),Z6043,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2575 113),(R Z7100 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3378,Z7718,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z948,(R (R Z4945 u22 22) u76 76),Z948,Z948⟩,⟨(R u102 Z1899 102),(R Z6434 u110 110),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2815 63),(R Z7246 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z244,Z3876,Z244,Z244⟩,⟨Z1168,(R Z5266 u124 124),Z1168,Z1168⟩,⟨Z2150,(R (R Z6765 u24 24) u88 88),Z2150,Z2150⟩,⟨(R u63 Z3023 63),(R (R Z7498 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4206,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1395 26),(R (R Z5765 u36 36) u100 100),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R (R Z2372 u38 38) u48 48),(R (R Z6956 u24 24) u88 88),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u63 Z3234 63),Z7567,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z691,(R (R Z4577 u36 36) u100 100),Z691,Z691⟩,⟨(R Z1548 u90 90),Z6118,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2635 113),Z7127,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3456,Z7766,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3727,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z979,(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),Z979,Z979⟩,⟨Z1978,Z6594,Z1978,Z1978⟩,⟨Z2871,(R (R Z7277 u82 82) u104 104),Z2871,Z2871⟩⟩,⟨⟨Z285,(R Z3976 u76 76),Z285,Z285⟩,⟨(R Z1285 u90 90),(R Z5362 u22 22),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2182,(R (R Z6805 u24 24) u88 88),Z2182,Z2182⟩,⟨Z3086,(R (R Z7514 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4282 u22 22),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1412,(R (R Z5787 u36 36) u100 100),Z1412,Z1412⟩,⟨(R u49 Z2524 49),(R Z7040 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3261 127),Z7626,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z721 u110 110),(R Z4722 u124 124),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R Z1630 u24 24),(R Z6194 u82 82),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z7169 u110 110),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,(R (R Z5117 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2083,(R Z6675 u110 110),Z2083,Z2083⟩,⟨(R u49 Z2927 49),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4060 u22 22) u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1302 26),(R (R Z5470 u36 36) u100 100),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2237 u111 111),Z6869,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3153 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4430 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,Z5959,Z1470,Z1470⟩,⟨Z2541,(R (R Z7082 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3319,(R (R Z7669 u104 104) u110 110),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z747 79),Z4783,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6307,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2733 113),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4906 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1812 u100 100),(R (R Z6383 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2790,(R (R Z7231 u82 82) u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z200 1),Z3854,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5195 u22 22),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2138,Z6746,Z2138,Z2138⟩,⟨(R u26 Z2984 26),(R (R Z7408 u24 24) u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4142,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1370,(R (R Z5711 u36 36) u100 100),Z1370,Z1370⟩,⟨Z2340,(R Z6912 u82 82),Z2340,Z2340⟩,⟨Z3212,(R (R Z7555 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z645 79),Z4534,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,Z6067,Z1516,Z1516⟩,⟨(R u49 Z2597 49),Z7106,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3399,Z7725,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3694,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z952,(R Z4983 u76 76),Z952,Z952⟩,⟨Z1923,Z6535,Z1923,Z1923⟩,⟨(R u127 Z2837 127),(R (R Z7253 u82 82) u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3881,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1177 u88 88),(R (R Z5272 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2154,Z6778,Z2154,Z2154⟩,⟨Z3042,(R (R Z7502 u24 24) u88 88),Z3042,Z3042⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4215 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1399,(R (R Z5769 u36 36) u100 100),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6975 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),Z7577,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z696,(R (R (R Z4584 u36 36) u100 100) u124 124),Z696,Z696⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6139,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2652,Z7136,Z2652,Z2652⟩,⟨Z3465,(R (R Z7819 u104 104) u110 110),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3739,Z88,Z88⟩,⟨Z986,(R (R Z5040 u76 76) u124 124),Z986,Z986⟩,⟨Z2015,Z6611,Z2015,Z2015⟩,⟨(R Z2885 u24 24),(R Z7282 u82 82),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u102 Z289 102),Z3998,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u26 Z1290 26),(R Z5372 u22 22),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2187 u110 110),Z6816,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3094,(R (R (R Z7518 u24 24) u88 88) u110 110),Z3094,Z3094⟩⟩,⟨⟨(R Z510 u90 90),(R Z4292 u22 22),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5823,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2528 113),(R Z7044 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),Z7638,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1648,(R Z6210 u82 82),Z1648,Z1648⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z7177 u82 82),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3539⟩⟩,⟨⟨⟨Z141,Z3799,Z141,Z141⟩,⟨(R Z1048 u22 22),Z5137,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2107,(R Z6695 u110 110),Z2107,Z2107⟩,⟨(R u113 Z2943 113),(R (R Z7318 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4078 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1306 26),(R Z5606 u124 124),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2242,Z6876,Z2242,Z2242⟩,⟨(R u127 Z3164 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z580,Z4452,Z580,Z580⟩,⟨Z1480,(R (R Z5975 u24 24) u88 88),Z1480,Z1480⟩,⟨(R u49 Z2545 49),(R (R Z7086 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,Z7677,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z754 79),Z4827,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6343,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2744 113),(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3663,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4918 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,(R (R Z6390 u24 24) u88 88),Z1871,Z1871⟩,⟨Z2794,(R Z7235 u82 82),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1127 u82 82),(R (R Z5206 u22 22) u124 124),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2142,(R Z6752 u82 82),Z2142,Z2142⟩,⟨(R Z3012 u124 124),(R (R Z7489 u24 24) u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4152 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1381,(R (R Z5716 u36 36) u100 100),Z1381,Z1381⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z6932 u24 24) u88 88),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3221,(R (R Z7559 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4561 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1530,(R Z6087 u110 110),Z1530,Z1530⟩,⟨(R u49 Z2610 49),Z7118,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3432,Z7731,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3701,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z966,(R (R (R Z5002 u36 36) u76 76) u100 100),Z966,Z966⟩,⟨(R u102 Z1969 102),Z6559,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2847 127),(R (R Z7258 u82 82) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3886,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1236 26),Z5285,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2165,(R (R Z6796 u24 24) u88 88),Z2165,Z2165⟩,⟨(R u127 Z3062 127),(R (R Z7506 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u26 Z465 26),Z4250,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1404,(R (R Z5774 u36 36) u100 100),Z1404,Z1404⟩,⟨(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),Z6989,(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112)⟩,⟨(R u127 Z3249 127),Z7585,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z705,(R (R Z4588 u36 36) u100 100),Z705,Z705⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6155 u110 110),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2665,(R Z7157 u104 104),Z2665,Z2665⟩,⟨Z3491,Z7836,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3747,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1006,(R (R Z5063 u36 36) u100 100),Z1006,Z1006⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6630 u104 104),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z2907 u88 88),(R (R Z7288 u82 82) u110 110),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u102 Z293 102),Z4018,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u26 Z1294 26),(R (R (R Z5377 u22 22) u36 36) u100 100),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2205,Z6828,Z2205,Z2205⟩,⟨Z3124,(R (R Z7522 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4306 u22 22) u124 124),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z5830 u124 124),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u113 Z2532 113),(R Z7048 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),Z7647,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4757,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1659,(R (R Z6219 u82 82) u110 110),Z1659,Z1659⟩,⟨(R u49 Z2705 49),(R Z7194 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3572⟩⟩,⟨⟨⟨Z162,Z3814,Z162,Z162⟩,⟨Z1057,(R (R Z5149 u36 36) u100 100),Z1057,Z1057⟩,⟨Z2113,(R (R Z6717 u24 24) u88 88),Z2113,Z2113⟩,⟨(R u113 Z2953 113),(R Z7336 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z349,(R Z4096 u76 76),Z349,Z349⟩,⟨(R u26 Z1310 26),(R (R Z5616 u36 36) u100 100),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2258,Z6883,Z2258,Z2258⟩,⟨Z3177,(R (R (R Z7542 u24 24) u88 88) u110 110),Z3177,Z3177⟩⟩,⟨⟨Z589,Z4470,Z589,Z589⟩,⟨Z1496,Z6011,Z1496,Z1496⟩,⟨(R u49 Z2549 49),(R (R Z7090 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3328,Z7687,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z761 15),(R Z4857 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1756 102),(R (R Z6359 u24 24) u88 88),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2764,(R Z7215 u82 82),Z2764,Z2764⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z787 79),(R (R (R Z4866 u36 36) u100 100) u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1786 u36 36),(R (R Z6370 u24 24) u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7224 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z188 u76 76),Z3829,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1072,(R (R (R Z5155 u36 36) u100 100) u124 124),Z1072,Z1072⟩,⟨Z2122,Z6735,Z2122,Z2122⟩,⟨Z2965,Z7396,Z2965,Z2965⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4116 u76 76) u124 124),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1356,(R (R Z5669 u36 36) u100 100),Z1356,Z1356⟩,⟨Z2300,(R Z6897 u110 110),Z2300,Z2300⟩,⟨Z3196,(R (R (R (R Z7548 u24 24) u88 88) u104 104) u110 110),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z621 15),Z4502,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,Z6031,Z1503,Z1503⟩,⟨(R u113 Z2570 113),Z7095,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3359,Z7707,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,(R (R Z4939 u22 22) u76 76),Z938,Z938⟩,⟨(R Z1894 u38 38),Z6402,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2801,(R Z7243 u82 82),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),(R (R Z5248 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2147,(R Z6761 u82 82),Z2147,Z2147⟩,⟨(R (R Z3017 u90 90) u124 124),(R (R Z7495 u24 24) u88 88),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4188,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1392,(R (R Z5761 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2367,(R (R (R Z6952 u24 24) u88 88) u104 104),Z2367,Z2367⟩,⟨(R Z3228 u110 110),(R (R Z7564 u24 24) u88 88),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z688,(R (R Z4568 u36 36) u100 100),Z688,Z688⟩,⟨Z1542,Z6111,Z1542,Z1542⟩,⟨(R u113 Z2632 113),(R Z7124 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3451,(R Z7759 u110 110),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z973,(R (R (R Z5015 u36 36) u76 76) u100 100),Z973,Z973⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6574 u104 104),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2859,(R (R Z7272 u82 82) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z3935 u36 36) u100 100),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1280,(R Z5341 u22 22),Z1280,Z1280⟩,⟨Z2176,(R (R (R Z6802 u24 24) u88 88) u110 110),Z2176,Z2176⟩,⟨Z3079,(R (R Z7511 u24 24) u88 88),Z3079,Z3079⟩⟩,⟨⟨Z481,(R (R (R Z4273 u22 22) u36 36) u100 100),Z481,Z481⟩,⟨(R u26 Z1409 26),(R (R (R Z5781 u36 36) u100 100) u124 124),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2514 49),(R Z7033 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3256 127),Z7618,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z718,Z4682,Z718,Z718⟩,⟨(R Z1627 u24 24),(R (R (R Z6179 u24 24) u82 82) u88 88),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2673 u36 36),(R Z7163 u110 110),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3500,Z7848,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3767,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1020 u82 82),(R Z5081 u22 22),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),Z6663,(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨(R u49 Z2920 49),(R (R Z7308 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4046,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1299 26),(R Z5400 u22 22),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2223,Z6843,Z2223,Z2223⟩,⟨(R u63 Z3140 63),(R (R (R Z7527 u24 24) u88 88) u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4422,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1465,(R (R Z5899 u24 24) u88 88),Z1465,Z1465⟩,⟨(R u113 Z2537 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7666,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4773,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6246,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2727 113),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u112 (R u79 Z794 79) 112),(R Z4896 u124 124),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1808,(R (R (R Z6375 u24 24) u88 88) u104 104),Z1808,Z1808⟩,⟨Z2783,(R Z7228 u82 82),Z2783,Z2783⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3843,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1111,(R Z5176 u124 124),Z1111,Z1111⟩,⟨Z2135,(R Z6741 u104 104),Z2135,Z2135⟩,⟨Z2977,(R (R Z7401 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨Z390,(R Z4128 u22 22),Z390,Z390⟩,⟨Z1364,Z5693,Z1364,Z1364⟩,⟨Z2319,(R Z6906 u82 82),Z2319,Z2319⟩,⟨Z3201,(R (R Z7552 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4515 u36 36) u100 100),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1510,(R (R Z6046 u24 24) u88 88),Z1510,Z1510⟩,⟨Z2594,Z7102,Z2594,Z2594⟩,⟨Z3380,Z7722,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z949,(R (R (R Z4950 u22 22) u76 76) u124 124),Z949,Z949⟩,⟨(R u102 Z1900 102),Z6454,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2820 63),(R Z7247 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨Z1171,(R (R Z5269 u36 36) u100 100),Z1171,Z1171⟩,⟨Z2151,Z6767,Z2151,Z2151⟩,⟨(R u63 Z3024 63),(R (R Z7499 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4210,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1396 26),(R (R (R Z5766 u36 36) u100 100) u124 124),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2373 u38 38),(R (R Z6957 u24 24) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3235 63),Z7568,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z692,(R (R Z4578 u36 36) u100 100),Z692,Z692⟩,⟨(R Z1549 u90 90),Z6122,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2636 113),Z7131,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3458,Z7767,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z980,(R (R (R Z5020 u36 36) u76 76) u100 100),Z980,Z980⟩,⟨Z2001,Z6595,Z2001,Z2001⟩,⟨(R Z2882 u24 24),(R Z7278 u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u102 Z286 102),Z3978,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1286 u90 90),(R (R (R Z5363 u22 22) u36 36) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2183 u110 110),Z6808,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3087,(R (R (R Z7515 u24 24) u88 88) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R Z507 u76 76),(R Z4284 u22 22),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1413,(R (R (R Z5788 u36 36) u100 100) u124 124),Z1413,Z1413⟩,⟨(R u113 Z2525 113),(R Z7041 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7631,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R Z722 u110 110),(R Z4733 u76 76),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1631 u24 24),(R Z6195 u82 82),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2695 u124 124),Z7171,(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1037,(R (R Z5128 u36 36) u100 100),Z1037,Z1037⟩,⟨Z2102,Z6679,Z2102,Z2102⟩,⟨(R u49 Z2932 49),(R (R Z7315 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4070 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1303 26),(R (R (R Z5471 u36 36) u100 100) u124 124),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R Z2238 u111 111),(R Z6870 u110 110),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3154 127),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z567,(R (R Z4432 u36 36) u100 100),Z567,Z567⟩,⟨Z1471,(R Z5963 u82 82),Z1471,Z1471⟩,⟨(R u49 Z2542 49),(R (R Z7083 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,(R Z7671 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z748 79),(R Z4788 u22 22),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1712,Z6314,Z1712,Z1712⟩,⟨(R u113 Z2738 113),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4909 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1813 u100 100),(R (R (R Z6386 u24 24) u88 88) u110 110),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2791 102),(R Z7232 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3856,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5197 u22 22),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2139,(R Z6748 u82 82),Z2139,Z2139⟩,⟨Z2986,(R (R Z7410 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4144,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1371,(R (R Z5712 u36 36) u100 100),Z1371,Z1371⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z6913 u82 82) u110 110),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3214,(R (R Z7556 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z646 79),(R Z4546 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1519 26),Z6071,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2598 49),Z7107,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3403,Z7726,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,(R Z4988 u76 76),Z961,Z961⟩,⟨(R u102 Z1956 102),Z6547,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2840 127),(R Z7254 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3883,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),(R (R Z5274 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2155,(R (R Z6793 u24 24) u88 88),Z2155,Z2155⟩,⟨(R u127 Z3056 127),(R (R Z7503 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z455,(R (R Z4216 u36 36) u100 100),Z455,Z455⟩,⟨Z1400,(R (R Z5771 u36 36) u100 100),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6981,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3242 63),Z7578,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z697,(R (R Z4585 u36 36) u100 100),Z697,Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6142 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2656,Z7147,Z2656,Z2656⟩,⟨Z3467,(R Z7822 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3742,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z990,(R Z5042 u76 76),Z990,Z990⟩,⟨Z2016,(R Z6615 u110 110),Z2016,Z2016⟩,⟨Z2886,(R (R Z7283 u82 82) u110 110),Z2886,Z2886⟩⟩,⟨⟨Z290,Z4002,Z290,Z290⟩,⟨(R u26 Z1291 26),(R (R (R Z5374 u22 22) u36 36) u100 100),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2188 u110 110),Z6818,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3095,(R (R Z7519 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4294 u22 22),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5825,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u113 Z2529 113),(R Z7045 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),(R Z7639 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4744 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1655,(R Z6211 u82 82),Z1655,Z1655⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z7185 u82 82),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3543⟩⟩,⟨⟨⟨Z146,Z3810,Z146,Z146⟩,⟨Z1051,(R (R Z5138 u36 36) u100 100),Z1051,Z1051⟩,⟨Z2108,Z6703,Z2108,Z2108⟩,⟨(R u113 Z2946 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4080 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1307 26),(R (R Z5611 u36 36) u100 100),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2245,Z6877,Z2245,Z2245⟩,⟨(R u127 Z3165 127),(R (R Z7538 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z581,Z4458,Z581,Z581⟩,⟨Z1482,Z5990,Z1482,Z1482⟩,⟨(R u49 Z2546 49),(R (R Z7087 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,Z7681,Z3325,Z3325⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4836 u124 124),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1736 u36 36),(R (R Z6350 u24 24) u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2745 113),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z878 26),(R (R Z4921 u22 22) u76 76),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1885,(R (R Z6391 u24 24) u88 88),Z1885,Z1885⟩,⟨(R u102 Z2795 102),(R Z7236 u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3863,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z5212 u36 36) u100 100),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2143,(R Z6753 u82 82),Z2143,Z2143⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z7490 u24 24) u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u1 Z424 1),Z4164,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1382,Z5726,Z1382,Z1382⟩,⟨(R Z2347 u111 111),(R (R Z6946 u24 24) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3224 u110 110),(R (R Z7560 u24 24) u88 88),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4562 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1534,Z6091,Z1534,Z1534⟩,⟨(R u113 Z2621 113),Z7120,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3433,Z7743,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3703,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z967,(R Z5005 u76 76),Z967,Z967⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z6563,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u127 Z2849 127),(R Z7260 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z275,Z3895,Z275,Z275⟩,⟨(R u26 Z1242 26),Z5295,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2166,(R (R Z6797 u24 24) u88 88),Z2166,Z2166⟩,⟨(R u127 Z3063 127),(R (R Z7507 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4262 u22 22),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1405 26),(R (R Z5776 u36 36) u100 100),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R (R Z7018 u104 104) u110 110),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112)⟩,⟨(R u127 Z3250 127),Z7587,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z708,Z4624,Z708,Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6159,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2669,Z7158,Z2669,Z2669⟩,⟨Z3493,(R Z7839 u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z113,Z3749,Z113,Z113⟩,⟨Z1016,Z5066,Z1016,Z1016⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z6638 u104 104) u110 110),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7289 u82 82) u110 110),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z294,Z4024,Z294,Z294⟩,⟨(R u26 Z1295 26),(R (R (R Z5379 u22 22) u36 36) u100 100),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2212,Z6829,Z2212,Z2212⟩,⟨(R u63 Z3125 63),(R (R Z7523 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4308 u22 22) u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z5837 u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2533 113),(R (R Z7049 u82 82) u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7651,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4758 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6223 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),(R (R Z7195 u82 82) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3574⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3816,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1058,(R (R Z5150 u36 36) u100 100),Z1058,Z1058⟩,⟨Z2115,Z6721,Z2115,Z2115⟩,⟨(R u113 Z2955 113),Z7340,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z353,(R Z4098 u76 76),Z353,Z353⟩,⟨(R u26 Z1311 26),(R Z5636 u124 124),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z6884 u82 82),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3183,(R (R Z7544 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨Z590,(R (R Z4474 u36 36) u100 100),Z590,Z590⟩,⟨Z1497,(R Z6015 u110 110),Z1497,Z1497⟩,⟨(R u49 Z2550 49),(R (R (R Z7091 u24 24) u88 88) u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3345,Z7691,Z3345,Z3345⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4861 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1757 102),(R (R Z6362 u24 24) u88 88),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2774 u38 38),(R Z7216 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u112 (R u79 Z788 79) 112),(R (R Z4867 u36 36) u100 100),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1787 u36 36),(R (R Z6371 u24 24) u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7225 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3830,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1074,(R (R Z5156 u36 36) u100 100),Z1074,Z1074⟩,⟨Z2130,Z6736,Z2130,Z2130⟩,⟨Z2966,(R (R Z7398 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R Z377 u24 24),(R Z4118 u76 76),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1357,(R (R (R Z5670 u36 36) u100 100) u124 124),Z1357,Z1357⟩,⟨Z2302,(R Z6902 u82 82),Z2302,Z2302⟩,⟨Z3197,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z622 15),(R Z4506 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,(R Z6034 u82 82),Z1504,Z1504⟩,⟨(R u113 Z2572 113),Z7096,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3372,(R (R Z7714 u104 104) u110 110),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3686,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,(R (R Z4941 u22 22) u76 76),Z940,Z940⟩,⟨(R Z1896 u38 38),Z6410,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2806,(R (R Z7244 u82 82) u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z237 65),Z3874,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),(R (R Z5258 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2148,(R Z6762 u82 82),Z2148,Z2148⟩,⟨Z3018,(R (R Z7496 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),(R Z4190 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R (R Z5762 u36 36) u100 100),Z1393,Z1393⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R Z6954 u24 24) u88 88),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R Z3229 u110 110),(R (R Z7565 u24 24) u88 88),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z689,(R (R Z4570 u36 36) u100 100),Z689,Z689⟩,⟨Z1546,(R (R Z6114 u24 24) u88 88),Z1546,Z1546⟩,⟨(R u113 Z2633 113),Z7125,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,Z7762,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3725,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z974,(R (R (R Z5016 u36 36) u76 76) u100 100),Z974,Z974⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R Z6587 u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨Z2860,(R (R Z7273 u82 82) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u102 Z283 102),Z3943,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1282 u90 90),(R (R Z5350 u22 22) u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2177,(R (R Z6803 u24 24) u88 88),Z2177,Z2177⟩,⟨Z3083,(R (R Z7512 u24 24) u88 88),Z3083,Z3083⟩⟩,⟨⟨Z492,(R (R (R Z4274 u22 22) u36 36) u100 100),Z492,Z492⟩,⟨(R u26 Z1410 26),(R (R Z5782 u36 36) u100 100),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2515 49),(R Z7038 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),Z7621,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z719 u110 110),(R Z4688 u124 124),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1628 u24 24),(R Z6186 u82 82),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2680,Z7166,Z2680,Z2680⟩,⟨Z3505,(R Z7851 u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3769,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1021 u88 88),(R Z5087 u22 22),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6667,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2921 49),(R (R Z7309 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4054 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1300 26),(R (R Z5401 u22 22) u124 124),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2224,Z6847,Z2224,Z2224⟩,⟨(R u127 Z3151 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4426,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1467,Z5943,Z1467,Z1467⟩,⟨(R u113 Z2538 113),Z7057,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,(R Z7667 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4774 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6294 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2731 113),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R Z4904 u76 76),Z811,Z811⟩,⟨Z1809,(R (R Z6379 u24 24) u88 88),Z1809,Z1809⟩,⟨(R u102 Z2787 102),(R Z7229 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3847,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1112,Z5178,Z1112,Z1112⟩,⟨Z2136,Z6742,Z2136,Z2136⟩,⟨(R u26 Z2978 26),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z400 u88 88),Z4138,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1366,(R (R Z5709 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2338,(R Z6909 u82 82),Z2338,Z2338⟩,⟨Z3208,(R (R (R Z7553 u24 24) u88 88) u110 110),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4516 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1512 26),(R (R Z6047 u24 24) u88 88),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2595 49),Z7104,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3395,(R Z7723 u110 110),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3691,Z35,Z35⟩,⟨Z950,(R Z4980 u76 76),Z950,Z950⟩,⟨(R u102 Z1901 102),Z6489,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2826 63),(R Z7251 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z249,Z3879,Z249,Z249⟩,⟨Z1174,(R (R Z5270 u36 36) u100 100),Z1174,Z1174⟩,⟨Z2152,Z6768,Z2152,Z2152⟩,⟨(R u63 Z3025 63),(R (R Z7500 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4213 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1397 26),(R (R Z5767 u36 36) u100 100),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R (R Z2374 u38 38) u48 48),(R (R Z6958 u24 24) u88 88),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u63 Z3237 63),(R Z7571 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z694,(R (R Z4579 u36 36) u100 100),Z694,Z694⟩,⟨Z1550,Z6130,Z1550,Z1550⟩,⟨Z2645,Z7132,Z2645,Z2645⟩,⟨Z3460,Z7768,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z984,(R Z5030 u76 76),Z984,Z984⟩,⟨Z2002,(R Z6602 u104 104),Z2002,Z2002⟩,⟨(R Z2883 u24 24),(R (R Z7279 u82 82) u110 110),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z287,Z3982,Z287,Z287⟩,⟨Z1287,(R Z5366 u22 22),Z1287,Z1287⟩,⟨(R Z2184 u110 110),Z6810,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3091,(R (R Z7516 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4288 u22 22),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1414,Z5818,Z1414,Z1414⟩,⟨(R u113 Z2526 113),(R Z7042 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),Z7633,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z723 u110 110),(R Z4738 u76 76),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1644,(R Z6199 u82 82),Z1644,Z1644⟩,⟨(R Z2696 u100 100),(R (R (R Z7174 u24 24) u82 82) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1038,Z5135,Z1038,Z1038⟩,⟨Z2104,Z6683,Z2104,Z2104⟩,⟨Z2935,(R (R (R Z7316 u24 24) u88 88) u110 110),Z2935,Z2935⟩⟩,⟨⟨(R u79 Z335 79),(R Z4072 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1304 26),(R (R Z5472 u36 36) u100 100),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2240 u111 111),Z6873,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3162 127),(R (R (R Z7535 u24 24) u88 88) u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z574,Z4444,Z574,Z574⟩,⟨Z1478,Z5970,Z1478,Z1478⟩,⟨(R u49 Z2543 49),(R (R Z7084 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3321,(R Z7672 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4789 u22 22) u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6322 u104 104),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2739 113),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4910 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1814 u100 100),(R (R (R Z6387 u24 24) u88 88) u110 110),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2792,(R Z7233 u82 82),Z2792,Z2792⟩⟩,⟨⟨(R u1 Z211 1),Z3858,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R (R Z5198 u22 22) u36 36) u100 100),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2140,(R Z6749 u82 82),Z2140,Z2140⟩,⟨Z2997,Z7429,Z2997,Z2997⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4146,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1375,(R (R Z5714 u36 36) u100 100),Z1375,Z1375⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z6916 u82 82),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3216,(R (R (R Z7557 u24 24) u88 88) u110 110),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z647 79),Z4550,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1528,Z6079,Z1528,Z1528⟩,⟨(R u49 Z2608 49),(R Z7111 u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3415,(R Z7727 u110 110),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3697,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z964,(R (R Z4989 u76 76) u124 124),Z964,Z964⟩,⟨(R u102 Z1957 102),Z6551,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2841 127),(R Z7255 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3884,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),(R (R (R Z5275 u36 36) u100 100) u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2156,(R (R Z6794 u24 24) u88 88),Z2156,Z2156⟩,⟨(R u127 Z3057 127),(R (R Z7504 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z459,Z4234,Z459,Z459⟩,⟨Z1401,(R (R (R Z5772 u36 36) u100 100) u124 124),Z1401,Z1401⟩,⟨(R u112 Z2499 112),Z6982,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u63 Z3247 63),(R Z7581 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z702,(R (R Z4586 u36 36) u100 100),Z702,Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6147,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2658,(R Z7152 u104 104),Z2658,Z2658⟩,⟨Z3488,(R (R Z7829 u104 104) u110 110),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3745,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1004,(R (R Z5049 u76 76) u124 124),Z1004,Z1004⟩,⟨(R (R Z2024 u104 104) u111 111),Z6619,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2896,(R Z7285 u82 82),Z2896,Z2896⟩⟩,⟨⟨(R u102 Z291 102),Z4006,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u26 Z1292 26),(R (R (R Z5375 u22 22) u36 36) u100 100),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2189,Z6819,Z2189,Z2189⟩,⟨Z3096,(R (R Z7520 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨Z512,(R Z4296 u22 22),Z512,Z512⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5826 u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2530 113),(R (R Z7046 u82 82) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),Z7640,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4749 u76 76) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1656 u88 88),(R Z6215 u82 82),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2700,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2700,Z2700⟩,Z3563⟩⟩,⟨⟨⟨Z152,Z3811,Z152,Z152⟩,⟨Z1052,Z5141,Z1052,Z1052⟩,⟨Z2110,Z6713,Z2110,Z2110⟩,⟨(R u113 Z2947 113),Z7321,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4082 u36 36) u76 76) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1308 26),(R (R Z5614 u36 36) u100 100),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2246,(R Z6880 u110 110),Z2246,Z2246⟩,⟨(R u127 Z3166 127),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z585,(R Z4462 u124 124),Z585,Z585⟩,⟨Z1494,Z5994,Z1494,Z1494⟩,⟨(R u49 Z2547 49),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,(R Z7684 u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z759 15),(R Z4847 u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1737 u38 38),(R (R Z6354 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2753,(R (R (R Z7213 u24 24) u82 82) u88 88),Z2753,Z2753⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3666,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z887 u22 22),(R Z4926 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1886,(R (R Z6394 u24 24) u88 88),Z1886,Z1886⟩,⟨(R u102 Z2796 102),(R Z7237 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3864,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1129,Z5236,Z1129,Z1129⟩,⟨Z2144,(R Z6754 u82 82),Z2144,Z2144⟩,⟨(R (R Z3014 u90 90) u124 124),(R (R Z7491 u24 24) u88 88),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R u1 Z426 1),Z4168,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1388,Z5727,Z1388,Z1388⟩,⟨Z2354,(R (R Z6947 u24 24) u88 88),Z2354,Z2354⟩,⟨Z3225,(R (R (R Z7561 u24 24) u88 88) u110 110),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4563 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1535,Z6095,Z1535,Z1535⟩,⟨(R u113 Z2622 113),(R Z7121 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3434,Z7754,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3706,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R (R Z5010 u76 76) u124 124),Z969,Z969⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z6566,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u127 Z2850 127),(R (R Z7265 u82 82) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z276,(R Z3910 u22 22),Z276,Z276⟩,⟨Z1273,(R Z5296 u124 124),Z1273,Z1273⟩,⟨Z2170,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2170,Z2170⟩,⟨(R Z3068 u124 124),(R (R (R Z7508 u24 24) u88 88) u110 110),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z472,(R Z4264 u22 22),Z472,Z472⟩,⟨(R u26 Z1406 26),(R (R (R Z5777 u36 36) u100 100) u124 124),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z7023 u110 110),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u127 Z3252 127),Z7592,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z709,Z4652,Z709,Z709⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6163,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2670 u36 36),(R Z7159 u110 110),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3495,Z7842,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5070,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2029 u111 111),(R Z6650 u104 104),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7290 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z300,Z4026,Z300,Z300⟩,⟨(R u26 Z1296 26),(R (R (R (R Z5380 u22 22) u36 36) u100 100) u124 124),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2214,Z6836,Z2214,Z2214⟩,⟨(R u63 Z3126 63),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4310 u22 22),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1447,(R Z5855 u124 124),Z1447,Z1447⟩,⟨(R u113 Z2534 113),(R Z7050 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3294 127),(R Z7653 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4761,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6226 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),(R Z7197 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3575⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3817,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1064,(R (R Z5151 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2116,Z6730,Z2116,Z2116⟩,⟨(R u113 Z2956 113),Z7343,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z354,(R Z4100 u76 76),Z354,Z354⟩,⟨(R u26 Z1312 26),(R (R Z5653 u36 36) u100 100),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u112 Z2269 112),(R (R Z6887 u24 24) u88 88),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3189,(R (R Z7545 u24 24) u88 88),Z3189,Z3189⟩⟩,⟨⟨Z591,(R (R Z4476 u36 36) u100 100),Z591,Z591⟩,⟨Z1499,Z6019,Z1499,Z1499⟩,⟨(R u49 Z2551 49),(R (R Z7092 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3351,Z7692,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4862 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1762 u100 100),(R (R Z6363 u24 24) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2775 u22 22),(R Z7217 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z792 79),Z4884,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1788 u36 36),(R (R (R Z6373 u24 24) u88 88) u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2781,(R Z7226 u82 82),Z2781,Z2781⟩⟩,⟨⟨(R Z190 u100 100),Z3832,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1075,Z5167,Z1075,Z1075⟩,⟨Z2133,Z6737,Z2133,Z2133⟩,⟨(R u26 Z2969 26),(R (R Z7399 u24 24) u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R Z378 u24 24),Z4122,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1361,(R (R Z5671 u36 36) u100 100),Z1361,Z1361⟩,⟨Z2314,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2314,Z2314⟩,⟨Z3199,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z630 15),Z4510,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u26 Z1506 26),Z6042,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2573 113),Z7097,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3375,(R Z7717 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3688,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z941,(R (R (R (R Z4942 u22 22) u36 36) u76 76) u100 100),Z941,Z941⟩,⟨Z1897,Z6411,Z1897,Z1897⟩,⟨(R u63 Z2814 63),(R Z7245 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,Z5261,Z1167,Z1167⟩,⟨Z2149,(R Z6763 u82 82),Z2149,Z2149⟩,⟨(R u63 Z3019 63),(R (R (R Z7497 u24 24) u88 88) u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4202,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R (R Z5763 u36 36) u100 100),Z1394,Z1394⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R (R Z6955 u24 24) u88 88) u110 110),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u63 Z3233 63),(R (R Z7566 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z690,(R (R Z4572 u36 36) u100 100),Z690,Z690⟩,⟨(R Z1547 u90 90),(R (R Z6115 u24 24) u88 88),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2634 113),Z7126,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3455,(R Z7765 u110 110),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3726,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z978,(R (R (R Z5018 u36 36) u76 76) u100 100),Z978,Z978⟩,⟨Z1977,Z6591,Z1977,Z1977⟩,⟨Z2865,(R (R (R Z7274 u82 82) u104 104) u110 110),Z2865,Z2865⟩⟩,⟨⟨Z284,(R Z3974 u76 76),Z284,Z284⟩,⟨(R Z1283 u90 90),(R Z5352 u22 22),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2178,(R (R Z6804 u24 24) u88 88),Z2178,Z2178⟩,⟨Z3085,(R (R Z7513 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨Z503,(R (R (R Z4276 u22 22) u36 36) u100 100),Z503,Z503⟩,⟨Z1411,(R (R (R Z5786 u36 36) u100 100) u124 124),Z1411,Z1411⟩,⟨(R u49 Z2518 49),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),(R Z7623 u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z720 u110 110),(R Z4702 u124 124),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1629,(R Z6190 u82 82),Z1629,Z1629⟩,⟨Z2686,(R Z7168 u110 110),Z2686,Z2686⟩,⟨Z3506,Z7852,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3771,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5095,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),Z6670,(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨(R u49 Z2926 49),(R (R Z7310 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4058 u22 22) u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1301 26),(R Z5402 u22 22),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2236 u111 111),Z6862,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3152 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4428,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1469,Z5958,Z1469,Z1469⟩,⟨(R u113 Z2540 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,(R Z7668 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z745 79),Z4777,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6295 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2732 113),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4905 u22 22) u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1810,(R (R Z6382 u24 24) u88 88),Z1810,Z1810⟩,⟨(R u102 Z2789 102),(R Z7230 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z194,Z3849,Z194,Z194⟩,⟨Z1122,Z5191,Z1122,Z1122⟩,⟨Z2137,(R Z6744 u110 110),Z2137,Z2137⟩,⟨(R u26 Z2981 26),(R (R Z7406 u24 24) u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z401 u104 104),Z4140,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1369,(R (R Z5710 u36 36) u100 100),Z1369,Z1369⟩,⟨Z2339,(R Z6911 u82 82),Z2339,Z2339⟩,⟨Z3210,(R (R Z7554 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨Z643,Z4522,Z643,Z643⟩,⟨(R u26 Z1513 26),Z6059,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2596 49),Z7105,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3397,Z7724,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3692,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z951,(R (R (R Z4981 u36 36) u76 76) u100 100),Z951,Z951⟩,⟨(R u102 Z1905 102),Z6490,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2834 127),(R Z7252 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z258,Z3880,Z258,Z258⟩,⟨(R Z1176 u88 88),(R (R Z5271 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2153,Z6776,Z2153,Z2153⟩,⟨(R u63 Z3037 63),(R (R Z7501 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4214 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1398 26),(R (R Z5768 u36 36) u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6971,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),Z7573,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z695,(R (R (R Z4582 u36 36) u100 100) u124 124),Z695,Z695⟩,⟨(R Z1552 u90 90),Z6131,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨Z2647,(R Z7133 u110 110),Z2647,Z2647⟩,⟨Z3463,Z7811,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3735,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z985,(R Z5031 u76 76),Z985,Z985⟩,⟨Z2003,Z6607,Z2003,Z2003⟩,⟨(R Z2884 u24 24),(R Z7281 u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u102 Z288 102),(R Z3986 u22 22),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u26 Z1289 26),(R (R Z5371 u22 22) u124 124),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2185 u110 110),(R Z6811 u104 104),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3093,(R (R Z7517 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4290 u22 22),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1425,(R Z5821 u124 124),Z1425,Z1425⟩,⟨(R u113 Z2527 113),(R Z7043 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R Z7636 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4740 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1645,(R Z6202 u82 82),Z1645,Z1645⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z7176 u82 82),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3536⟩⟩,⟨⟨⟨Z139,Z3794,Z139,Z139⟩,⟨(R Z1046 u22 22),(R Z5136 u124 124),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2105,(R Z6691 u110 110),Z2105,Z2105⟩,⟨(R u113 Z2940 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4074 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1305 26),Z5601,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2241 u111 111),Z6875,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3163 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z579,Z4450,Z579,Z579⟩,⟨Z1479,(R (R Z5974 u24 24) u88 88),Z1479,Z1479⟩,⟨(R u49 Z2544 49),(R (R Z7085 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3322,(R Z7674 u110 110),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z751 79),(R Z4798 u22 22),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6335 u110 110),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2743 113),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1815 u100 100),(R (R Z6389 u24 24) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2793 102),(R (R Z7234 u82 82) u110 110),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3860,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1126 u88 88),(R Z5201 u22 22),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2141,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2141,Z2141⟩,⟨Z3008,Z7482,Z3008,Z3008⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4150 u36 36) u100 100),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1376,(R (R (R Z5715 u36 36) u100 100) u124 124),Z1376,Z1376⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z6918 u24 24) u88 88),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3218,(R (R Z7558 u24 24) u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4558 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1529,Z6083,Z1529,Z1529⟩,⟨(R u49 Z2609 49),Z7117,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3418,(R Z7729 u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3699,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z965,(R (R (R Z4992 u36 36) u76 76) u100 100),Z965,Z965⟩,⟨(R u102 Z1960 102),(R Z6555 u110 110),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2846 127),(R Z7256 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3885,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1235,(R (R Z5276 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2164,(R (R Z6795 u24 24) u88 88),Z2164,Z2164⟩,⟨(R u127 Z3061 127),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4246 u124 124),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1402,(R (R Z5773 u36 36) u100 100),Z1402,Z1402⟩,⟨(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R Z6985 u104 104),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112)⟩,⟨(R u127 Z3248 127),Z7583,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z703,(R (R Z4587 u36 36) u100 100),Z703,Z703⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6151,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2662,(R (R Z7154 u104 104) u110 110),Z2662,Z2662⟩,⟨Z3489,(R Z7833 u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3746,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1005,Z5061,Z1005,Z1005⟩,⟨(R (R Z2025 u104 104) u111 111),Z6623,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z2906 u104 104),(R Z7286 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4010 u36 36) u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u26 Z1293 26),(R (R (R Z5376 u22 22) u36 36) u100 100),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2191,Z6826,Z2191,Z2191⟩,⟨Z3097,(R (R Z7521 u24 24) u88 88),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z513 15),(R Z4302 u22 22),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z5827,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2531 113),(R Z7047 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3273 63),Z7642,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4751,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1657 u88 88),(R (R Z6218 u82 82) u110 110),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2701 49),(R Z7190 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3566⟩⟩,⟨⟨⟨Z158,Z3813,Z158,Z158⟩,⟨Z1053,Z5145,Z1053,Z1053⟩,⟨Z2112,(R Z6714 u82 82),Z2112,Z2112⟩,⟨(R u113 Z2952 113),Z7332,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1309 26),(R (R (R Z5615 u36 36) u100 100) u124 124),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2252,Z6882,Z2252,Z2252⟩,⟨Z3175,(R (R Z7541 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨Z588,Z4466,Z588,Z588⟩,⟨Z1495,Z5999,Z1495,Z1495⟩,⟨(R u49 Z2548 49),(R (R Z7089 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3327,Z7685,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4849 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1755 102),(R (R Z6358 u24 24) u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2755,(R (R (R Z7214 u24 24) u82 82) u88 88),Z2755,Z2755⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3668,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R (R (R Z4927 u36 36) u76 76) u100 100),Z917,Z917⟩,⟨(R Z1892 u38 38),(R (R Z6395 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2798 102),(R Z7238 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3866,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1141,(R (R Z5237 u36 36) u100 100),Z1141,Z1141⟩,⟨Z2145,(R Z6756 u82 82),Z2145,Z2145⟩,⟨(R (R Z3015 u90 90) u124 124),(R (R Z7493 u24 24) u88 88),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨Z429,(R Z4182 u124 124),Z429,Z429⟩,⟨Z1389,(R Z5736 u124 124),Z1389,Z1389⟩,⟨Z2355,(R (R Z6948 u24 24) u88 88),Z2355,Z2355⟩,⟨(R Z3226 u110 110),(R (R (R Z7562 u24 24) u88 88) u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4564 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1540,(R Z6102 u82 82),Z1540,Z1540⟩,⟨(R u113 Z2623 113),Z7122,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3437,(R Z7755 u110 110),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z970,(R (R (R Z5013 u36 36) u76 76) u100 100),Z970,Z970⟩,⟨(R (R u102 Z1973 102) u104 104),Z6570,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2852 127),(R Z7267 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 Z277 102),(R Z3911 u22 22),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1274,Z5297,Z1274,Z1274⟩,⟨Z2171,(R (R Z6800 u24 24) u88 88),Z2171,Z2171⟩,⟨Z3073,(R (R Z7509 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u26 Z475 26),(R Z4266 u22 22),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1407 26),(R (R Z5778 u36 36) u100 100),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2509 49),Z7026,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),Z7596,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z711,Z4672,Z711,Z711⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6174 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2671 u36 36),Z7161,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3496,(R Z7845 u110 110),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5076 u22 22),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2040,Z6655,Z2040,Z2040⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7291 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z305 15),Z4030,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u26 Z1297 26),(R (R (R Z5381 u22 22) u36 36) u100 100),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2217,Z6838,Z2217,Z2217⟩,⟨(R u63 Z3127 63),(R (R Z7525 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4330 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1452,Z5856,Z1452,Z1452⟩,⟨(R u113 Z2535 113),(R Z7051 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7660 u104 104),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4766 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6227 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2713 49),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3577⟩⟩,⟨⟨⟨Z173,Z3823,Z173,Z173⟩,⟨Z1070,(R (R Z5152 u36 36) u100 100),Z1070,Z1070⟩,⟨Z2119,(R Z6731 u82 82),Z2119,Z2119⟩,⟨(R u113 Z2958 113),Z7350,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z360,(R Z4110 u76 76),Z360,Z360⟩,⟨Z1341,Z5660,Z1341,Z1341⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z6894 u104 104),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3194,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z618,Z4482,Z618,Z618⟩,⟨Z1500,Z6023,Z1500,Z1500⟩,⟨(R u113 Z2568 113),(R (R Z7093 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3352,Z7694,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4863 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1765,(R (R Z6366 u24 24) u88 88),Z1765,Z1765⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7220 u82 82) u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27682 ok27682)
