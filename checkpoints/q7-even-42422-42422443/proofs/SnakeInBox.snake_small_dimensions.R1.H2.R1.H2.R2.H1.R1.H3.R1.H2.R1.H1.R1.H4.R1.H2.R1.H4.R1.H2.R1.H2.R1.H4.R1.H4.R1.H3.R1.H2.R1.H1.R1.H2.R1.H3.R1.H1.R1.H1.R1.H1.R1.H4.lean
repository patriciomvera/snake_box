import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s38354 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249050865) (lf 1044909887320260616) (lf 57349)) (node (lf 1564833) (lf 131952334995552) (lf 127556905664586) (lf 1564833)) (node (lf 8486466157489704943750) (lf 1117010363385823276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1099008067021611204) (lf 891817739512496148) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 9740061028098481635332) (lf 3359031) (lf 93467883945996) (lf 9740061028098481635332)) (node (lf 22542605918217) (lf 360472) (lf 9003056058540317540434) (lf 22542605918217)) (node (lf 7583965201) (lf 954865382027067450) (lf 7583965201) (lf 7583965201)) (node (lf 138554371817700) (lf 1004413778718703654) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 44531361882121) (lf 3260771) (lf 8560090972305744085012) (lf 44531361882121)) (node (lf 11289920813158002606098) (lf 1135043453861691416) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1098999269653364884) (lf 1080980466318442580) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104933028083) (lf 1098983324385181746) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429905047) (lf 10939531288) (lf 1099005860212703268) (lf 14429905047)) (node (lf 32439015923739) (lf 8855256902879259574312) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718556701) (lf 1044940126038065160) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599003) (lf 1044946171204460618) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1335435) (lf 3211529) (lf 97865662087176) (lf 1335435)) (node (lf 2214797329) (lf 8855193839290336739344) (lf 134156257230956) (lf 2214797329)) (node (lf 6241787979) (lf 864786792409727022) (lf 6241787979) (lf 6241787979)) (node (lf 66527500754985) (lf 1044916484390510612) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9597722763) (lf 3522881) (lf 8560090967907697573900) (lf 9597722763)) (node (lf 1044936279962468488) (lf 12214255640) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102158438020456222074355730) (lf 8043735284817523802176) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8855513644349823500462) (lf 1044928579018416170) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 936836693155233932) (lf 3195253) (lf 8707908119275567382548) (lf 936836693155233932)) (node (lf 16443187349) (lf 837755299040804892) (lf 16443187349) (lf 16443187349)) (node (lf 9076798001593970114710) (lf 9150666044325327929434) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040563618513108) (lf 1062954527768805432) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3959644171) (lf 1080956277062393896) (lf 8707691956389057855526) (lf 3959644171)) (node (lf 2072769) (lf 11275075624) (lf 2072769) (lf 2072769)) (node (lf 778327) (lf 12818939916) (lf 778327) (lf 778327)) (node (lf 139105067180253) (lf 1004423677276291154) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 10000343173) (lf 3375389) (lf 8117396129536604045320) (lf 10000343173)) (node (lf 1466531) (lf 9150548910053085855760) (lf 8560235103986494619698) (lf 1466531)) (node (lf 6241689613) (lf 102266795671606) (lf 6241689613) (lf 6241689613)) (node (lf 1117020816129425576) (lf 122607894986788) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 3020038157) (lf 3391821) (lf 8707800028486463782924) (lf 3020038157)) (node (lf 1053944579064422562) (lf 1116998268757737496) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1744981) (lf 131955220676686) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014928) (lf 13959299135) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013723795) (lf 3383707) (lf 13153894436) (lf 12013723795)) (node (lf 100617327796375) (lf 138548935098396) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398278219) (lf 1004384089891045384) (lf 51133398278219) (lf 51133398278219)) (node (lf 2039929) (lf 1044942872669577284) (lf 2039929) (lf 2039929))) (node (node (lf 10478164982626875818004) (lf 100066497658934) (lf 8707691958588081111082) (lf 10478164982626875818004)) (node (lf 1441222253865320480) (lf 9150666016837537234984) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1892581) (lf 945860934504169484) (lf 1892581) (lf 1892581)) (node (lf 1007735) (lf 1099008064269221996) (lf 1007735) (lf 1007735)))) (node (node (node (lf 9597689991) (lf 3309863) (lf 666609713080860684) (lf 9597689991)) (node (lf 88859811084653856798556166) (lf 1116978477548142616) (lf 7674755369545411149892) (lf 88859811084653856798556166)) (node (lf 113813078204559) (lf 9298113876334496874550) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224444023324234301610) (lf 122610311200804) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154239495) (lf 3391835) (lf 97866467393556) (lf 3154239495)) (node (lf 11142328850567594852390) (lf 1117009263874179096) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327672045637) (lf 136354072559706) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662547) (lf 16375513183) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295408787) (lf 864780748316999696) (lf 936849882931986468) (lf 14295408787)) (node (lf 66524816023593) (lf 819747494782402600) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810525) (lf 882810539452432392) (lf 1810525) (lf 1810525)) (node (lf 141303956185273) (lf 1044943978019749958) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537312397) (lf 14362001443) (lf 127555697705016) (lf 10537312397)) (node (lf 125357547602052) (lf 1080969471201902636) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315726437) (lf 122605478903828) (lf 7315726437) (lf 7315726437)) (node (lf 2023615) (lf 6789068426640514777096) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 155659) (lf 1157563659344281792) (lf 91268592222216) (lf 155659)) (node (lf 1564827) (lf 819734300642705424) (lf 120960238452816) (lf 1564827)) (node (lf 6107521035) (lf 136347495694380) (lf 6107521035) (lf 6107521035)) (node (lf 7047274535) (lf 909808494965243924) (lf 7047274535) (lf 7047274535))) (node (node (lf 92918464454789) (lf 3277113) (lf 9002776796880513089548) (lf 92918464454789)) (node (lf 57727112241161) (lf 131948911886360) (lf 57727112241161) (lf 57727112241161)) (node (lf 16107839694) (lf 1080966172667281466) (lf 16107839694) (lf 16107839694)) (node (lf 7584210991) (lf 990883183862710310) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035389081661512728584) (lf 3211625) (lf 7748515297854340235284) (lf 10035389081661512728584)) (node (lf 12550824083) (lf 9150341751067296202780) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 9298239993616737894484) (lf 1761367) (lf 1761367)) (node (lf 16980549875) (lf 1004411580903374904) (lf 16980549875) (lf 16980549875))) (node (node (lf 2214797333) (lf 756694358065217564) (lf 6789167522324991524902) (lf 2214797333)) (node (lf 11585104751532957843482) (lf 8855274917277769089064) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 121510733455517) (lf 1062972116733624328) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846250203) (lf 1098989372571549770) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1089541) (lf 3375377) (lf 111059801817096) (lf 1089541)) (node (lf 6509830161) (lf 105562780467216) (lf 8560181060790966075442) (lf 6509830161)) (node (lf 7315480645) (lf 117659421818926) (lf 7315480645) (lf 7315480645)) (node (lf 13282160193960349040680) (lf 1098983322371915796) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11476787339) (lf 3260741) (lf 8117396131735627300876) (lf 11476787339)) (node (lf 32438747504683) (lf 1080963973643681816) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605361361107) (lf 9298113881832055013440) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161132323242088) (lf 14966734898) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1543675923) (lf 3252619) (lf 11140382756) (lf 1543675923)) (node (lf 31339772796967) (lf 7822284264148849655836) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967255) (lf 1135043453861691488) (lf 8120967255) (lf 8120967255)) (node (lf 7986798679) (lf 891820491177246788) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550643867) (lf 105564055535660) (lf 97867943788586) (lf 12550643867)) (node (lf 532543) (lf 927833888658145320) (lf 532543) (lf 532543)) (node (lf 1827023) (lf 1004400582834143244) (lf 1827023) (lf 1827023)) (node (lf 141304224719069) (lf 1062964968028889170) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13221666949) (lf 3359007) (lf 8707745983091911983112) (lf 13221666949)) (node (lf 10773348923201055662114) (lf 756690501989793816) (lf 9003056040948131495986) (lf 10773348923201055662114)) (node (lf 12249124504285802430476) (lf 7822284278442500816950) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7315742795) (lf 108864469516324) (lf 7315742795) (lf 7315742795))) (node (node (lf 86321394720901) (lf 3211601) (lf 9932406804) (lf 86321394720901)) (node (lf 24741897609229) (lf 14630469656) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933397) (lf 119860995244116) (lf 5704933397) (lf 5704933397)) (node (lf 1153054011731804368) (lf 14093639762) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14161436819) (lf 89619861889040) (lf 14093533220) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 9298113862040845713436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 747672311309844488) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121131113) (lf 1099000917779185732) (lf 8121131113) (lf 8121131113))) (node (node (lf 86322065875085) (lf 927843788759089210) (lf 111062620389426) (lf 86322065875085)) (node (lf 581699) (lf 864791188308672556) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 990868890211549196) (lf 1876131) (lf 1876131)) (node (lf 909407) (lf 6272523563778688778248) (lf 909407) (lf 909407)))) (node (node (node (lf 11208351879) (lf 3375405) (lf 747674506507878412) (lf 11208351879)) (node (lf 127005338443943) (lf 837761893560287256) (lf 8707800059272789360708) (lf 127005338443943)) (node (lf 8781650092566125297806) (lf 1135007169977778230) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389501035) (lf 129749620613156) (lf 8389501035) (lf 8389501035))) (node (node (lf 9731956871) (lf 3178845) (lf 111060607123476) (lf 9731956871)) (node (lf 131403384971431) (lf 1080981565829988376) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510330785989) (lf 16912449632) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315731) (lf 1004410480989077554) (lf 16846315731) (lf 16846315731))) (node (node (lf 14295408773) (lf 981874338628845584) (lf 1044942872669356068) (lf 14295408773)) (node (lf 11511308769138242289688) (lf 963862685005742120) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 6241869909) (lf 891787499385962504) (lf 6241869909) (lf 6241869909)) (node (lf 1121531563521933496) (lf 1062972120894373958) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8117288054694580748428) (lf 16107462768) (lf 111063828348996) (lf 8117288054694580748428)) (node (lf 12027736550504854511682) (lf 14227767340) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852630117) (lf 12819005460) (lf 7852630117) (lf 7852630117)) (node (lf 2105473) (lf 8559955857719852957704) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1138821) (lf 3260675) (lf 8707610875103090622472) (lf 1138821)) (node (lf 1564815) (lf 79171279847440) (lf 127557442535506) (lf 1564815)) (node (lf 129206509461643) (lf 7084369475098456277038) (lf 129206509461643) (lf 129206509461643)) (node (lf 15638257863) (lf 1004417076045676564) (lf 15638257863) (lf 15638257863))) (node (node (lf 92368171745412) (lf 3506491) (lf 108861046964236) (lf 92368171745412)) (node (lf 57728185999369) (lf 864786790262095896) (lf 57728185999369) (lf 57728185999369)) (node (lf 16107839632) (lf 116561118134336) (lf 16107839632) (lf 16107839632)) (node (lf 16175194343) (lf 1099000915765919782) (lf 16175194343) (lf 16175194343))) (node (node (lf 114908697059465) (lf 3285391) (lf 9002902902068126203924) (lf 114908697059465)) (node (lf 1515699) (lf 1116978477548273692) (lf 1515699) (lf 1515699)) (node (lf 135804116164807) (lf 9298140915524447191126) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980582645) (lf 1004417078461595704) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214797321) (lf 10940022812) (lf 101166210285606) (lf 2214797321)) (node (lf 16845856939) (lf 864783493874843688) (lf 16845856939) (lf 16845856939)) (node (lf 121510666338460) (lf 666609717040283660) (lf 121510666338460) (lf 121510666338460)) (node (lf 2072701) (lf 1004418179583852624) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630585349) (lf 3522833) (lf 127552476479496) (lf 4630585349)) (node (lf 12953329809) (lf 116557896908816) (lf 8117477217419641045042) (lf 12953329809)) (node (lf 7315480589) (lf 136351119769646) (lf 7315480589) (lf 7315480589)) (node (lf 136904835915945) (lf 93464864047140) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624500363) (lf 3211591) (lf 8117450174931155845132) (lf 13624500363)) (node (lf 90068884478223274941366282) (lf 102261024309272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410953375891) (lf 1080969471202164800) (lf 120410953375891) (lf 120410953375891)) (node (lf 13577380161132188991568) (lf 13154115652) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5570224147) (lf 3187075) (lf 1062940778772611108) (lf 5570224147)) (node (lf 65424633258023) (lf 9298023790048298139676) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510256153) (lf 12818571300) (lf 6510256153) (lf 6510256153)) (node (lf 16712130775) (lf 1004413780731969604) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627467) (lf 119857706909740) (lf 111062083518506) (lf 12550627467)) (node (lf 1581247) (lf 8855392010868080934952) (lf 1581247) (lf 1581247)) (node (lf 106390194929471084095471648) (lf 891817738975625228) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 139104664527069) (lf 1044956066809110620) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1543577607) (lf 3522847) (lf 8560199052099731406856) (lf 1543577607)) (node (lf 1368103) (lf 837755296490422296) (lf 8117450199120411656248) (lf 1368103)) (node (lf 61028197556295) (lf 113261912113206) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846266603) (lf 111057050353700) (lf 16846266603) (lf 16846266603))) (node (node (lf 85771571798154) (lf 3277139) (lf 909808493555646484) (lf 85771571798154)) (node (lf 1351104630041640972) (lf 16912449560) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 46734814781461) (lf 138552693194836) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255348851) (lf 14967079004) (lf 8255348851) (lf 8255348851))) (node (node (lf 10182728842672787832836) (lf 119857706909763) (lf 16375513124) (lf 10182728842672787832836)) (node (lf 1515577) (lf 9298122869240100470812) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 9127583752) (lf 121510733373595) (lf 121510733373595)) (node (lf 8121032761) (lf 936857580520210502) (lf 8121032761) (lf 8121032761))) (node (node (lf 121506572230797) (lf 1135009371618508858) (lf 129754318340146) (lf 121506572230797)) (node (lf 1630403) (lf 1116992771199516716) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1044912086343999500) (lf 1892515) (lf 1892515)) (node (lf 2105583) (lf 8117197971152999383048) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13356032135) (lf 3359023) (lf 882782497342259212) (lf 13356032135)) (node (lf 127005875364007) (lf 963862685005709336) (lf 8707854103567829532742) (lf 127005875364007)) (node (lf 6510223439) (lf 864793389479493690) (lf 6510223439) (lf 6510223439)) (node (lf 7584194605) (lf 765703202493775910) (lf 7584194605) (lf 7584194605))) (node (node (lf 13892706443) (lf 3408225) (lf 127553281785876) (lf 13892706443)) (node (lf 1071961176664260750) (lf 1080983764853276696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 117112149942421) (lf 954876377143345230) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 1004417078058942514) (lf 2007157) (lf 2007157))) (node (node (lf 5838675991) (lf 1134996725959720976) (lf 1098987168514752548) (lf 5838675991)) (node (lf 136902151184567) (lf 1134999473395957800) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321749) (lf 1004413776705437704) (lf 6510321749) (lf 6510321749)) (node (lf 8389615723) (lf 936859779543466058) (lf 8389615723) (lf 8389615723))) (node (node (lf 221199) (lf 16912769148) (lf 129755526299716) (lf 221199)) (node (lf 98531217821735768159698950) (lf 16107044908) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564517) (lf 801722103908155412) (lf 7852564517) (lf 7852564517)) (node (lf 8658067521) (lf 765686706262540296) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1138823) (lf 3326211) (lf 7305676339897124077576) (lf 1138823)) (node (lf 2214830105) (lf 92368640737296) (lf 129757136912476) (lf 2214830105)) (node (lf 1053955576127045770) (lf 102266258800686) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781959) (lf 990896931314827284) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033271307) (lf 3408193) (lf 120955675049996) (lf 5033271307)) (node (lf 128105521160329) (lf 1116988373152940056) (lf 128105521160329) (lf 128105521160329)) (node (lf 102158438020456222141603906) (lf 131954281152576) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040943791) (lf 828755796300333098) (lf 16040943791) (lf 16040943791))) (node (node (lf 114909770817673) (lf 3482023) (lf 8560226080294565445652) (lf 114909770817673)) (node (lf 2007219) (lf 7822239228152575868956) (lf 2007219) (lf 2007219)) (node (lf 1108007568553951430) (lf 9150666042126304673878) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664461525) (lf 990896933730746424) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1946378251) (lf 864783498371137576) (lf 114360350015526) (lf 1946378251)) (node (lf 16980123835) (lf 113260972589096) (lf 16980123835) (lf 16980123835)) (node (lf 138553297895580) (lf 122604942032908) (lf 138553297895580) (lf 138553297895580)) (node (lf 14020102025499227553884) (lf 1062972121565462608) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 2483200005) (lf 3277077) (lf 7748434226463977652232) (lf 2483200005)) (node (lf 352291) (lf 136349106503696) (lf 8117504239017405317170) (lf 352291)) (node (lf 7315628113) (lf 1116988373153349678) (lf 7315628113) (lf 7315628113)) (node (lf 136905372803241) (lf 105015306240036) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 24740957888523) (lf 3162443) (lf 7674755338759085572108) (lf 24740957888523)) (node (lf 129205167055019) (lf 963875879145439256) (lf 129205167055019) (lf 129205167055019)) (node (lf 8043744303020015894674) (lf 9298239982621621616704) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419347177) (lf 14966898758) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10134659219) (lf 3416479) (lf 936842186350477348) (lf 10134659219)) (node (lf 101717107957927) (lf 119857237147676) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549291054145634328) (lf 1004379691844468744) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16577781975) (lf 1004418178778546244) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286173) (lf 11678277678) (lf 129753781469226) (lf 1286173)) (node (lf 1581121) (lf 981877084186689576) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 909804096918732812) (lf 942183) (lf 942183)) (node (lf 9445872513900345131228) (lf 1099000919389798492) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4764852231) (lf 3309861) (lf 8707854069482969071624) (lf 4764852231)) (node (lf 56628540153895) (lf 963856087935844376) (lf 8707809059874974351416) (lf 56628540153895)) (node (lf 131405666967755) (lf 131953610063926) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943787) (lf 115455096930340) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154255887) (lf 3211609) (lf 1098959680723779604) (lf 3154255887)) (node (lf 1433647) (lf 1117005965339246616) (lf 1433647) (lf 1433647)) (node (lf 6241820693) (lf 136353804124246) (lf 6241820693) (lf 6241820693)) (node (lf 8255332403) (lf 15839256684) (lf 8255332403) (lf 8255332403))) (node (node (lf 10182981046450943836164) (lf 756694357259911184) (lf 945853783786012708) (lf 10182981046450943836164)) (node (lf 31339772715033) (lf 1116978477548699676) (lf 31339772715033) (lf 31339772715033)) (node (lf 8191345281055680184474) (lf 1004400582565707784) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775456441) (lf 1004418178912763974) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121506840682645) (lf 1135012670153392192) (lf 111063023042616) (lf 121506840682645)) (node (lf 11953940565910645915652) (lf 1116994970222805036) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990851) (lf 1098983321835044876) (lf 1990851) (lf 1990851)) (node (lf 2056431) (lf 666607514057605128) (lf 2056431) (lf 2056431)))) (node (node (node (lf 22541666230281) (lf 3195187) (lf 1062926485121433612) (lf 22541666230281)) (node (lf 8486322021408760414342) (lf 1134999473395925016) (lf 8707800062571324244042) (lf 8486322021408760414342)) (node (lf 53331750412305) (lf 12483035194) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135039063399416036) (lf 1004403883113906214) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7600842263877932630150) (lf 3539297) (lf 7453286327881157722132) (lf 7600842263877932630150)) (node (lf 32439284424723) (lf 136347495694360) (lf 32439284424723) (lf 32439284424723)) (node (lf 134705007206549) (lf 9150666037728258162766) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724936103172250681428) (lf 1004423675128807474) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12282159251) (lf 102265520603160) (lf 1098992666072973348) (lf 12282159251)) (node (lf 16711622825) (lf 7084369471799921393704) (lf 16711622825) (lf 16711622825)) (node (lf 6510321693) (lf 1004418174752014344) (lf 6510321693) (lf 6510321693)) (node (lf 8255332411) (lf 1004418179181199434) (lf 8255332411) (lf 8255332411))) (node (node (lf 86441664369572614215221262) (lf 1135020366734786638) (lf 127556637229126) (lf 86441664369572614215221262)) (node (lf 1035945575865442498) (lf 116554675683372) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638241477) (lf 1004403881905946644) (lf 15638241477) (lf 15638241477)) (node (lf 8657969249) (lf 891787497707962376) (lf 8657969249) (lf 8657969249)))))) (node (node (node (node (node (lf 155653) (lf 17249018097) (lf 1062924286098178056) (lf 155653)) (node (lf 1826977) (lf 136350381572192) (lf 129755928952906) (lf 1826977)) (node (lf 1663051) (lf 119853210615852) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 891794096455729172) (lf 1892455) (lf 1892455))) (node (node (lf 9740061028098951421958) (lf 3408183) (lf 6567806579146423091212) (lf 9740061028098951421958)) (node (lf 57727112241189) (lf 116553870049304) (lf 8707908158857985982556) (lf 57727112241189)) (node (lf 62128917192721) (lf 963872581281824826) (lf 62128917192721) (lf 62128917192721)) (node (lf 138554573168868) (lf 1004417077253636134) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 10035172900632860393480) (lf 3309923) (lf 9002812830075578630164) (lf 10035172900632860393480)) (node (lf 11289920815357025861650) (lf 92369446043676) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1098995421161226388) (lf 1117009263874277460) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641320661) (lf 882806688410271800) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 963870385950048390) (lf 136350381572120) (lf 1099008059235991588) (lf 963870385950048390)) (node (lf 67623924949035) (lf 9150404808059149271080) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389369885) (lf 1044909887320743944) (lf 8389369885) (lf 8389369885)) (node (lf 16980598971) (lf 1062960575552520266) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597579) (lf 3260681) (lf 101164197019656) (lf 1597579)) (node (lf 4362346521) (lf 9664036880) (lf 8707691962986127622194) (lf 4362346521)) (node (lf 7315529803) (lf 9150449847353957941294) (lf 7315529803) (lf 7315529803)) (node (lf 66528037642281) (lf 1062954525352886292) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403029131) (lf 3547567) (lf 7231952416195958210572) (lf 10403029131)) (node (lf 1044936279962468488) (lf 954863182198259736) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 120410953392339) (lf 954868680561950784) (lf 120410953392339) (lf 120410953392339)) (node (lf 1974385) (lf 1062972119015325738) (lf 1974385) (lf 1974385))) (node (node (lf 936836693155233928) (lf 3277173) (lf 9003056024455457079316) (lf 936836693155233928)) (node (lf 2007189) (lf 8855274910680699322396) (lf 2007189) (lf 2007189)) (node (lf 6510272597) (lf 9298276025712291807322) (lf 6510272597) (lf 6510272597)) (node (lf 2023543) (lf 1062950674377728056) (lf 2023543) (lf 2023543))) (node (node (lf 6107389979) (lf 1134999476013858856) (lf 8707745999584586399782) (lf 6107389979)) (node (lf 16980123805) (lf 131952670539816) (lf 16980123805) (lf 16980123805)) (node (lf 778319) (lf 9396019212) (lf 778319) (lf 778319)) (node (lf 16980599021) (lf 1044950575089516626) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 13221568645) (lf 3391773) (lf 8560117987306438590472) (lf 13221568645)) (node (lf 24741763391493) (lf 981863890047156240) (lf 9002956961756329164850) (lf 24741763391493)) (node (lf 7315431437) (lf 7822257256844736544822) (lf 7315431437) (lf 7315431437)) (node (lf 1117024664621465768) (lf 107764957872164) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 24740957888517) (lf 3490125) (lf 8560235083095773691916) (lf 24740957888517)) (node (lf 1053937981793255562) (lf 13825064984) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6241820755) (lf 136353267253326) (lf 6241820755) (lf 6241820755)) (node (lf 1153054011731837160) (lf 13960208464) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161207443) (lf 3408255) (lf 13288128548) (lf 14161207443)) (node (lf 135801968418983) (lf 7896161312436369653788) (lf 135801968418983) (lf 135801968418983)) (node (lf 67626206978123) (lf 105012487553032) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121147497) (lf 1062957271447494724) (lf 8121147497) (lf 8121147497))) (node (node (lf 10478164982626875817996) (lf 1116992774085738550) (lf 8560226092389193351210) (lf 10478164982626875817996)) (node (lf 17248559289) (lf 9298239969427482083368) (lf 17248559289) (lf 17248559289)) (node (lf 1925349) (lf 945832893937762316) (lf 1925349) (lf 1925349)) (node (lf 1007727) (lf 1099008066416705644) (lf 1007727) (lf 1007727)))) (node (node (node (lf 10134560903) (lf 3162411) (lf 81373255860236) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 1134992876326060056) (lf 8117477227315245695044) (lf 88859811120682653817520134)) (node (lf 131405532684431) (lf 963870382258569270) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941613) (lf 127556167467044) (lf 1941613) (lf 1941613))) (node (node (lf 5301723143) (lf 3440987) (lf 101165002326036) (lf 5301723143)) (node (lf 11142328850567594852366) (lf 1135023662652096536) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995510293) (lf 138553095848026) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662515) (lf 16376389748) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312389) (lf 10939924496) (lf 1044936275599491108) (lf 10537312389)) (node (lf 66524816023577) (lf 864783491727196200) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510321755) (lf 882780300131205128) (lf 6510321755) (lf 6510321755)) (node (lf 1153058410315284712) (lf 1044943972181205062) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121506572181645) (lf 14362894422) (lf 129754720993336) (lf 121506572181645)) (node (lf 1026937276495052932) (lf 1116998268757737516) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852597349) (lf 1004393986301149204) (lf 7852597349) (lf 7852597349)) (node (lf 1958111) (lf 7305577260705321746440) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 286739) (lf 3162371) (lf 6789149491433807593480) (lf 286739)) (node (lf 1826971) (lf 864770297587499024) (lf 127557308317776) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 138546787385388) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 6912794663) (lf 1004413777510744084) (lf 6912794663) (lf 6912794663))) (node (node (lf 756683911430455428) (lf 3359035) (lf 97865930522636) (lf 756683911430455428)) (node (lf 31338833158153) (lf 136347495268376) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027440272) (lf 1116994970223116346) (lf 14027440272) (lf 14027440272)) (node (lf 7449927727) (lf 1004423674323501094) (lf 7449927727) (lf 7449927727))) (node (node (lf 10035389081661512712200) (lf 3260777) (lf 8707745989688981749780) (lf 10035389081661512712200)) (node (lf 16308986035) (lf 9297915703657241051164) (lf 16308986035) (lf 16308986035)) (node (lf 5839151175) (lf 9298276022413756923988) (lf 5839151175) (lf 5839151175)) (node (lf 16443662549) (lf 909832140437930040) (lf 16443662549) (lf 16443662549))) (node (node (lf 31337759285257) (lf 89620667007004) (lf 8560054953404329705510) (lf 31337759285257)) (node (lf 12550824107) (lf 9150422822457658785832) (lf 12550824107) (lf 12550824107)) (node (lf 139103053766813) (lf 1098983321566609416) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250171) (lf 1099000918181838922) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 872488965) (lf 3408145) (lf 114358336749576) (lf 872488965)) (node (lf 6510092321) (lf 864770299735310352) (lf 9002902918560800620594) (lf 6510092321)) (node (lf 5033730061) (lf 119858445107246) (lf 5033730061) (lf 5033730061)) (node (lf 13282196222757368004648) (lf 1099000914557960212) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624270987) (lf 3293509) (lf 8707691942095406694412) (lf 13624270987)) (node (lf 58827026571307) (lf 1116992771199516696) (lf 58827026571307) (lf 58827026571307)) (node (lf 120410819158163) (lf 963875879816708160) (lf 120410819158163) (lf 120410819158163)) (node (lf 13577312605488510992464) (lf 12819300408) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812111379) (lf 3424633) (lf 828753594659684388) (lf 1812111379)) (node (lf 31339772796951) (lf 864776896805077020) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510272537) (lf 9298276037806919712880) (lf 6510272537) (lf 6510272537)) (node (lf 7986667575) (lf 891820484734795844) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698127515) (lf 1335340) (lf 101166478721066) (lf 14698127515)) (node (lf 516155) (lf 8855364989270316662824) (lf 516155) (lf 516155)) (node (lf 6510321745) (lf 828739303625916428) (lf 6510321745) (lf 6510321745)) (node (lf 141304224653533) (lf 1062972121699680338) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 882786900221427845) (lf 3408159) (lf 7453376393276635529224) (lf 882786900221427845)) (node (lf 88255274378863047984037892) (lf 85764859985944) (lf 9003074055346641010738) (lf 88255274378863047984037892)) (node (lf 1695823) (lf 864791190456238134) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 108858027065380) (lf 7315742763) (lf 7315742763))) (node (node (lf 702640716170477700) (lf 3162451) (lf 801722100888141844) (lf 702640716170477700)) (node (lf 59926403964965) (lf 786456) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327672045651) (lf 14227865684) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153054011597586640) (lf 14966997074) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 7748434236364146507923) (lf 89620667195420) (lf 14764703780) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 8043744272225569259548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439179) (lf 1004393985495842824) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528306077753) (lf 909835989198389318) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537361557) (lf 102265520914490) (lf 114361155321906) (lf 10537361557)) (node (lf 614467) (lf 12214255660) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 1004423672578670604) (lf 1925351) (lf 1925351)) (node (lf 115457138689183988937637950) (lf 76974940848136) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13355835527) (lf 3391789) (lf 765688905285795852) (lf 13355835527)) (node (lf 100616656707719) (lf 864783491727163416) (lf 8707854102468317904964) (lf 100616656707719)) (node (lf 8781650092566125265038) (lf 9150666024534118629430) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68726792478765) (lf 129757338239012) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11745239183) (lf 3293533) (lf 114359142055956) (lf 11745239183)) (node (lf 131403384938639) (lf 1117010363385823256) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206611) (lf 136355548954736) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315699) (lf 891817741525762098) (lf 16846315699) (lf 16846315699))) (node (node (lf 954848892909928580) (lf 89619862126608) (lf 1062957271447273508) (lf 954848892909928580)) (node (lf 12953526455) (lf 92365419544616) (lf 12953526455) (lf 12953526455)) (node (lf 8389369947) (lf 1004411577682149384) (lf 8389369947) (lf 8389369947)) (node (lf 1153058410315186360) (lf 1098987173548294214) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 270363) (lf 16643981347) (lf 114362363281476) (lf 270363)) (node (lf 12027664488512300269574) (lf 14362001452) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315693637) (lf 9932890132) (lf 7315693637) (lf 7315693637)) (node (lf 8658067577) (lf 8707529810309797806088) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 93467615510536) (lf 1204357)) (node (lf 1826959) (lf 1116971880478343184) (lf 129756465823826) (lf 1826959)) (node (lf 129207314768011) (lf 7822239238048180518958) (lf 129207314768011) (lf 129207314768011)) (node (lf 15638257831) (lf 945860935041040404) (lf 15638257831) (lf 15638257831))) (node (node (lf 92368641532038) (lf 3522875) (lf 111060070252556) (lf 92368641532038)) (node (lf 101716168335497) (lf 11677319192) (lf 101716168335497) (lf 101716168335497)) (node (lf 1728595) (lf 117660629778496) (lf 1728595) (lf 1728595)) (node (lf 16175194319) (lf 12819185706) (lf 16175194319) (lf 16175194319))) (node (node (lf 88520417976457) (lf 3375473) (lf 8560199058696801173524) (lf 88520417976457)) (node (lf 12416606357) (lf 95667980976156) (lf 12416606357) (lf 12416606357)) (node (lf 118211661586583) (lf 1080981565830070358) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641205973) (lf 945860937456959544) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3825410057) (lf 1134996726765027356) (lf 107763280150566) (lf 3825410057)) (node (lf 9224227823600260169882) (lf 8855301938875533361192) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135028616763703452) (lf 1004384090159480844) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727329366109) (lf 990906273606893648) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1409392645) (lf 3391763) (lf 129751499767816) (lf 1409392645)) (node (lf 1335331) (lf 117657408552976) (lf 8560199075189475590194) (lf 1335331)) (node (lf 6241787973) (lf 138550143057966) (lf 6241787973) (lf 6241787973)) (node (lf 136905372803301) (lf 1564708) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7453250302387237781643) (lf 3260743) (lf 8560172032700990390284) (lf 7453250302387237781643)) (node (lf 90068884532266470469812234) (lf 1080966172666970136) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605092909203) (lf 1116998268757999680) (lf 133605092909203) (lf 133605092909203)) (node (lf 132507192107241) (lf 14966882372) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5570256915) (lf 3219847) (lf 11408850980) (lf 5570256915)) (node (lf 93696104730989123407855638) (lf 113260167282716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120868889) (lf 122606687084582) (lf 8120868889) (lf 8120868889)) (node (lf 16712130743) (lf 936856481008582724) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111115) (lf 10939531308) (lf 114360618450986) (lf 14698111115)) (node (lf 1564859) (lf 9298113868637915480104) (lf 1564859) (lf 1564859)) (node (lf 843877) (lf 891789698409218060) (lf 843877) (lf 843877)) (node (lf 16980549869) (lf 1062970471157170268) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 2617319431) (lf 3178789) (lf 9002920909869565952008) (lf 2617319431)) (node (lf 30239724216359) (lf 864776894657298456) (lf 8707746009480191049784) (lf 30239724216359)) (node (lf 43435743043599) (lf 116560447045686) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726091) (lf 122609103093796) (lf 15906726091) (lf 15906726091))) (node (node (lf 85771370446980) (lf 3293523) (lf 936830091722522644) (lf 85771370446980)) (node (lf 1351139264859291684) (lf 963883575726948376) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 64327135158293) (lf 119861129461846) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852679251) (lf 15570821224) (lf 7852679251) (lf 7852679251))) (node (node (lf 83418980732527781374738436) (lf 138549404860483) (lf 891810587452260388) (lf 83418980732527781374738436)) (node (lf 35737953558569) (lf 981870487116922908) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003407855819) (lf 14966390792) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955258445950943288) (lf 1004417079401119814) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14832345243) (lf 12886237248) (lf 134152364916786) (lf 14832345243)) (node (lf 1663171) (lf 1135007169977434156) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1062954524816015372) (lf 1990891) (lf 1990891)) (node (lf 2105567) (lf 8559919828922833928200) (lf 2105567) (lf 2105567)))) (node (node (node (lf 7305658333200028598407) (lf 3457327) (lf 909804095509135372) (lf 7305658333200028598407)) (node (lf 6715398561535624495238) (lf 92365419511832) (lf 8707908146763358076998) (lf 6715398561535624495238)) (node (lf 7583965263) (lf 9150449853951027707962) (lf 7583965263) (lf 7583965263)) (node (lf 8389500973) (lf 12819152934) (lf 8389500973) (lf 8389500973))) (node (node (lf 11745222791) (lf 3473761) (lf 129752305074196) (lf 11745222791)) (node (lf 1071961176664227982) (lf 1117012562409111576) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319253) (lf 963883576398102606) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528306159701) (lf 945860937054306354) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5838659603) (lf 10939105304) (lf 1062960569982205988) (lf 5838659603)) (node (lf 136901614297257) (lf 95668786282536) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057749) (lf 936823495659749384) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615707) (lf 1004417079669555274) (lf 8389615707) (lf 8389615707))) (node (node (lf 778267) (lf 981897979403911246) (lf 134153572876356) (lf 778267)) (node (lf 127008023109831) (lf 16643981356) (lf 127008023109831) (lf 127008023109831)) (node (lf 6778560549) (lf 1004400583371014164) (lf 6778560549) (lf 6778560549)) (node (lf 8658034801) (lf 9127100424) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1204359) (lf 3408135) (lf 7453250292487068925960) (lf 1204359)) (node (lf 2214830097) (lf 7600815242275805528080) (lf 134155183489116) (lf 2214830097)) (node (lf 1053962173196812426) (lf 7822257252446690033710) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577781927) (lf 990873288258060308) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 3440961) (lf 127552744914956) (lf 2885804043)) (node (lf 101166412513416) (lf 1135002771930857496) (lf 101166412513416) (lf 101166412513416)) (node (lf 102157552558725185994768402) (lf 136352327729216) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040911055) (lf 891817740988891178) (lf 16040911055) (lf 16040911055))) (node (node (lf 720655664502898824) (lf 3506545) (lf 8707800032884510294036) (lf 720655664502898824)) (node (lf 16443138197) (lf 9150404801462079504412) (lf 16443138197) (lf 16443138197)) (node (lf 999917328870719638) (lf 9298276023513268551766) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980549861) (lf 990893079467360312) (lf 16980549861) (lf 16980549861))) (node (node (lf 3959660571) (lf 11275624488) (lf 127554489745446) (lf 3959660571)) (node (lf 1532061) (lf 116559507521576) (lf 1532061) (lf 1532061)) (node (lf 1826911) (lf 1004393985764278284) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675347548) (lf 1099000918584492112) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630683653) (lf 3293461) (lf 8117369107938839773192) (lf 4630683653)) (node (lf 417827) (lf 138548129792016) (lf 8560226096787239862322) (lf 417827)) (node (lf 6241787917) (lf 9150666020136072118318) (lf 6241787917) (lf 6241787917)) (node (lf 1117024664621465828) (lf 122607492284452) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1946263563) (lf 3244363) (lf 8117477196528920117260) (lf 1946263563)) (node (lf 129204361715851) (lf 981890277923356696) (lf 129204361715851) (lf 129204361715851)) (node (lf 8929188018558074372242) (lf 116562057658446) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057856721) (lf 13557555274) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10403094675) (lf 3473789) (lf 1044928579017981988) (lf 10403094675)) (node (lf 101717107859607) (lf 10469769244) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449786155032) (lf 666607515869544456) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16577781943) (lf 990899676537126980) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237020685) (lf 837769597188259894) (lf 134151828045866) (lf 51129237020685)) (node (lf 1441187619047669792) (lf 8855419032465845207080) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 942187) (lf 1004413776973873164) (lf 942187) (lf 942187)) (node (lf 1056891) (lf 1062977068226936936) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4764917767) (lf 3326245) (lf 8707908112678497615880) (lf 4764917767)) (node (lf 56627600613383) (lf 981870486713761816) (lf 8707854095871248138296) (lf 56627600613383)) (node (lf 114912858300559) (lf 136351656640566) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250187) (lf 122609640030244) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301739535) (lf 3277145) (lf 91269397528596) (lf 5301739535)) (node (lf 25841409253391) (lf 963886874261880856) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852433477) (lf 138552827412566) (lf 7852433477) (lf 7852433477)) (node (lf 7718199347) (lf 15838576735) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981046451145187332) (lf 89619861700624) (lf 990889780730806308) (lf 10182981046451145187332)) (node (lf 66524279136297) (lf 9150666010240467468316) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675162) (lf 860288693024784392) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283625) (lf 990900782491205702) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10805813389) (lf 13825761358) (lf 114361557975096) (lf 10805813389)) (node (lf 125908377182341) (lf 12885426220) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990819) (lf 1099000914021089292) (lf 1990819) (lf 1990819)) (node (lf 2056383) (lf 6272559592575707807752) (lf 2056383) (lf 2056383)))) (node (node (node (lf 79790579942186610048679940) (lf 3277107) (lf 1098955282677268492) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 100059182366744) (lf 8560235120479169036368) (lf 8486322024707295297670)) (node (lf 62127843434513) (lf 131953878499386) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135039063399416036) (lf 882796792805621798) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1187857) (lf 3162467) (lf 7674647256766074994708) (lf 1187857)) (node (lf 63225878470707) (lf 138546787385368) (lf 63225878470707) (lf 63225878470707)) (node (lf 134704470204565) (lf 8043744303011894837332) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724918087124272316500) (lf 1044940128856637490) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14429642899) (lf 105564055535640) (lf 1044950569250865188) (lf 14429642899)) (node (lf 136902151184553) (lf 100066832859176) (lf 136902151184553) (lf 136902151184553)) (node (lf 68725987057693) (lf 990896930509520904) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255135803) (lf 990902981514461258) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319067) (lf 117658683703382) (lf 129755660517446) (lf 1319067)) (node (lf 963883583311200390) (lf 1080980466318344236) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443613413) (lf 882810540257738772) (lf 16443613413) (lf 16443613413)) (node (lf 8657969217) (lf 909801896485879816) (lf 8657969217) (lf 8657969217)))))) (node (node (node (node (node (lf 90119) (lf 17249018049) (lf 1098953083654012936) (lf 90119)) (node (lf 1269911) (lf 138549404860512) (lf 134153975529546) (lf 1269911)) (node (lf 6107553867) (lf 1117012562409111596) (lf 6107553867) (lf 6107553867)) (node (lf 7986815079) (lf 1004411578487455764) (lf 7986815079) (lf 7986815079))) (node (node (lf 9740061028098951421956) (lf 3424567) (lf 7674611223571009454092) (lf 9740061028098951421956)) (node (lf 31338833174537) (lf 117653515894808) (lf 9003074085033454960744) (lf 31338833174537)) (node (lf 12396716473473078771728) (lf 981886979791339578) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1957999) (lf 945847187588923430) (lf 1957999) (lf 1957999))) (node (node (lf 10035389073414974177288) (lf 3342691) (lf 8560117993903508357140) (lf 10035389073414974177288)) (node (lf 12550856883) (lf 8043537106642709839900) (lf 12550856883) (lf 12550856883)) (node (lf 9003002017000365523092) (lf 1135023662652194900) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114419) (lf 1004410481391730744) (lf 16712114419) (lf 16712114419))) (node (node (lf 1677910037) (lf 136352529055768) (lf 93469628776486) (lf 1677910037)) (node (lf 11584834533905444192282) (lf 102265856147496) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 105181121531399715726983196) (lf 1062954524547579912) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16846315739) (lf 1062960569982378058) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1335443) (lf 3293449) (lf 107761266884616) (lf 1335443)) (node (lf 6509830169) (lf 7084369458605781860368) (lf 7748524321546269409330) (lf 6509830169)) (node (lf 5436432397) (lf 113261375242286) (lf 5436432397) (lf 5436432397)) (node (lf 13282196226605860044900) (lf 1062930883168428052) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11476770955) (lf 3178821) (lf 7453313345080875483148) (lf 11476770955)) (node (lf 127555698237576) (lf 963870381587218456) (lf 127555698237576) (lf 127555698237576)) (node (lf 133605092925651) (lf 8855392024062220468288) (lf 133605092925651) (lf 133605092925651)) (node (lf 62129856946281) (lf 1098983323848310826) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 936836693155217544) (lf 3309941) (lf 9003074038853966594068) (lf 936836693155217544)) (node (lf 134152768077972) (lf 9297996768450533867548) (lf 134152768077972) (lf 134152768077972)) (node (lf 8120885333) (lf 1117024657037197408) (lf 8120885333) (lf 8120885333)) (node (lf 8121147495) (lf 1062972119954849848) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537361555) (lf 100066497314860) (lf 8560226090190170095654) (lf 10537361555)) (node (lf 2072733) (lf 136350717116456) (lf 2072733) (lf 2072733)) (node (lf 1827035) (lf 14966423564) (lf 1827035) (lf 1827035)) (node (lf 16980599005) (lf 1044950569250971730) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 10000375941) (lf 3490077) (lf 8707691939896383438856) (lf 10000375941)) (node (lf 55528357437477) (lf 1116971880478933008) (lf 8560280139982768406578) (lf 55528357437477)) (node (lf 7315628045) (lf 9150422830154240180278) (lf 7315628045) (lf 7315628045)) (node (lf 1117024664621449384) (lf 107758515421220) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 3020136461) (lf 3359055) (lf 8707854071681992327180) (lf 3020136461)) (node (lf 1053944578863022218) (lf 14227767320) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5704933445) (lf 138552290541646) (lf 5704933445) (lf 5704933445)) (node (lf 1085498367919587536) (lf 13959422032) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013756563) (lf 3473791) (lf 13556596772) (lf 12013756563)) (node (lf 135801968320663) (lf 8043735265026314502172) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398212635) (lf 74773166325768) (lf 51133398212635) (lf 51133398212635)) (node (lf 66528440295481) (lf 1062972120760156228) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10478164980977407000588) (lf 1135007172595253302) (lf 101167015591986) (lf 10478164980977407000588)) (node (lf 1153027620231119008) (lf 864786790262095916) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990885) (lf 1004418175020449804) (lf 1990885) (lf 1990885)) (node (lf 1007711) (lf 5460866824533992112136) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11208302727) (lf 3244331) (lf 8559955859918876213260) (lf 11208302727)) (node (lf 100617059377319) (lf 92361929850904) (lf 8707773037675025088580) (lf 100617059377319)) (node (lf 8781650092566125297862) (lf 1080963973644025910) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930667) (lf 127550328922148) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301985295) (lf 3490139) (lf 107762072190996) (lf 5301985295)) (node (lf 11142328850567594819598) (lf 981902372551442456) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045589) (lf 16107044960) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880275) (lf 860288695843356722) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525670533) (lf 927831143100301328) (lf 1062950674377408548) (lf 117108525670533)) (node (lf 66524279021593) (lf 11274649640) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725987057755) (lf 1004410478170505224) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854497302812360888) (lf 1062958376529264710) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14832345237) (lf 1335392) (lf 134152767569976) (lf 14832345237)) (node (lf 1026937276495052932) (lf 1135012667535654956) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258181) (lf 860280997248581652) (lf 7047258181) (lf 7047258181)) (node (lf 1958079) (lf 7453151213295266594824) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 7674593206973476683784) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 9663873040) (lf 129756331606096) (lf 1237135)) (node (lf 129207314800843) (lf 1117024657037197356) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040927463) (lf 936853735786283028) (lf 16040927463) (lf 16040927463))) (node (node (lf 79174032212100) (lf 3391803) (lf 101164465455116) (lf 79174032212100)) (node (lf 57728185999397) (lf 138546786959384) (lf 57728185999397) (lf 57728185999397)) (node (lf 131955422773392) (lf 9150666026733141884986) (lf 131955422773392) (lf 131955422773392)) (node (lf 7449731119) (lf 1044926379995160614) (lf 7449731119) (lf 7449731119))) (node (node (lf 79724190736521) (lf 3309929) (lf 8560181044298291658772) (lf 79724190736521)) (node (lf 133603213598867) (lf 10469343260) (lf 133603213598867) (lf 133603213598867)) (node (lf 7986667591) (lf 981902372954128470) (lf 7986667591) (lf 7986667591)) (node (lf 139104933028069) (lf 909828286174543928) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1677893641) (lf 837759151358033948) (lf 8707628905994274553894) (lf 1677893641)) (node (lf 12550824091) (lf 105564391079976) (lf 12550824091) (lf 12550824091)) (node (lf 139103053717661) (lf 1099000913752653832) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846119099) (lf 945870283775557712) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1409359877) (lf 3457297) (lf 115457848393736) (lf 1409359877)) (node (lf 10805813393) (lf 9150449830861283524624) (lf 7674755359649806499890) (lf 10805813393)) (node (lf 7315628107) (lf 11677728814) (lf 7315628107) (lf 7315628107)) (node (lf 136905372803303) (lf 122606686879780) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476885643) (lf 3342661) (lf 7453367388276404027404) (lf 11476885643)) (node (lf 32438613270539) (lf 864793387331960856) (lf 32438613270539) (lf 32438613270539)) (node (lf 133604958691475) (lf 981890278326222912) (lf 133604958691475) (lf 133604958691475)) (node (lf 13577380161132323242064) (lf 14966784056) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3422724115) (lf 3449251) (lf 936839987327189028) (lf 3422724115)) (node (lf 31339772698647) (lf 8855301932278463594524) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120885273) (lf 122604673818632) (lf 8120885273) (lf 8120885273)) (node (lf 16712130803) (lf 1004411581708681284) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627475) (lf 1597484) (lf 107763548586026) (lf 12550627475)) (node (lf 516151) (lf 7896161319033439420456) (lf 516151) (lf 516151)) (node (lf 8657838173) (lf 882782499154460684) (lf 8657838173) (lf 8657838173)) (node (lf 17249050861) (lf 1098993770618060882) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1105927) (lf 3473695) (lf 8560181037701221892104) (lf 1105927)) (node (lf 10773348921001831055364) (lf 783712100156669976) (lf 7453367412465659838520) (lf 10773348921001831055364)) (node (lf 44535523139655) (lf 8855301946572114755638) (lf 44535523139655) (lf 44535523139655)) (node (lf 7181262891) (lf 122608834625572) (lf 7181262891) (lf 7181262891))) (node (node (lf 702640716170477700) (lf 3195219) (lf 828743699055018004) (lf 702640716170477700)) (node (lf 59926403964941) (lf 16107044888) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995624981) (lf 131955623329876) (lf 51132995624981) (lf 51132995624981)) (node (lf 1990771) (lf 14765514844) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 102265520676922) (lf 15570108452) (lf 1220629)) (node (lf 9076653869361651826838) (lf 963856088607408156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139091) (lf 860280996443275272) (lf 138003542139091) (lf 138003542139091)) (node (lf 8121131065) (lf 909835982755938374) (lf 8121131065) (lf 8121131065))) (node (node (lf 121506572230805) (lf 1080966176089964602) (lf 115460666966066) (lf 121506572230805)) (node (lf 680003) (lf 954863182198259756) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1044912086343737356) (lf 1990887) (lf 1990887)) (node (lf 2105595) (lf 7305541231908302716936) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208417415) (lf 3440941) (lf 9395535884) (lf 11208417415)) (node (lf 127005875314855) (lf 11274616856) (lf 9003056050843736145988) (lf 127005875314855)) (node (lf 8781650092016033906830) (lf 9298239977124063477814) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389533805) (lf 134153237332004) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892722831) (lf 3318163) (lf 115458653700116) (lf 13892722831)) (node (lf 855780147877691534) (lf 1135024762163740696) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510330785941) (lf 138554572243056) (lf 121510330785941) (lf 121510330785941)) (node (lf 16309182643) (lf 1004411580500721714) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 1080953530431176720) (lf 1098986069003108388) (lf 1237015)) (node (lf 12416639145) (lf 1080956277062205480) (lf 12416639145) (lf 12416639145)) (node (lf 6241869853) (lf 909832137216704520) (lf 6241869853) (lf 6241869853)) (node (lf 1153058410180968632) (lf 1099000917913403462) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 270351) (lf 16644333688) (lf 120959433146436) (lf 270351)) (node (lf 12027736546106338197510) (lf 14630469676) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315693605) (lf 14966489108) (lf 7315693605) (lf 7315693605)) (node (lf 8658067569) (lf 9002677715489687502856) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 6567806576947399835656) (lf 1335429)) (node (lf 8191210140627507527822) (lf 85771570872336) (lf 134154512400466) (lf 8191210140627507527822)) (node (lf 1053962173398212802) (lf 819750796135940142) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911047) (lf 945837291984273428) (lf 16040911047) (lf 16040911047))) (node (node (lf 92368641532036) (lf 3350935) (lf 114358605185036) (lf 92368641532036)) (node (lf 128105521160359) (lf 95663954444312) (lf 128105521160359) (lf 128105521160359)) (node (lf 63227757764691) (lf 119859653066816) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175194287) (lf 11409285162) (lf 16175194287) (lf 16175194287))) (node (node (lf 114908697043081) (lf 3408241) (lf 8707773011286746021908) (lf 114908697043081)) (node (lf 16443187379) (lf 783712103512260636) (lf 16443187379) (lf 16443187379)) (node (lf 135804116164759) (lf 1117010363385905238) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712114405) (lf 945857083193573432) (lf 16712114405) (lf 16712114405))) (node (node (lf 84626873552489231146975240) (lf 92369915838504) (lf 108862791794726) (lf 84626873552489231146975240)) (node (lf 1581243) (lf 9150449844055423057960) (lf 1581243) (lf 1581243)) (node (lf 138553297944732) (lf 105012755988492) (lf 138553297944732) (lf 138553297944732)) (node (lf 14020102025499227619436) (lf 1044949469739343952) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 2483134469) (lf 3178773) (lf 134149546344456) (lf 2483134469)) (node (lf 303139) (lf 9664462864) (lf 9002920932959310135346) (lf 303139)) (node (lf 7315529797) (lf 927837187193028654) (lf 7315529797) (lf 7315529797)) (node (lf 132506789388457) (lf 778276) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1155085) (lf 3293511) (lf 8707745985290935238668) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 1116994970222805016) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 133605361344659) (lf 1135012667535917120) (lf 133605361344659) (lf 133605361344659)) (node (lf 132507192107217) (lf 13289119814) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5570453523) (lf 3375485) (lf 801734195516096548) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 116558702215196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967193) (lf 860264503768612872) (lf 8120967193) (lf 8120967193)) (node (lf 16577880279) (lf 1004417079266902084) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698373275) (lf 13087014956) (lf 120957688315946) (lf 14698373275)) (node (lf 1564855) (lf 963862685677174824) (lf 1564855) (lf 1564855)) (node (lf 942181) (lf 1004411577950584844) (lf 942181) (lf 942181)) (node (lf 16980549853) (lf 1062970465587028060) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 4764803079) (lf 3195173) (lf 8560226073697495678984) (lf 4764803079)) (node (lf 56628003282983) (lf 10469212184) (lf 7674755362948341383224) (lf 56628003282983)) (node (lf 100949364644900102929465358) (lf 117659958689846) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 114355585286180) (lf 15906726059) (lf 15906726059))) (node (node (lf 85771571798148) (lf 3342675) (lf 1044916484390027284) (lf 85771571798148)) (node (lf 1351139264859291660) (lf 113256140750872) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 6241820741) (lf 14362083414) (lf 6241820741) (lf 6241820741)) (node (lf 7852679219) (lf 15570108511) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981046451145187346) (lf 89619861536784) (lf 909824986230177828) (lf 10182981046451145187346)) (node (lf 35737953558553) (lf 9298140883638609985564) (lf 35737953558553) (lf 35737953558553)) (node (lf 120410684874907) (lf 860285394489851912) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554793) (lf 945864786217418822) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88521223348365) (lf 105564055797824) (lf 107764488110136) (lf 88521223348365)) (node (lf 1728707) (lf 12482723884) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 1062926485121916940) (lf 1925315) (lf 1925315)) (node (lf 2105535) (lf 8707493781512778776584) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1122313) (lf 3506479) (lf 936825693676011532) (lf 1122313)) (node (lf 8486322024707362447522) (lf 1080956277062172696) (lf 9003056051943247773766) (lf 8486322024707362447522)) (node (lf 5436465169) (lf 113262180548666) (lf 5436465169) (lf 5436465169)) (node (lf 139104396091627) (lf 14966636582) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892706439) (lf 3490145) (lf 134150351650836) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 1135026961187029016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206597) (lf 9150548944137946316878) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727597867093) (lf 1004418177570586674) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838659591) (lf 13086588952) (lf 1098989367538040868) (lf 5838659591)) (node (lf 12953526441) (lf 783718700582027304) (lf 12953526441) (lf 12953526441)) (node (lf 53332555767837) (lf 945860934235734024) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615675) (lf 945866985240674378) (lf 8389615675) (lf 8389615675))) (node (node (lf 188431) (lf 113260637192270) (lf 114362497499206) (lf 188431)) (node (lf 118211393151111) (lf 16912449580) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906709733) (lf 860288693830090772) (lf 15906709733) (lf 15906709733)) (node (lf 8658034785) (lf 801715503818375176) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1335431) (lf 3457287) (lf 8560054936911655288840) (lf 1335431)) (node (lf 4362346525) (lf 7822176171160722800656) (lf 129757942218856) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 9297996778346138517550) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15503777959) (lf 1004423673115541524) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885902347) (lf 3473729) (lf 129751768203276) (lf 2885902347)) (node (lf 127555698237606) (lf 837769590141796376) (lf 127555698237606) (lf 127555698237606)) (node (lf 102158438002440724053245970) (lf 138551351017536) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040911023) (lf 909832139498405930) (lf 16040911023) (lf 16040911023))) (node (node (lf 7674566190327676371080) (lf 3539313) (lf 9002947938064399990804) (lf 7674566190327676371080)) (node (lf 1515669) (lf 9297978754052024352796) (lf 1515669) (lf 1515669)) (node (lf 1108007568553951382) (lf 1080983764853325914) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549845) (lf 1044940129259290680) (lf 16980549845) (lf 16980549845))) (node (node (lf 6107144219) (lf 92369916264488) (lf 129753513033766) (lf 6107144219)) (node (lf 2072763) (lf 117659019165736) (lf 2072763) (lf 2072763)) (node (lf 794719) (lf 860280996711710732) (lf 794719) (lf 794719)) (node (lf 14020102025498824900700) (lf 990907379560972370) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 4630814725) (lf 3326229) (lf 8707664918298619166728) (lf 4630814725)) (node (lf 1368227) (lf 9150539902853831098384) (lf 9002947954557074407474) (lf 1368227)) (node (lf 7315529741) (lf 9298276001523035996206) (lf 7315529741) (lf 7315529741)) (node (lf 9150666052579048063144) (lf 105015708942372) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 24740957921293) (lf 3260747) (lf 8707773006888699510796) (lf 24740957921293)) (node (lf 129205167022219) (lf 105559559241752) (lf 129205167022219) (lf 129205167022219)) (node (lf 8929206032956583854226) (lf 117661569302606) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 141303419347153) (lf 13556768842) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12013707411) (lf 3539325) (lf 11945787428) (lf 12013707411)) (node (lf 135802102669479) (lf 131951865233436) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549304248285167640) (lf 860268901815189512) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16577650871) (lf 1004423676336767044) (lf 16577650871) (lf 16577650871))) (node (node (lf 10477894764999764770828) (lf 864791194952532022) (lf 6789203553321033809962) (lf 10477894764999764770828)) (node (lf 1441222253865320504) (lf 1080956277062631464) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 942115) (lf 936825694683004940) (lf 942115) (lf 942115)) (node (lf 1056879) (lf 1062977062656868447) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4765048839) (lf 3162407) (lf 9003056017858387312648) (lf 4765048839)) (node (lf 56628003266567) (lf 85768349646872) (lf 8707908139066776682552) (lf 56628003266567)) (node (lf 131405666967751) (lf 954863183003811894) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846250155) (lf 120959097602084) (lf 16846250155) (lf 16846250155))) (node (node (lf 3154239499) (lf 3293529) (lf 93468420816916) (lf 3154239499)) (node (lf 61026049810471) (lf 116554675683352) (lf 61026049810471) (lf 61026049810471)) (node (lf 5704818709) (lf 14630518874) (lf 5704818709) (lf 5704818709)) (node (lf 16577896691) (lf 15839518828) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312403) (lf 819744752043212816) (lf 1044932977064558628) (lf 10537312403)) (node (lf 66524279136281) (lf 9298239962830412316700) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029609626) (lf 828737104602660872) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283577) (lf 990900776048754758) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506840682637) (lf 14227767331) (lf 115461069619256) (lf 121506840682637)) (node (lf 125358554259650) (lf 954868679756480556) (lf 125358554259650) (lf 125358554259650)) (node (lf 8929278100447367282850) (lf 105013292859412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023663) (lf 81372987424776) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9739988966106397196292) (lf 3309875) (lf 6272640659568023879692) (lf 9739988966106397196292)) (node (lf 1384489) (lf 102258474057752) (lf 8707854109065387671632) (lf 1384489)) (node (lf 7584096337) (lf 136351925076026) (lf 7584096337) (lf 7584096337)) (node (lf 131957302051044) (lf 1004410480183771174) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 9346855575561) (lf 3195235) (lf 7748434233061047418900) (lf 9346855575561)) (node (lf 11289668611578869858322) (lf 1117024657037197336) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1098999269653364932) (lf 963886874932985940) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13724936101522781798484) (lf 1062954527366152242) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282159239) (lf 1335320) (lf 1044956066809085988) (lf 12282159239)) (node (lf 1116998273120780456) (lf 7822239234749645635624) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8389369941) (lf 990866691188293640) (lf 8389369941) (lf 8389369941)) (node (lf 16980599027) (lf 990902975072010314) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319063) (lf 117660831187030) (lf 114362765934666) (lf 1319063)) (node (lf 1035941177349128326) (lf 1135023662652096556) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676933) (lf 882786897200971796) (lf 15906676933) (lf 15906676933)) (node (lf 8657838145) (lf 936823494652755976) (lf 8657838145) (lf 8657838145)))))) (node (node (node (node (node (lf 155655) (lf 17248952513) (lf 6272640657369000624136) (lf 155655)) (node (lf 1269903) (lf 1135043456478969976) (lf 115462680232016) (lf 1269903)) (node (lf 7181295691) (lf 131948912312364) (lf 7181295691) (lf 7181295691)) (node (lf 7047274567) (lf 909832138022010900) (lf 7047274567) (lf 7047274567))) (node (node (lf 92918464454791) (lf 3211577) (lf 8707628891700623392780) (lf 92918464454791)) (node (lf 57728185999399) (lf 6442811416) (lf 57728185999399) (lf 57728185999399)) (node (lf 132505178595473) (lf 8855419042361449857082) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584211023) (lf 1004418176765280294) (lf 7584211023) (lf 7584211023))) (node (node (lf 10035389081661512728588) (lf 3178857) (lf 8707691946493453205524) (lf 10035389081661512728588)) (node (lf 12282388627) (lf 756690505747988508) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653250196) (lf 9150666041026793046100) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664576213) (lf 891813887665029176) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31338296188949) (lf 138549404860440) (lf 6567806593440074252326) (lf 31338296188949)) (node (lf 11585104751532957909018) (lf 837761896110571560) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103053766869) (lf 1062924286098661384) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846315707) (lf 1062972121162809418) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 108860778528776) (lf 7158066364012550996100)) (node (lf 4362346513) (lf 9150404794865009737744) (lf 8117459203021131530290) (lf 4362346513)) (node (lf 6241738821) (lf 116559910174766) (lf 6241738821) (lf 6241738821)) (node (lf 108807751488355205487820840) (lf 1062972117538930708) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624254603) (lf 3195205) (lf 7674674273965792755724) (lf 13624254603)) (node (lf 1400875) (lf 100062001020952) (lf 1400875) (lf 1400875)) (node (lf 118211795902611) (lf 9150539929242110165056) (lf 118211795902611) (lf 118211795902611)) (node (lf 62129722695761) (lf 12819251250) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1204243) (lf 3342709) (lf 765703198936973348) (lf 1204243)) (node (lf 1499191) (lf 105563585773596) (lf 1499191) (lf 1499191)) (node (lf 5839167513) (lf 1135039055815114848) (lf 5839167513) (lf 5839167513)) (node (lf 8121147447) (lf 1098983324787834936) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361547) (lf 102265520603180) (lf 8560235097389424853030) (lf 10537361547)) (node (lf 138551351525532) (lf 138549740404776) (lf 138551351525532) (lf 138551351525532)) (node (lf 1827031) (lf 860285394758287372) (lf 1827031) (lf 1827031)) (node (lf 141304224719085) (lf 1062964973599031378) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221601413) (lf 3522845) (lf 9002839845076273135624) (lf 13221601413)) (node (lf 10773096719422698307588) (lf 9150666003643397701648) (lf 9003001997752602951730) (lf 10773096719422698307588)) (node (lf 12249124504285802479628) (lf 105565330604086) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1925227) (lf 122608700391460) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720907) (lf 3408207) (lf 9003056020057410568204) (lf 86321394720907)) (node (lf 8633913991695749628042) (lf 14362001432) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7852433491) (lf 117661971955796) (lf 7852433491) (lf 7852433491)) (node (lf 1153054011731837136) (lf 14094426194) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14161240211) (lf 3506559) (lf 13959299108) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 954848889352650780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 122604673597448) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658034805) (lf 1098986074036666436) (lf 8658034805) (lf 8658034805))) (node (node (lf 10478164982626875768844) (lf 864793393975787578) (lf 107764085456946) (lf 10478164982626875768844)) (node (lf 565315) (lf 11677319212) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 990896930777956364) (lf 1876163) (lf 1876163)) (node (lf 974943) (lf 630578717038575624) (lf 974943) (lf 974943)))) (node (node (node (lf 13355786375) (lf 3309867) (lf 9002677717688710758412) (lf 13355786375)) (node (lf 96218610196615) (lf 819747494782369816) (lf 8117504248913009967172) (lf 96218610196615)) (node (lf 8191291231262545068174) (lf 1116992771199860790) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194667) (lf 129755190755364) (lf 7584194667) (lf 7584194667))) (node (node (lf 9731956875) (lf 3539291) (lf 108861583835156) (lf 9731956875)) (node (lf 96218744414351) (lf 117654187327512) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 16643981408) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 882803389875388466) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295474325) (lf 963859940119330832) (lf 909834881834975268) (lf 14295474325)) (node (lf 11511308765289750265880) (lf 954855485616783400) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332555816989) (lf 891817738707189768) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315284664) (lf 1062958370959122502) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14832345229) (lf 1597536) (lf 108864805060676) (lf 14832345229)) (node (lf 56630687883271) (lf 13825065004) (lf 56630687883271) (lf 56630687883271)) (node (lf 7047258149) (lf 765693306889125908) (lf 7047258149) (lf 7047258149)) (node (lf 9445859000902036996286) (lf 7674512142180183867400) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 8560036922513145774088) (lf 1106053)) (node (lf 1564823) (lf 963849490866044944) (lf 134154378182736) (lf 1564823)) (node (lf 120410416439435) (lf 1135043453861691436) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577798375) (lf 936830092729516052) (lf 16577798375) (lf 16577798375))) (node (node (lf 756683911430455428) (lf 3473723) (lf 107761535320076) (lf 756683911430455428)) (node (lf 57727112224777) (lf 819750793317302296) (lf 57727112224777) (lf 57727112224777)) (node (lf 131955422773392) (lf 113262583201856) (lf 131955422773392) (lf 131955422773392)) (node (lf 16175194347) (lf 1062972118746890278) (lf 16175194347) (lf 16175194347))) (node (node (lf 114908697059469) (lf 3342697) (lf 8707754996888236507156) (lf 114908697059469)) (node (lf 8929061901273685835922) (lf 85768349777948) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5839052823) (lf 9150566962934502342742) (lf 5839052823) (lf 5839052823)) (node (lf 139104933028053) (lf 936849883938816056) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3825410069) (lf 864780749122306076) (lf 97867675353126) (lf 3825410069)) (node (lf 12550758555) (lf 7822284270745919422504) (lf 12550758555) (lf 12550758555)) (node (lf 138553297944788) (lf 860268902083624972) (lf 138553297944788) (lf 138553297944788)) (node (lf 9298289549712696230074) (lf 945870277333106768) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 2483101701) (lf 3490065) (lf 120955406614536) (lf 2483101701)) (node (lf 12953329821) (lf 113259361976336) (lf 7748542335944778924082) (lf 12953329821)) (node (lf 6241738765) (lf 131953073193006) (lf 6241738765) (lf 6241738765)) (node (lf 132506789404841) (lf 105014769303588) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624369291) (lf 3162439) (lf 7674728317161321299980) (lf 13624369291)) (node (lf 58827831877675) (lf 12482723864) (lf 58827831877675) (lf 58827831877675)) (node (lf 133605361377491) (lf 9150566950839874437184) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161132323209296) (lf 13154902084) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5570207763) (lf 3473785) (lf 1044926379994693668) (lf 5570207763)) (node (lf 30239992635415) (lf 9150449837458353291292) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120967253) (lf 14965792804) (lf 8120967253) (lf 8120967253)) (node (lf 16712130791) (lf 909834883244310596) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111123) (lf 117658683621420) (lf 108863060230186) (lf 14698111123)) (node (lf 516143) (lf 954855486422417448) (lf 516143) (lf 516143)) (node (lf 6510321697) (lf 1004410478438940684) (lf 6510321697) (lf 6510321697)) (node (lf 17249050845) (lf 1099000918718709842) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 8707754990291166740488) (lf 1006706695)) (node (lf 10773348923200854310916) (lf 819740897712504856) (lf 7674728341350577111096) (lf 10773348923200854310916)) (node (lf 61028331806791) (lf 9150449851752004452406) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040960235) (lf 111063492804644) (lf 16040960235) (lf 16040960235))) (node (node (lf 79174300680324) (lf 3227987) (lf 891794094777729044) (lf 79174300680324)) (node (lf 59926403915789) (lf 16643981336) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135158341) (lf 136353669906516) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986913395) (lf 14764728412) (lf 7986913395) (lf 7986913395))) (node (node (lf 46731190542357) (lf 105564055560256) (lf 15838576676) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 9150548916650155622428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439131) (lf 12818907144) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658034793) (lf 1004413780866187334) (lf 8658034793) (lf 8658034793))) (node (node (lf 10537361549) (lf 1116994973108994106) (lf 127555295051826) (lf 10537361549)) (node (lf 1614019) (lf 100062001020972) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1044940126306500620) (lf 1892547) (lf 1892547)) (node (lf 2105591) (lf 7453115184498247565320) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355901063) (lf 3457325) (lf 828739301008506892) (lf 13355901063)) (node (lf 100617059360903) (lf 954855485616750616) (lf 9003074065242245660740) (lf 100617059360903)) (node (lf 1712209) (lf 105565599039546) (lf 1712209) (lf 1712209)) (node (lf 68727060930605) (lf 134155384815652) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222795) (lf 3375457) (lf 120956211920916) (lf 11745222795)) (node (lf 1071961176664260774) (lf 119853210615832) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470319301) (lf 138555109113976) (lf 134704470319301) (lf 134704470319301)) (node (lf 9224480056519836713138) (lf 909832140035276850) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691192343) (lf 1116982327450206224) (lf 1044943972181000228) (lf 3691192343)) (node (lf 16711622839) (lf 1116985074618040360) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605853) (lf 909801897895477256) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056315) (lf 936859785985917002) (lf 2056315) (lf 2056315))) (node (node (lf 778273) (lf 16644595832) (lf 127556503011396) (lf 778273)) (node (lf 12027736550504384708614) (lf 786476) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564549) (lf 801722101760671764) (lf 7852564549) (lf 7852564549)) (node (lf 8658067553) (lf 747672307484622856) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 6789167505832317108232) (lf 1597573)) (node (lf 1318945) (lf 9150287701274697891856) (lf 127558113624156) (lf 1318945)) (node (lf 981897982089117834) (lf 9150404811357684154414) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911015) (lf 1004418175557320724) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 3375425) (lf 115458116829196) (lf 2885787659)) (node (lf 128104447402121) (lf 1080959575597105176) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033618214931) (lf 12885688384) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040943823) (lf 801734198536060970) (lf 16040943823) (lf 16040943823))) (node (node (lf 114909770817677) (lf 3457393) (lf 9002920916466635718676) (lf 114909770817677)) (node (lf 1466517) (lf 9297942725255005323292) (lf 1466517) (lf 1466517)) (node (lf 135804116066455) (lf 1135024762163822678) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114389) (lf 1004418177973239864) (lf 16712114389) (lf 16712114389))) (node (node (lf 1269787) (lf 837761900606865448) (lf 111061815083046) (lf 1269787)) (node (lf 12953542813) (lf 9298023796645367906344) (lf 12953542813) (lf 12953542813)) (node (lf 1135028616763703452) (lf 76972189581324) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 14020102025499227619420) (lf 1062963868517261392) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 4630618117) (lf 3195157) (lf 7453286321284087955464) (lf 4630618117)) (node (lf 319523) (lf 131951059927056) (lf 7748569357542543196210) (lf 319523)) (node (lf 5436383245) (lf 1080959575597514798) (lf 5436383245) (lf 5436383245)) (node (lf 136904835899561) (lf 1826852) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 15944059559947) (lf 3342663) (lf 8560181039900245147660) (lf 15944059559947)) (node (lf 102816082649227) (lf 12885426200) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056162730178) (lf 9150666030031676768320) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 132507192074449) (lf 13288333382) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 82814444134824463330082835) (lf 3391869) (lf 828755793682972708) (lf 82814444134824463330082835)) (node (lf 93696104730988573316399126) (lf 117658213859356) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549304248956272724) (lf 630578720997998600) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16577880247) (lf 945863680263340100) (lf 16577880247) (lf 16577880247))) (node (node (lf 8043618171440365453450) (lf 138549404860460) (lf 127554758180906) (lf 8043618171440365453450)) (node (lf 1564847) (lf 8855401018067335692328) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 909832137485139980) (lf 876647) (lf 876647)) (node (lf 16980484317) (lf 1062972122370768988) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 2617368583) (lf 3260709) (lf 8560235080896750436360) (lf 2617368583)) (node (lf 30239321546759) (lf 954848888546885656) (lf 8707773031077955321912) (lf 30239321546759)) (node (lf 114912858300615) (lf 12214599734) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943819) (lf 115461539381284) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 3178841) (lf 1062930883167944724) (lf 1171471)) (node (lf 1351139264859242508) (lf 1080977167783411736) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 7852499029) (lf 131955757547606) (lf 7852499029) (lf 7852499029)) (node (lf 7986896979) (lf 15571083368) (lf 7986896979) (lf 7986896979))) (node (node (lf 10182981044251920580612) (lf 734172510832263184) (lf 936846584397053988) (lf 10182981044251920580612)) (node (lf 66524816023607) (lf 1080949679992864796) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675210) (lf 801715506838388744) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554745) (lf 945864779774967878) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10805813397) (lf 1116998271643877440) (lf 108863999754296) (lf 10805813397)) (node (lf 1613893) (lf 102261024309292) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 1062972117002059788) (lf 1925283) (lf 1925283)) (node (lf 2056439) (lf 9002641686692668473352) (lf 2056439) (lf 2056439)))) (node (node (node (lf 22541666164741) (lf 3162419) (lf 1044912086343516172) (lf 22541666164741)) (node (lf 8486285992611741450374) (lf 1116985074618007576) (lf 8117504252211544850506) (lf 8486285992611741450374)) (node (lf 62128917192783) (lf 119859250413626) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091621) (lf 1004400584578973734) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892968591) (lf 3514795) (lf 7305712375291212873748) (lf 13892968591)) (node (lf 1466419) (lf 131948912312344) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 1117005965339394126) (lf 121510330671253) (lf 121510330671253)) (node (lf 112434676557187077582389332) (lf 990896933328093234) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5838921751) (lf 100066497314840) (lf 1044949469739221028) (lf 5838921751)) (node (lf 16711688377) (lf 8855220874082240544808) (lf 16711688377) (lf 16711688377)) (node (lf 8389402717) (lf 945830694914506760) (lf 8389402717) (lf 8389402717)) (node (lf 8255332443) (lf 945866978798223434) (lf 8255332443) (lf 8255332443))) (node (node (lf 778255) (lf 1080977171206242382) (lf 120959567364166) (lf 778255)) (node (lf 127007486173319) (lf 963886874261880876) (lf 127007486173319) (lf 127007486173319)) (node (lf 16443580645) (lf 828743701672427540) (lf 16443580645) (lf 16443580645)) (node (lf 8658034753) (lf 828737101985251336) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1204363) (lf 3178761) (lf 8707628889501600137224) (lf 1204363)) (node (lf 6509830173) (lf 756683908678221840) (lf 134155988795496) (lf 6509830173)) (node (lf 5436432453) (lf 105564793733166) (lf 5436432453) (lf 5436432453)) (node (lf 1908841) (lf 1044940126843371540) (lf 1908841) (lf 1908841))) (node (node (lf 5033517067) (lf 3506497) (lf 134149814779916) (lf 5033517067)) (node (lf 127554691580040) (lf 864791188308672536) (lf 127554691580040) (lf 127554691580040)) (node (lf 102158438020455122562727954) (lf 7896161332227578953792) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040714415) (lf 1044940128319766570) (lf 16040714415) (lf 16040714415))) (node (node (lf 936828446616682632) (lf 3178869) (lf 8707854076080038838292) (lf 936828446616682632)) (node (lf 2007225) (lf 102265050841116) (lf 2007225) (lf 2007225)) (node (lf 1108007568553853078) (lf 1117012562409160794) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443547861) (lf 1044936275599810616) (lf 16443547861) (lf 16443547861))) (node (node (lf 3959644179) (lf 1080956280485314600) (lf 8560118003799113007142) (lf 3959644179)) (node (lf 1581213) (lf 119858042454056) (lf 1581213) (lf 1581213)) (node (lf 778331) (lf 765688908842614796) (lf 778331) (lf 778331)) (node (lf 139105067245805) (lf 990907373118521426) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 9463472261) (lf 3490073) (lf 9002812823478508863496) (lf 9463472261)) (node (lf 1400995) (lf 963849491537641488) (lf 8117513246216660074546) (lf 1400995)) (node (lf 7315628101) (lf 7084387493895012302902) (lf 7315628101) (lf 7315628101)) (node (lf 1080992019110461608) (lf 101161445556260) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1946296333) (lf 3342667) (lf 8117504218126684389388) (lf 1946296333)) (node (lf 837765199679471754) (lf 1080969471201902616) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929206034056095482002) (lf 13825212494) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303419314385) (lf 14966931530) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14161191059) (lf 3359103) (lf 12348489764) (lf 14161191059)) (node (lf 135802102669463) (lf 136349911810076) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 666607518017028104) (lf 1794139) (lf 1794139)) (node (lf 9150697582724241866934) (lf 1044942878508122180) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127537679366701088780) (lf 927841589735833654) (lf 8117369126630537445418) (lf 85837127537679366701088780)) (node (lf 11806492703664705568800) (lf 1134999473396383784) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 106994141370981130044981282) (lf 1004417075508805644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056863) (lf 1099005865245966440) (lf 1056863) (lf 1056863)))) (node (node (node (lf 79187223900077411688054791) (lf 3211559) (lf 9003074032256896827400) (lf 79187223900077411688054791)) (node (lf 56628540137479) (lf 1080949679992307736) (lf 9003074058645175894072) (lf 56628540137479)) (node (lf 131405532717255) (lf 8855392018564662329398) (lf 131405532717255) (lf 131405532717255)) (node (lf 15772246187) (lf 120952655151140) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301723147) (lf 3342681) (lf 6567806583544469602324) (lf 5301723147)) (node (lf 11142112669538808283150) (lf 1080980466318344216) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7852433429) (lf 131956025983066) (lf 7852433429) (lf 7852433429)) (node (lf 16846332147) (lf 16376127604) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108525670547) (lf 837759150552727568) (lf 1098976173398310948) (lf 117108525670547)) (node (lf 35737953443865) (lf 9298275991627431346204) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956382669815962) (lf 1004403881100640264) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238713) (lf 1004423676470984774) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14832378013) (lf 14228414548) (lf 120958627840056) (lf 14832378013)) (node (lf 116561454579844) (lf 105559559241772) (lf 116561454579844) (lf 116561454579844)) (node (lf 1876069) (lf 81370236092436) (lf 1876069) (lf 1876069)) (node (lf 2023647) (lf 6567707497755597504520) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9740061023700435124228) (lf 3326259) (lf 91268860657676) (lf 9740061023700435124228)) (node (lf 31338833174565) (lf 105557411594264) (lf 9003056057440805912656) (lf 31338833174565)) (node (lf 6510223377) (lf 7896161328929044070458) (lf 6510223377) (lf 6510223377)) (node (lf 138554573168874) (lf 1004411579695415334) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 18143082815497) (lf 3228003) (lf 8117369114535909539860) (lf 18143082815497)) (node (lf 11289920815357227327522) (lf 1135039055815114776) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 990909030104334484) (lf 8855401042256591503444) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13724936103172250566740) (lf 1062972119552196658) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14429642887) (lf 1597464) (lf 1062970465587003428) (lf 14429642887)) (node (lf 1531963) (lf 819747497601056808) (lf 1531963) (lf 1531963)) (node (lf 6241820701) (lf 1004423672310235144) (lf 6241820701) (lf 6241820701)) (node (lf 16980599019) (lf 1004423676739420234) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319055) (lf 1135026963804553306) (lf 120959835799626) (lf 1319055)) (node (lf 1035945575395639430) (lf 117654187327532) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 1004410478975811604) (lf 16443547845) (lf 16443547845)) (node (lf 17249050873) (lf 990866690986508296) (lf 17249050873) (lf 17249050873)))))))
set_option maxRecDepth 524288 in
private def p38354 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf449d2539787aa4e5a9c1c23f27054b762d392dca5db0ed497653c5808e4ac2365c23d0d954f0e02492b2a7831a5436453bf824601a413b53bd855244ca178c27304f2185c17853bb85da03cc075808a9097212c0fc53b980760f62496d36907b122164968884a76f01a410a52c9a5920c029dac6950d854ece37d93b187b222ac49253af825a2aaa9d6c83b12494eae034938f04ed4ea62fe83e4a74f19d433b85dc85d71f9c1758214a74b01c430e8400a71f03cc077802687b30f1c1ec5109898e137c26d910896f74e949c78a6d06aa2dea9c7c35f271d4e9655b8c4706b22e3225dc3d509754e8e1db80eb259d4e8610e819b03814e7e2fa8640908f228c42343e380860f8a90ac6130c812de6299852f0a4a2b9a54fc6910d1e1772495c92d12550d6e1ad8a9f14d60d5c5334a9f86c60d745bc435b86ca0d6c1b08a9e989f184c31e4b958f9e1f5c3dc4aab878e00ec0ab936907b112ee37684ba94ef2aac53b4b83a3e643d426892148977052425d4ac187a6197c2ee4aab95560d7c1aa8b8295572e541ac8c4e94ef2aac53b835315814e7609f84bca7374e549ccc06504f14e5e2d285a7096d4e5630d86170fcd0c0611d8300a7270f5409f84baa633200498c539187aa12ea9c7caa106a62ada9c6c60700aa18ac040938b921a20964768824a7130d349c3c17d01214e1611e861304e94e0e32f80b105890bce1db82f2a7031794315537f85de4df634e86990bb914f6285853ca6f708e404b82b2a6ef14b42958ce6a6eb4dd49bb90b1085243129bbd37526ee109c85a53798bca0f629bbc42d26eb42f485d843f2159498e21d8437084a498a9b9d023020242329b8d0e3031a408a9b7c7d70f9a1daa455c8ed11554db6097803909a64b7c9b5d2d902ad20ee476883aa6d322b441ec895107949e630e9278a6cf17d43099338a6cb24dc49c8914a6c703ac09043c18fde0ea411583c0a6c31a2433786aca6bf1fc41df535d8bda192c11c809725de0ac44318852a6b721dc41a5359a6721ffc3f353578eb21d843f34c0b831a137c0ab4877926221da092c6710cda302a08fc12503fe047a9aac0ed023949be9aa85f10bda49ba9aad16b0bd245b29a9d1410502464a9a8c5dd0e0219e29a7c149097d0cce1d68332a69b2084453528787524a1a9a5c33924f14d26291852b15c54d1e0538416a68b06ac0d38416a65f169c3418027034a0852990c3a90ff24c849979343912e21c64a08870a6830804108811ca67f063499ed0c90502436a0dfc59d0b6206fc99dc8f1108724e442153398efe1df42ee5331846203ac09140d5a28e4664140902a81a3034400880d484ef08f413b52a3814e106293cc23d254549a6906842923f90f161d8880506e20f12860d0c124d24cc493050c1a4f210ac21490c0a4f349e422190b8a66f0ec41e253358bee1d7c31e5333833a1522998c431085242ba997c68904a60b92234c5a901ee11a2996c0a708354cae3c284a90ab54ca6994926908824302994c43f088a42ba93ed0bf24fa110c93353278bea194c33e53258b3a08ac94385b12647227c47ac8f711e94c861d68353250d4c7e02292cb004d4c763bd81a3070d4c6e1d9878b26331a3c3f353178b4a0ecc3c687e687c301241f0531581d608c408d531389ce04b40ac424d8bce0932988c60b00ba0fba987c07f261b2154410c93310414c2e34a86c6a613045406645978372165a983c23510a609323b6c49309f91da63b687cf0ed14c160f380d2a60720043dc5301846a093297fc28f04954bf640688a4a5f71edc33f52f98b8e17041fe52f78f26139437e52ef846a00d497752f5819607240ea8214a5e70e3c10a52f18226032a977c2cf049d4bb639e818106954bae351848c917322e44988852a5d3008c00883e0a5cf006400892e5822a0232971c6b90d661f9a970c4d3025e056296fc5f1049d4b7639e81810a394b6e0ac92d990ae20e64888838a5af1d543ad87e6a5ab011c1f052d38d261b1a968c1ff03fa0bcc3ee834ca59f1a5417952cd8f02156a04ac0a50195024e04a800f0125205e1e988168d97184c14a833b00da09e2362c6c50fa21b2a40bc65f01621062407c5e31042209440788171242243437d85b90c554b2e09d813904294b2643b8931123d4b1e1e785fd07c111a634f8468a58b0f3c22b83e10b861062961c3b705e14b062d4869f08d94afe2d48468916b23b445a48af926222e2406c80d115d4ace1e792b290c724c443152bd885a47b2468c907123e4ada409c81311a14aee30383eca57318ac484c80f12114ade31585b90ded21ee409887a9163203c458485f90be24cc43c52b59266217a959c5ff09f60f92958c3cf0bf20f82176c3b705d94abe1e783e090bb24c442e486592522192956c10b255723cc416c91910591a0e0bd817f004d19fe34185c30cfd4aa60be8179004d4a9e3c081ab0ab54a9636385f50d914a8e0388278a5430ea41e0529f810e0224013529d817a040a94dd081059e46e294cd06d229e0b348995297847a0b9c15f5295859e427a949c5310a5e148c5755291834e06ac20d5257a522495c221924ca52310c42159252849708d4125528f99ca11fc51b528d88fa11cc65f528b80d201b410a5289808e0f92830d289251600ac0179060a5174a247ec80351f894a26016803300723f1a943c22b077d) (ReplayFast.packedGroup 6 0x9aa33c82d1065231e47088c6a8cb426484784272125518e21591f0a8c31cd43f3545f880a517634684548dcf1b9c3f3545b8d1a0b8aa2cc62b28af242442a545582de0cd2a29c06701195146a288441085e47a2a28d1ed085647faa27c0d90d1220c2a26c7f125414f4e9e98106a897036408354498af6511e3f785b0a88b066ca21c7750711510632a82c0a8671a5407586c92866048aa1fc5ff07c950f63f89438a877201c3645439a54250de3cc9435920a2262a19c297259d50c61548388a85f011c1ef54178ff6505aa16c2ed05e61a64162542b90b622b22a4c77b080a1522a14c78d0abd509e2af855d09461662a12c48327dd508e06c941ea8430114066541fa5424fdc083541b8f0e506aa0ec0e90245506e0d6830d072550663449417a7f6505648e86aca8271e64423c847127942161679084a823068c3bd8388a81f0a04081540d80ca09daa05c2cb230950263f785770ce64dfe9bf85b0a80f184c13b54058bfa0f72a01c1ab0ab9500630e83fea7ff06742b787730a9125163ba89450d120aa49ecc91310e2222c9ec82e2a7fb053c0e046b18fba147a355c6b10f7a1aaa9fdc21d27f31fec95053f7905e227a9fac0eb25854fce3fe92a0a7e303ac9e853ef8ffa4a84991d3230b614fb648886aea7d7066c0e153e9a3da10dc84c53e7807e4f9605380d2a7c710d484753e183864cec2d853df8f0215729eec7bb25412476450891ca7b70d7c1dd483f907e227a9ecc1f107114f5e9af808ea7ab16c447a891aa7a7231441453d18d2a4b0a9e7c69f25854f3634682e4a21318443204b83a2122e0a9e5d02509b640d29d5c5f907b94e6e40988a8a713240c4085365a6ca1e629bfc799120a23c29bcc28922994db64558848a6cf206c4775361845e4cda956c22908fe030495685b0a6bf01840318214a6bb205442453518bea18f2999c1f911fd20c608386ad10622472994c69308d54c962f793b2a6331a4c3605313a28217bc8a8530792221ab297bc69505dd23e61c4889311f14bd64458386a5bf17bc98342eb876e0baa968c04525e94aee2fd9350a56f178c95b42f1847a0bc294ec3b5271149f61db937e981708f49cd41bf843e06fa468c5e311a129de11e93aa928f00b460549458fda4d824a1c5e925ed25061d49324927f4ca493e493984364a7249bc03126f124ce3bf931886b70d6c53b4931847a4d9a494c3a926bd248e11a936c92330b3c9ae49178b3e4cca47bc20125a123b61e492ba91cb00e496f424d846a0932451c03b26250bf611d82fc848f08d412342e3875e0b8a159c23905650ad611c82b4856308e4158440b8796102a2d8c59d0b610fa61e483e887df0f241f74335875a0cd2131c23704c5098611b826085cb0ebc17242df875e0b7a19bc3ad066d0b861d782e0849308d4124424f846a093a181c23b06050bfe11d82fe877f0ea41df43bd87520ef21ddc3a9077512761e6849c87d70f241f543ed87920fb21f8c3c907e112661e6849889430f34250449b879a126a2a4c59f0a9111562d18454903b228c40e48a191462282449c8a3112520c6451883083f323dc0fc484591ee2112461c8f71185225647b88e4905f23dc417483f91ee20fa006c8950019216e44a885a904f2254413487f912a21fa40ac8ed102923ae47688ea91bb23b446e48d391da234a40cc9191031244648c891690e72464439486f923221ba09bc939026d241649c893691c324e447048c192722302446c939111921ae49c886a91fb250447e481b9282206a462c9411189222e4a0888a9103250444049039222248a46dc91111b522264888888917724a445d48d992662362464c9331191221e4998886909f24c4427480b9262202a465c93111951f2e4a287ca9203250c3e548ff928e1f2a47ec93f0f9516fe48085be91f723fc2df485191fa16fa427c8fb0b7d213648285be9093240c2df41f9909e07e2419c84d03f1207642881f8903721240fc4137906604da02fc81b00bd206640e805e801b20640064815902a0032408c8110019202e405800ca793012427b83e4870b0eac1c2438787560e1a1c4c3ab0711151e2cf8546893f0f3424f53a9879e4ea21f1c3cf07c54b362d292cca73308f49cc5289879e4a22560c23f15814e761ea939ca69718749a552878ffa4a1a9e3c23126c54d161e99344a68f0f4c9a3534f8dda4d3a996c3d326594bbe2f692eea5f3019c97c531d87564c72951c3d325454c461e4931087c30f3c1f052d5879e4b52995c5a526554b3e1db92cea54f162c95342ef876e0bba17ac3b705e911b62d4846c857f08fc15f42c3847e0b0a160c23f0581155e2d2855687bf0f3c1ef43e5879e0f921eec3cf07b910761e9841c882f0f4c20b441587a61052233c5a908cd11962d4846488d716a42354349876a0d221a6c3b506990d3e1da834e896f0f5425b439387660e4a13cc23d04f109d611e827484f708f413d42c5847e0b1294bc0a9252d12fe1ea84be89730f5425c4273847a09ca1ffc3d107fd14862d385208a3f169c28f451d8b4e14721a3c3b5068d0d2e1da834a861f090418742c7847e0b1a200c3d108010ff61e883fc87f30f441fc43fb87a20fea20cc3d30831106e1e9841a897b0f5425e45198b4e146228dc5a70a35157e2d2855e8ab716942ad45598b4a15622aec5a50ab94a461e99290a74b)) (q (ReplayFast.packedGroup 6 0x23e405294d09a3752c41cf8d1aa96323e405283a104621fa43fc87f5266e0ddca688d2a9a3708c407588f9014a542c17482a7047e02d41d083b129ee0f141b594b1266e1f3c3e98395058a175498f950d007e011c998846f2a1e4bb429a852b1a35543e11282f706320d0410a81972a1e16c429a85310ac2141c685550f91de23c44458843070a2c942bc81c2aa1b4aa401383070695542e1ca942caa0b1a0c28f54f797b223e405280eb072a50b4a79c2c50b9609e400780d2a63f029411f931ea9b3029406954d78b8618eaa45c72706ba1d4a98ad045031a441a602d505024a301a5ecc23106ea4cdc40288f9014a201c07587d105e609a41ca82c50b862f6431d82a497b323e4052823106ea0e5416285d501d64cdc3e882f304ce09a41cf88050fa61f343e783b1054e08fc05a8115007e4a7ca48814707fa53dca458bef262a2f645888b4f1809522e1188375266e1f3407587d105e6099c47c839507621f4c05282c50baa08fc94f814704d20454a4883fd073e201c40287cf0fd202d41d0948b29ae52d4a69548b854e4c5463c8ce90eea2cec0cd94451122222c422893529e61e640e1866f04322bda9e3c47716794c5629a85290a322b1a5a7c21f291523e61d080eb04620ec49e3931508de53645a78375266e1fa43e687d10fa62014403839f072a0bcc14b88f929ae542c674853515a1542ea858b3b0a6a2952a85d50b18f214d4557550b854e1dd4a22888b126a542c2bd94f2aa171e643cb95030e96541aa79c5610ade33749c18089010e08fca7b855d07aa051c056929ea9af0a9ca798c8b1a4a34a45ac8775288a19bc445893529ad53cea858ab514c22bf45808775043e15eca79550b854e33bc59f8225289223bc445944518f923e6153846f2a1630245458c0f17b22c4411294490eea066c47c550b854e11bc5f7853514fb29f45258a8d2a13066c10f94490eea23e2a80c88b2889537e1ae925d82de1c9c19a4b4f8742537c4028807169e54041cf925caa0f426c167914caa074234167913ea4bb540c33f864324ba5414672921d0c462e82a82c1250ce6349a92ec67f150e301c5b58365024a188c92e55038cfe34945ac8c09024a031484e55018786537aa7fc52d0a6633f2a7ecacb29f74ddc66a54e7a9ce2b3aa7bd383047e157c05681af058a175401354f38cde4dfaa72c66f0f39538e0c08520a52b454494a9220a887346466c8535158d3466294852b159d051e0a3814304292d3e98a80eb29be1f4440388050f9a1f3c3f4823129b24f1c1d094e5073e0e541e1938301d60bcc03282a708de53cca7a94e329ee15845a7889111ea16c410f822514c2520c2948a58969f11bca7a94e3169e510ca418d18a88707ac10f8a512886298a68cd4fb1a322ba42948afca9f72c042948aec9a3316c447989110cda4dfc3e186ac969f53d4a7194830a6a14ac68c8b4f0c8a346aa7cc6710cda303aa7bc23f0aae15741ea84ab040a02b4013834b00820c6428354e38b2a538a5aac5770af2158c5aa54f580860242a76d4ed151a19b454454f3a70649e4a7754f189461462a77c46d091153961cf94e4a9db19cc3388afea9cb4c5411880eb29b25394a75c395270553a62988ccea9cf14bc56254e5a62a51dc1d094df0b32201ca71c67f26e953862bb85790ae22d22a6fc23101d64c54a6c9337072a0daca6f82f300ca4e642e582c5002202429bad45126e9537e07582e9285a537600880190121321e3ba8773190d536696182ed0fa21a7499b837506d64e62a69c0eb04625364a6992c329b70dd43e89336a9b30e84694839519161dd41cf8b590336302415380a5071253444458d25126a19bc3f694d7a93e1e62a68c0eb0462201c9679337072a0b142e585c30caa5342a69c3b129a6291411880eb25860bb43e89337073e0bc61b582f129ab003c00c80d2a9a70e7c07d80d0a9a34ed4a67c2950c8153361d981a9042951d6161869728e933e667c8d24a9971a7c07b846aa9930b247195411855250429f9c2a90ef6068c9f98389298f223444c54c5814a530e32a82c2a9831a2415482d510d221bc438889d05c607b49fc54bf88fa33aaa5ec471198552ee11593f2a9730aa416a886910de21c444e82e30f7a4a82517c47108fe28baa5bd4b5251a3492a5ac47d19f311c467c4a47a96a291423e8a46a96b11fc2408d24a96702f4836548b83361dec2b3930787124aaea4581c28c8b160c33687ed043e11f4a24930726fd190e32185c10c89041ea2492ab020d52c6079826f05e5519ea338106a95f00fc06554ad89461472a55c05304c552a625584fea9271a7ca4954a785da08341a754a58cba0b12a51c7730f315286a4581c0a93f15dc2c18b58a93b0104046549b82f20d1aa4cc17103f1525e0c0851ea6ff1fbc9bf5495a71e0bcaa49c0f705e552462349383279d523e2ae8207257d523642381c2a9172114448541383361dd4a0981c2a60f23cc3e19306a913011404a5487908e1e5aa42c90910a1520e25192dca79f03dc9e754818f861e62a3fc2510c3e0a8aa3ec047275151ee020935f004d51e61038122a8ef010c1ef54758cbe4afaa39c61907fd4fbe42181c2a7a708ac9f75269a4d247aa82ad3d308a9403682a8ffd05064032a38d2a1038651be422889ea8db50ac1ec41a7834a069c94f546b81924cbaa34c1a5034e) (q (ReplayFast.packedGroup 6 0x282a706c7170ec537960c680809b1f04b4a9542478982561c1d983b5076e003c008801300520124021804704e609ec13e85cb0b9a180c30982c7061e363c1238f611d36359c7008e491dd6179c164812d0496367642c883b031a055a123c3b3076e0b1c1238e1f1c1a34f46ee8de50bce0154164824b10a6216442a880d104a24241f6807f0c52112c07d92ea848f0ecc1da830f076e0b1c2608d9d1a8635346c08d550592179c096824710b2215c41d890302b206ec6bd84f51b16373e36a95509b3b0f241d983b5061e0edc16380551b9e106c6ce842f0132562411a805507920ecc1da830f1d3a203440583ef025e04b428484bf1de556263ea87e11cc6397427a87632b15373e26087d50fc256243b1958d1b9e398cac5d58b1cd956363ea87e10ec63bec780958b831a1d245674dcf846a04b46d8824d260217c47df4db190a62164405883b017605626c7c3b3076e0b1c6e78db11a6a36546c7805508320934225885328bb20344764f4b91a6216274ec81f10a601fc060945c9b3b381c7a58e9d1ada393c77783c904720b2404b8055025a562ca2e4d8f9b9e363c6d88da71b6e34d46ca8d9d079208ec0968055013e0934ac5c81510b14d0623782110fca561c23592af0086011c9a08a2f945e32fc23a8a34ab131f6c10484ef09ea156aac3c3b5076e561630e807104f5560eac187510e9a3efaac1cf1d0e923c9aac0c039031654aaabfc3b5076e105420b957d8b96006413d557b8ca64cb2abcc5f907c155de2fe83e0aaeb0234ab9c019019955c60c98080aacf00f42f99566aadf17e49e4556d88ae205aab5c379053955a602484f707bd559ea36824eaacb181c1f4556380920f7aab0c54b2659557e03383feaabb17fc1ee555b90b220ecaaa55598f6e079c1d355578bfe543aaaac18f02ad554e0f383b307621ed41d355518e92137c37d554f8e921beaaa6c791074d55262ff9548982330441ae8a90aa9713d41ee554989ea4a22aa3c6fb2a8b14b424e554387660ed4aa0c1490dda0c3aa9fc6530cf132de2fc950e989b32dc1ae8c4caa7b121c091553b87660edca974bd197c60d545e8553987660edca205537a75a055aa9ac1572a674eb437d55318cbe0b1aa97c0a5057d54b601c952b82ae4b6412655298c0e01541f755278072055ca92d2d92601548e3ea87e10ed554863039380aa3f18441ff551d8db604d424e551b8faa1f843b35519849e545e37d95159206215aa87c043255d542e2ff83e2aa031b5437d54f78bf20f8aa79c6e12739534e1da83b700ca09ca994c48726510eae1d5877511f922064408896a9631feca0fc227283d50aea15824a8dd708fc11e82ee8dcf1bac373545d8072091aa09c5ff25a94fde32a8678a55708142af4bd981ca51725e0c7cf0fba1b0a5c5c08116134c349804b01836a1e342ad4a7d8ffe1c3c3b348f981ce03a40134883a7ee0efa0ccc0bb0332070a395c19b0eea0e1a0bbc72b02ee0cd21bdc23106f62f02178c231076203ac47c888325860bb43e89337073e0dd41784a498af6070a441c883149208c468d94b107423012441c3a111f208c468d94b1149229f407580a52a1609446928d2715ee1fac5c5836b18ca537c441886b180e0a9c05a82d494fb03ac47c80a52a162f6453e8b090fda2c045c5ca490462346ca5880eb11f20294a858bd9047e02d499b87cf073e0e54a6982c50b96170c2ea92ab189e2e2c5838b870432160ca094b8b86ca5342584ca49074233a253eca49074229f457d4b01873e0e541b594f294fb292415388f9016a2a1c1cf839505aa2974558950110d129a61ca82c4949308c468d94b111f22f6405a83a11612292410f8a7d14f229d43f7857b0cda504c1ca8a6894fb08c468d8b09074229f4580866d0ce22a32580c2311a3652c458483a115fe19cc5444a7d949206e453e836b0462346ca5880eb11f20294a858bd9074253da524c2311a362c24a5880eb11f20294a858bd9074229241cf839514c2298c52f82c50c4619b42e18655189e4872524c2311a362c245ec839f149129f61188d1b161252c407588f9014a542c5ec82a7047e0e8499b87cf073e0e5416285cb0baa4aac998846f17162c0453e8a790cde29d2580cb8b11f208fc0528bd9046203aca8593370f9e0e5416285cb0baa4aac998846f1a3652c42e18c4f073e2c2415383a129a229f4580866f2a1e297a580cb0115fe188c818951385164532a87c21f289219bc477950115652e2e47c823f014a2f6411880eb2a164cdc3e78395058a172c2ea92ab1a3652c42e18c4f0caa543c5c594d0aa1f543c10f8231072a4cdc3f48d1b16122f6447c80b5074229e4534857b282554462f983d8aa1f23e40528bd9046203aca858395058a346ca5885c3189e19541cf8b0923c62e2c52452ab807e0194a8693989a370ddc5e0c805266d2c26a588bc10a6a346c11280eb11f20294a858bd9016a4aac1cf8395058a172c2e18655189e2c248f1914f243a0dac1479399206553de069867f001e00fc8a7827920660a3c309921ca55752c429a8d1b0cda19cc6064bc18a6a346c112823101d623e4052950b17b20a9c05a8351266e2014403839f072a0b142e18655189e2c245c5866d16b632342bd944503364aaa5c5d14f051a4872584c7ef16de2e2c5848bc10af619bca0954d1a0464784147913ea963) (ReplayFast.packedGroup 6 0x37d401e83d9115a216c980827d051e09d4a6985c10b96362c38e86809beb091c7398f470bf61c74505827d051e534c6b04a0b9ce6561c1238f290c0e282c42a89090c5235ee351867e94170ed41db9301005e358434080651f11243e73982471c6635ec505890f10b64c0401e80391e8e0c8c6fd4d7b876a0ec413e828d051e534c1be8d5a941739cc123958714163ca430386291ce6091c2038f470d461ecc2fd87210ba619e2505ce73048e38cc2039587007a4c0442c88ab07b235ec7b58a0b06463802505c5fb09a2138c7aa8f5b0dc2282a6bdce33007a4c0442c88ab07b2181c31484dd1ce6091c2038e330de6181c01e930110b222ac1ec882510a620347178d7b1a7a12543a88df49af735ec24a83211b1535ee35183b5076e35ec032827b1c93170471cc5cb0cf937761d983b5027a0c3a6bdcd8b1bba35ec21382a51c9d38be02a86670a4e0fba711c653254537762fd83b5076e0c843d887210b9a09d413d8065054936162fd8a0b8f621c824f5c4e7275d1bce01e89eb2601199e02a8080892b0a4ca6944079d5e12543798a0b1da6199c733803d080e3614a69829304fa3c84980874b13d721544849520880f00f430386d504760f1c02a828f1e0238e4406884f07b20fb427084cf0896101c7d98fa71f06152cabf46679da638cc36a83b3076a0edc333827d051e09cc13a94d31ec200642e5864b058e3532379c4950de6398c77d803d2a861a947d1827d13d51bce1e395870de639247758f65046a00f4aa186a51eaa09f436984cf2602214c42c88571156240c49b86fd1b0219a6334884e8de73a9caa186a504fa1bcc7338fa7007a27ae2678849a8da4c02379c6a504fa550c30383c707660ed41db86671cae1b4c26786f304f6172c2e6830f003e04f41638ddd1c5e00ec11c864b26da0f62379c3c707660ed41db804d0032006c032830f1a86174c49b82c7114a38bc11c89ea8d4b0ecc1da83b704e609d400d93408ccf00f411a8607078e4c0496f885910aa22ac48483d92a4218a43798667109d1256ac383b3076a0edc42490551d4e125400d8065061e173437182751e8e3dac6c58e6d1f8209f401886a5260112567538eaf07660ed41db827b0b9a0c3c09e827304fa550cac38e23092a39247aa8fbb1c01388e7338fa71c463eee01e824d09a251b224ac3b3076a0edc13d85cd061e007c30185cb04e609f471983c7046a00f4126885310b22154352880d1156242421483d90c523aec33384191f76213c225849507d141567df83191df5212676988491c663abcac3803d20aa36147b294d3052609f4790824d10aa24243a89520a0ab10a475d8ea520aa192c749505588523aec7b086cd0db60ed41db8fbb04fa09cc13a94d30032172c6ba841b0a9610fc6bd4fbb9d4a00f41da83b720aa35346ba82cb0496216445583d9087e110c2608d7b1f7634d282ac3b5076e019413d85cb1d8e10fc2218ecd2ac236827b0c429007a0f1c6c0823b10a22134458885b1c9e09f41264e4fab0e0ed41db827304ea534c02680190b96359c6b68d958832112c4764d81ab0e0ed41db86030c0e09ec0328d66909308ecac383b3076a0edc424827d051e09cc13a8e431c9239b4733804d0032172c2e68603078e0b1c717864b0852393c20c844b11da22c46ca88509093561c6c088491417561c75a48499416390c73384291c9e181c1e4823b1d4a38bc3258f6110921b346cac6db1b2a395a72ec3ef0a5a02026cac3b5076e10fc2218e5d1b2a13ac7ddc54b014e12f420d801b1f13172c13d4f618062181c02a88b5104a22ac1f780810a4e0f62352c031086a110c21486a49417181c02a802f1416093271cc02f1c711a96303805510a6216442a880d104a2424476808100fe18a411080db0d4a4152780c02f10a60932752c3b3076e3a7e32f80b1058d36061d983b71e8e3dac7368fc1007a36047528443085237647c480a72a6138e6acc88ac9b03181c02a82cb0496282e429885910aa2034412890907de0204296862a93d7181c1e48a0a848f39cc12385df0bf217fc2fe83b7076a170413a827b00ca0ecc2e180190b8a006c187804d001e27ac1ef4a0b901a213c476864d0c96112c20c8f8293d70ecc1db82c704fa561c4f58d8b1b0a359c6c08d431a9a355432583c90c0e1d2411a86d5290a18aa4f5d5870fc2083c28f84c107660edc163827d0fca1f547b089eb0d86282c3a48ede9c3f515c3144a0b9cc63efc7dd8e9f1df600bc16586d50496216442b88251206020437e852d0cda335a4f5c7d50fc21d8c26083b3076a33644f58c7d18b6142c71c8e631f463bec01784f11c3e06345054e3987920ecc1db82c70c0e18ac483880d11da112c20c8e391e023f0475282fb0c96213a71cc6070c56242c481959f1cae393c7338e3909e213a42168dcf1c31567e303959d8c56243c42d95889ec33d847248eeb1ed600bc36a959b8e921beca8a824cab33216c126559780260f92acac18d1b1d564e2e58418ab23003c95753418b9a0c3a123ce7326820f7412392aeab1f14d46864dcf8bc6373aac6c3ef093a562e40988b2a8b3179ca2c824cab1300bc1264d1f8a56347aa95c5f126014e369868080a5d71ff42b189409de714b429a8a3e94832904509852b14893a76986824a9d37178c3a4938c941704b404088231072055a504ca0906ae)))) (q (q (ReplayFast.packedGroup 6 0x416c82e90011fa610c41678d7510b223926bac50b0a32146c3ee820d1aea10645629113031a41426e9c4c9098e448a6bac8d3116a112c23683eb07d2106c00385b90a7e12826b6c73d29c5310e2e185c108ae0ff400c84189837007c0694c138a964e72157c03d2a21056675781591c660abc60985f31ae9304e2f9803d098251b2157cda11c663abc0ac82af063e141c1d983b12ab10abe2608ed92a7617cc01e946d1cce093a0acc1591d5d0ab62f886d526020c0443b885282b338cc0c381591b4109662148dd282b3056426a815909ba3864aa984db1c51095e10e947082b33c4c7538de904ae056476f4257825a17cc01e83c7048e08dc1d983b70daa51b447293011826095c12c825318360ab4157935c82b3056412383b3076210a46b68c1306520c7c79087b3074e079c2138f1898270ecc1da83b71886304c1548bcc9adb0ecc1d88efd0f660e9c0f384271ded05667aa85f3007a3bbc703812d1ec23e0c165824f10b220ec18f815902ae3c2c0dc818b086a35b47b781151e513d862f9803d048e0ecc1d887b3074e0c7c0dc8f651e153d567b08f551db13d960ac827f2a493d563d98f549eb704d47ad4f618596559a7adc6db093d3d562fd8f478ca61a02789d53b1d25384e2da83d89beb1fdc1df4ddd88ae029c2a5841681374ec437e4057846e026c02b800c9a6b16e41804187830e38ca282d54502ad061e0c385f30be20c647a342c7899255520c3ceaf058e34d40c38da11bd23b4c28287411bea3c4c7098ddc9e2713746b34df5aa86139c01e80d11d8e06e4369953325c135d601e8ddd2601141628284d109ce37d4424c01f0026033a282c03d2a8621246ee85052602216441d80d103724b840ad8f13031635d479fc03f011a3bee00c80ce8a0b377401e824704a20ecc1da85052602216441d815903723c9c18785cd0b8a3bec794c03f2ae93c9e009801f019937766ee82469c270c5476f4849876a0ec41be803d04fa2122700c3d91b834e6c24e46d1811a0a6a0c3c2c71bd2091c793827f01f63abc01e82c72602216442b883b104a240c7098dc1030e13742828247007a09fcaad93008a0b049c7004187aa86139c3688d75025e1b4c97081570df6061c28246d189ce045436886cd0df61d0479f46d189ce0ecc1da830f024e3ca436881569e7f045401f84e72a8609041d983b507620d6c0438f290da2055c093812f061e3e342ec841f004e029c7ba46d189ce061c3684f2989ce550c1d983b525c205647c68127086a10cc1878fa71f3a21062e985c50f6e1a02368c3b3076206e4282954d0dfd1416378954305ee0ecc1da83b106ba0d8c61f8c49033614142b081c31082222c1c3872b0da21bf26e0c247007a09fc98088591076550c6e0812f09a255526aac5f51aa93c9e1888eaa9e03214c42c8857119620ec481849d02ae14b437d4e1380a6062c03d42c79d5e0c4c123803d058e249c42d93011bbb09fc75542c786260c6c1638ddd1dbd2a3e1ab8363151d37763a68eaa858f550c18d8ddd007a091c163827f1091377676f84cf1d8d0b1e1898ddd0d9a0bdc1638e130df53bee14d86409c270c4caa182f7058e133c7894d35848e0a0c757803d1c260c6c189824d10aa242412386090c3e34d2772c74b0df5384e75795431dca384c262803d048e0a0c775d46d04993b96757803d048e0a0c126885911563ad626e83d89ce70b3c1254e5780aa395a736c6a70c51399e1658e929cbb01fc9c586289caf11341f64e4f8c0e18a26b0c12f02ad0b1e793831b1dc9091e73983b5076e091c1639385052e35847578e4f007a00c46a14e4f9c6617cc1da83b70c2609ec026938504fa0a5c9808859104a55c46a74e4383c2034a717cc4706ba326a700c12f1be937ee0c986669beb0ecc1da9543061e1b8c7d64d8b8bea1aec33e4d8180620f649a6807e9acf00f44244d61876a0edc9c282951d55355635d863a941702ec405490f904e0202379c35d06c62f22352c5cb0d01189e1d983b5076e1256160957d057d101e4128666858f091c16384070bce179472144079e7e17cc73142c79da639cc1238e33080e1f543f086a50e820b1c3b285fb0e2212545058495076a0edc01e93010de62154484862700ea243c30182a504e9189eac383b5076e36046b3862700ca1a8c13d8d4d8b9619e224ac27d051a0a3ca698d5a858f39cc12382c70e820ed41db849506f209d43018d4d121e0a3c18f8d8a921f00f44874d4d876e39cc1da837904ea170424a82471e8e3584388828f14150b1e3a087d5076a1f841db86f10eca12541bc82750c060b1c6b0828f2b390b1e01e82c7121f4c0442a890927011a9673982471c66101c4878df5078e00f4163930110a6216442a880d104a22ac48486a5126e130427384e11a9a35549c08dfb00aa39726fdce732b0e0c747004d55ab0e181c75a4d4dab0e0ed41db8d4d0c06181c13d8e011eb6003c00d81e502d535363788d35ab064e02352c4071c6600f4163930110aa24241da83b71b021a94032827b0b82172c31486a30cf91a96ac38d670e921bca163c03d078e08d41d983b5076e09f4147827304ea534c3528d81001e00642e085cb1aaa0b1c36a8d4d1a6a214c406884f0c9a393a69ac3b3076e0b1c6a6824f05921a0469a83a501a537d61238eae921f39cc1238e33080e0ed41db890f0982) (q (ReplayFast.packedGroup 6 0x3fac16486551fb502e67d38fd700be172c36984c10cd6010c01483cd017208ec05d8d471a863fec04c868b085e235440988cb1ffe20f443f800d123e055c180818f1b9e3fdc800825b0bd2400c3db8fd1084a3ff212dc5cb0c8e16fc37d825f0e82533c7f740bb9fae3e9c36984c1005217c47b58fd70be23e9c05c823b0da613047b28043059240cc0218655202502e605c825d0be2010c05d86210b96191c36984c10cd600a41e688d5124e213424e86fb0e82096c30383e71b62239498082c904fa190482d86552039096e00785cb0a120ffc021904f0caa4064164852d124502e6014825d0be2130402180bb0c42191c36983cd107a216c970815711ca4c040dd82c90172003412d85bf1206204caa3425b84fa172c3358043001e096c0c787250f96195439490588f97405477e90068e533eb48194725a082405c7d6904484bb010c2e586d3098200a47fa868b11aa20f412e468b8982010c00788670939188611a8239200619547f840bb80be010c05d82350c4102ee2f486470da60f3434580bb109d1a2e01484c1008620d442981751fea09761888157031e3fda0bac2cf11c902ee014805f0b961b4c2608043001e0f34465849d0a120ffc05d8175101502ee04c8ffb01763f320bac3e70862412a02fc6470da6130402180490052003c1e686530cbe1f2c17b868b1fb2400c7f8812f0bd20b3411c809710ca4dec15883111fee05d402f884e82eb010c0248fd9098200a441a955480bf0f34465880b093e12740ba80e104ba0f9c98e888d00bd1a2e3e582f70052012402184c10cbe194c32386d3079a08d42f887291fda04bc099885310ae34fc69d8feb1fb6218c4278903059e24649bd86fd0df61a2c3ba87eb0e4a240444683868f97010c02488fb0e5204d40978fde8e5313042f8800f0052010c36986530cbe3fb442b89030df61bf43f582350c8e0f34429884f1196172c24f849d0b3e14243b983ff1ff21ca428590188e531ca411a80971232202c1d7868b02ea038412e83e710321f2a7fcd01f209e025c1f3880a9fdb4bbc1278fe38592407a47dc00f0052012402184c10cbe194c2e586470da60f347ec90031fe23fd409785e9059a08e404b886505620b64433849d11aa204c43f800d0b7e0c0412e832704f63fba433c5090a163f8a432c5cb0c8e0f34433886511a6205447d849d0a120f9c7f1c3ff1ff13f5e02190349fa31aec33c85cb0ca2193c9ab8d549f9f18441fe4fcda5b64bba7e2c3ff1fc53f06469887c9f77127400383ee9f670e2c1624fad8f6e3e327d3c66b07b93e763a485369ecb248c7b288e49f1b19543404f898caa19f27bac7390bb93dbe32984189ed74bbc7338f6590a6215c46589032a8d3d8637b8f5b8cda18927aac7490c493d2e1618f0b8b9609da6e9c65f08352d9ea2b824a8cd7011c02180490052004400785ff0bfa0f6c2fc85970992374c33584c71fd919ae2e185df0b8219ac5b38f0b098e436488b828f059e1064125844b10a6203478c911108ae10f488e4f218b1e06ac2cc4f138b1e16640d5855e9e17449486b91150da60a3c4ee841b0832214c42c853f0896203446588251e32443c1ff84570a12446c2508101000e01fa5b3c431098e44924eec28f2b1119ae26390668b2f00a400889dd0b2e19ac83185df16ce449486b828f0da6566a5b3c5c30bbe10f45b390d921a63c2c8678c4308624342785c6d30862434420d84190a7e112c78c88b31026142c24c4b67887a0a3c167824b10a620345b3911d0862445c20c845708963c648884b678da60a3c167824b10ae240caa7466b8b86177c7f58fd91fda3f1436992ef10a6215c46589030df61d2c7f083111fbe3d6c29f841b08623f922cbc5c30bbe17040148011001e04bc5b386d31e16165c8018fc70cd6232c48f8f128cd7127c29f841b0c4310c47fd45978da604bc1e682351e423f54310849d093e142429f83ff08363f347e786070c9215042df8fd1120620e437e92e10f22165a310c23511aa204c465885b123e093447286fd0df6188433585be9e4308d479088d5107a216c97080c511c93c8679086d3025e127428483ff0a16413a790c6d325de215c48195509e17177c7854f198c0e01541f64f0b8da63c2c49295509e1704bc7854e578c0e395a789c6d32aa13c2e41d89469dfb0ce413c4d9d907a251a5b3c5df00522d9c6ce8fd69def181c3154d9d825e41ec1478d9d26012d9e0978b672306417c147958124be3bdc188924a9def0a3c014959496cf170c0088ef7200a4bbc42988cb16ce40fc7ad853f083610c48294b67a00a0c44823828d200a0b3c1528b669c53181c2858e2907d13bde09785df0052004477b82cf051e092c42c883b104a063404280bf02a53bde21e812f0b8645e4218917508361064621853f089645c428580551ddf23b4714d58b093535d63368ccc93bb170c2ef85c10052004400789dd2242448c86a90651aea14241ff850b221935d636992ef10a6215c4658903093a1bec09a874d22020c4488249dd93ba0ffc2848eef1aea416c71492849ddf431c7e98e29831a38a26bac12f1dde063482e8d7520013bbe0978e292302399e9b592ee9c5304bc369849d1c33235441e815693bb277485b916f24e649d48268e07859e06344914d758da608d4167849d1e9623924eec50b092627746638ac5031a) (ReplayFast.packedGroup 6 0x4e626d2c283051e352a6a9c5d30b8a1a02449c5a70b52224a43ccded083a169443c8d992af64f0c80a8e531c8e109c7304d0f814a0b0a577c28f1aa521ee41388b690f321e46f6832115dd21e66d28d0f1c2e37b476b93c30bce3ab42868f391cfa0c84782831b1dd21b6c09a8329060221e443d92b510ae098c00093009717014c5c54d0f9bda3ab46d28d0f27863ce2687c5a90b4e4e946d28edd1bda107474793c31e0a4f0c79685a52af63cc476b90151e7a15042d385a50ea2142c6874da59c2e3b5c2f38ded1d5a10742d2803d1b4a4c04abd885911560f6480a84c51f42109c7bc4edd864237b2756c4f31245385e6f68ed7051a0c847564df39c2e24646f94ad98fc61f4c2d486c3091106fe20e87e30fa6169c2d285a919b22cdc65e8cd319aa1fd40ce81bf08de1b0456c4ea3920e20349884e8fa78636ba691c16701a1125e2b18d22883b125c446841c9cd7136c1ec4e2789d6290220ec41d1bc23b7471346658cca1892713c41d1cd5240636986fa883b125c76b890120b6389c747841d1ffe3eaa747c5a70b5218243038e8e883b10742f382350b4a16a482f86470829107620e8ea310a6413a82fc3cd109e1b6c3698eff06363f0a82dcded1dbb125c2d285a9082a170c22284431da24f247594ea3859e0b247514901911a125e24b8ded1c6e240475f84311db9240682d85a51201416e76b84c109f2401c01a8eb31dc6382c76585e70e921b4c9d9505589123cd2829c4891ee5412e09a830287db11341f650478e923eee82588a69f6f142c7844f698bce4bfa7a7c5e704953a3e7b493a51d1d164e0f285a509f2164a70ec6550589382e27689229127182430385b79c5a4e9472645af8b4a13d44494497892e382a2d6cb3f0ace339a24bc4971c3a10bc76b8f8b0b5a1d242a245ad8fa61f7c3b145458b4e339c68c8cd88a87169c2d486090c0e3a049d28f4e8a1f16ec2db8fba8a1b169c2d486090c0e114e73e93a51e5911462d3859b0b4a16a46618ce719c2336422984510b5e16b42a285430a1e14349994f5f851e199a77cc0410526347e03280908edb169c2d48e91274a3db224bce1d1dae169c2d28f7f1f7202642f18fb70982411c24b8f3d0eda3e841ea934f1df21b543a493b28edb3dfc70e80991f6e3b5c7dc90470eda125e76b8fb90bc61f4c3ef90051f421d8c3a490410796169c2d285a919ea142c7af93a520323a2c6bf823700a60a243158907121a202c41284971a3e020267ac5a70b4a16a4687840519e9411e26090410002000c01b802b1e7a35fc80290191f423d7c369850b2b193ede7bf8fb7208e414602493a89f6f10c47db50418b4e16a430486071d164e947af4e1d9c164f0c70e9047085e38768208f7e9c17382c2178e1ca09f179c01a824ea09b0a34126504b92121892823c42b1e7941062208f30a07f16942d4934695b3169c66a847719ad239e2d388e38a6a53fa449c7b50b1d0fb602e860b07d9207608a848a8db3046c24543c783722b6202bc6d5107a17bc1e388a3025a1bf437d8219033a1b6418183010ade151c0b788e311ce2214449881d29be015ca22503d8b4e1694296958ea03f16940f38590a03b13bc52050198b4e16a443246a58b821a9280bc5fd25a940563d885a509f2163a803c5fd2791401627889229fff169c2d285a9082e105400f85d3097d3fee27b859095df1f4c3ef876a883b16942d480b10cbe10722c9c7b50b252b663c8859495af169456b840515dd2b5e2d48ad881c711f456b40df81be038c4054ad995aa14a456c4ff98b4e169448c4aef95de14a45794a5b94ba158c52d4fc5863e1ee27b2c0e528b53c067808f651f893fb69b481529fd314e47f2c8d9114d3f862d485a719793f7e2d385a51fb710146694fd78426080c2fe950f1fa34b5408d4fc58b4e335a7b5ce9d077d3d962d385a908ee32f2780c5a719a93bce3fd83bc9d3b4fb444e4db5a86a1e5a6d8ce9d010934f600785c1255d34ee3a085a70a6a53ea599c4c1098a3714491c5a70b4a248a520c6e1272d248e09f84b892330f549a749018f6e07942c948fb864e0c02469cdb5274a366a446c5a50b52219e329841490cb019c1fd48198fe21dcca1c47cba8a25192394d06321d210ac87246d98db21dd41814725847a0a72345c071280118869e38b328a0b13bc1f1426190061daa12fc12d0daa055c9ad830284b717943a882870c55017e02f80431fe502ee7798a408173178caa8405f805202e47eb85f11f4e130405d82350da6017c78088e480bf096c0148fd71f4e130405d805f0da619ac021801104c217c442c89250dfa1e443408fb31fd9096e01480b91fae17c47d384c10176017c369866b00860124008825b059e0b2412f86fb124a098641d80c525c1097e2f884c10da6124c280825d10b221f449286fd0f22097c34083031fda0dfc162425fa07a3eb480a425d9076234c282425b8be2130411a86d31ec908ee02e82608177010c0248fdc81730124021812f1fb9017e7eb86d31f4e13043358043009200a402f80b9025e3f6469e8d411fca17c405d885712061bf437d87910e921d347f48fe108623fac2128fd11fcd02ee2f880ba81733e9c7eb805f0da6130402180490052003c05c8fd91fca08d42f880990476214c05d423b8b96191c1e688cb109e202c24e850907ce3f1205dd2ef049e))) (q (ReplayFast.packedGroup 6 0x37146cc8b330db604d4285803d1c01016e22a861f00b237b475688791d6637b43a78af300b60f242288ef9037e38ec72d86030a161b6c09a84c51b811516465849c837f187c6f685e5007a1ddc45288ad114e232c41389090a8a06fc7af8d791ab2143e285951c837f1d046f684d50a1e14940f181be8eef16941ec84c1130a143a3a7c5e515e6016c1e485a71a76114477c8545121a22ac301803d07b214c436bc52719a9180e6a38e5b098a24da2a2d52115de38da287c4c509aa3e82266c1e12911115602c831b1bd911463ef861f0fa61dac30f8ad90fc61f4c2d385a90c3e1b04228875119b2339ca5a850b1f2111463f187d30c3e1b042d38f171e4a3c4428586a719ad016675985e5099a00ec1ec88ad10b601642288ff908aa04bc72d824d051a0c5478b4455899a1794555445180b23acc26685e51556049c228812f025a3bd2228c5a70b4a1b8425f405980b611440328eb3099a2bcc2f2803b07b2229c48485a70b4a016437084bf002634ec048827d2a410626032808c80b32bcc28785451d66133457985a719aa179401d83d9114e24240c488a5101a14341f483ef00b2169c2d285350c4a1a1c23b87f90b6223bc4628fdb08a9151675984cd0bca00ec1ec88a911b605342d385a50ac213fc47385450a6e158c67d454595e6143e2858eca88a311440c7818d063e357a228c4cd0b4e2b1c5628acb0e2e3462227c03925b64c0206fd3471e61016e57987d30b4e1f7c30f805b1cfa037c26684511a9606345658ac5158e142c68c8e8709de1d8a06fc5a70b4a16a420e8ded1b36401481f8e871d02142c7ed8cbc80b72bcc28687d30fbe187c2f28e8f00b637b4716823501be3a1c49184f30ec6180c2a240df8792142c26283d9114a2034465850f109e1b4c36d8e91063639da02dce8f0bca2bcc69983c90a1a169c2cd85a9099a0f6445288ad1152229c40688cb107a240c46d890919a63a2c7418e791d0e142c24e849b13c232f466a83ef0dae1ddc06f805b1c2e054c29e874f033a087c0fc881b11fe23bc22785b09cf3169c2d283d5269e389c73c4e838b4e1694097812d1d0e246473b4e1795e614342d385a90c3e34ec31286a31c2e32f466a847709123a0a70bc7d30fbe142c9bb8e871c4e1d8a669c5a70b4a385c669856319a9385e2b08e8f15e6179426683d91152240c0a683d70b4e16942858e8707aa4d3c70b8e770a0e04b4555871726ed3a3e01e8e2c9cff00041ec4e178b4e16941ea934f1246290473b8e171bd939e673b8e179b9e3a4252dc18d14b5114602184cd029a1f4c2d3820304161f7c2d2861f1c2e3a2c2288e81207e366c0f481bb166a2cdc59d8b390a5215942d68b410e1e1d8a70bcaf30fa6169c3ef861f1c2e1d8c3018ccf19b213a42858e869c2f17fc27a83e488a32bcc699814d0b4e080c1058e8b08a23a442ff8e170a0a366c0f48e870376142c59b44518fa61f7c30f86f10e921d8c2284e17a07e3a042d385a52a9217fc74585051d0e142c2a08cd28ccf04b436a92c91b9d180e3a48e90899b133430184dd09be3d22301c4c9099a130452084dd1e7113365798667098217149cb85ff099a407ca3b86028ccf13041f184c115e6169c2d28e172512180cacb84b88c07180c6bc84d30b5e3632301c14d20c2180c2648e5a8c07179c147818d0cce208442a8602899b13347dc84d31f41133627284cd1f5d39d645a88589c2f130470b8a4109b2137c7dc4e1789b213247d045b78b4e16a42db4af38b4e16a475c93a51ce9114e2d385a908a52bae2ff928895c30784a1048fb874a0342469c03f014a4c22163c12f058d224e26986fa8edb4b0c13d4603851e4c022a1c03b07b2229443b812d0602537c555450d8c0e18244698aeb0eda150c2868ad71125150e2a186070c122bac3b687490fbe187c3e9876311a6180c6f68ae109ee23ea301c5430c0e1824575876d0e921f7c30f87d30ec6234c30188fb09d22b8247dc5a515e62be42b190408c07150c303860915d61db43a488d30b6616e437d892510763a3c0978e531125150e2a186070c12180c70b818d11f6398480c8e7f0526019477e4e178a860c746f64ad78e9216cc2dc8ad691f7181c3048aeb0eda1d2446985b30b721bec48f88770a86180c0c68e61203239fc7768e17025a23ea729c03902ad2bae18f8542930b078c2c848d38c0e182426089850eda29044698e8f098a14324c2c6070c12131c26b84df1d1e41047058dec91a7130430386090c3e290474784c909861074820954911a5150e30386090c3e261420e88d315d63a3c2a184c3098a131c820850d2a921db22a1c6090c0e2bac7478e530c3e2614449828d1bda107446980450b6616e42d28edd0a1a40fc2a192b30eda39e448f89271196216c9808003093e150482081e31ff53b7601e8eea95d726144498ded0c12181c72987510b6616e4756900512461db428684c115af00f49d949858c12181c72987510fbe187c3e9876b0b4e16942d4818f130a2b5c097812d1d1e4d3c77693a51ced2b5e30386091ca6063c3ef861f0fa61dac3a88af90b4e2bac29185a515e616cc2dc85a91556143456b85630a8641049a385af11a61db401995372aa13a3e2d385a91d0e4e947ac4e798b6616e47724e618b4e16a46b593a51a95394e2d385a91e124e9473c48d38b4e16a44694e178526) (q (ReplayFast.packedGroup 6 0x193c33e557386d641ea4c2c7170ecd008e34d8984802f005c01180d297a70d545e9555b97e62a042998be8907f20fc49455598fb21f74252870b0ddd5556022816aaaa71f443ee83790e0a1d92aa8c4a52a9f147428c817f07f955365ed835517952f461ea83d10a311bce3798bd0aa8f09041ea86ed0bb92fae2958bea936b0dd499b497592e625d42ee49b3936626d42ee5545807e02425eecbdf0a622f72a9bc23f047a4102a99c4a50a3154c6062820aaa4b03e410a552194aa2abc4638ac8969f0aa45a7545b8a3e516c28c551381520b0a775c5351879231e15480c5169d15262a488c71dd5541e2af82050a4153fe61684711849211e42381c0a9f711c456154f3801e006411680d2a9d311c464754e78bf61d8aa72c12f089d538e8898f5f053d534e5f7847117cd5066540853517dd4efea0693be8fd71fac37a9418a99f053c0e2510186f24402a01c58b2805528e1c582c0a92f1a4c245548d817e2c32a44c30525d952160c0834ea8e3435ca16546d84ca0a72a32c0552a5221ec03f4c6b86c60d54635545f845a296aa2dc17b09795146132836d0539512e06285792893087c9f553238ffa4c8c94354459936325c29a8ab6a87314d453f542597de2a0429a8bf2a84724a4a1a94a296130dd483d407b961201ea67fc52b19fd42de02a90b71c9d50662be879c9b6300bc6d8540186da09ea9f6c1450429495e92b90ab214610a485253db8ef623f29e3c60b07e14ece0178ead00aa4c3a9d4c1810699092e42d824aa72f00f4980538b803602329bdc71b0c0108ee305823aa6db0ddc83d511da23a30029b5c21d12512386244811e83d7238444c41c7833a5234a5141c5838a07ac0e3534f96d6299429a8b6ea67715ec747933b038d4d361fe80f305d94d0694980710d3e33ea994c38b06494c760d6929ea61301b413c4b8194ea2e4c1aa8b80a5ff0e6c06952df814e033a8b9c043011941e68b59079085645ca5d8ca75176214c45de52dba2224d7a925c03f2221341e9258afd1a0e14c469252c98a56335a95ac1b507254ace0239110a54f19cc676529380e209da88ac06d222949d6566927399d614d467250d781de435a440c7f704462202925d24b15ee14bc56f524b8a6a14cc68051799dda539a8bac69f091145c61168489024545be3e887dd0ed544963658214a247003cab95121950e14a4542511d8a6a14b45ff4c01951630242958c00a23707840685117801e444288ac33b04f1444e22e807107f9444605181cf01a53ee60088fb8a21f01546c0510d97e60d8c5ed4881a9be22041df510586ae29ea880c7d10fba1c5431b8764a1b30e3c16250d7814a0bb2868c1e70a0d417e82f90cf841a046a85bd38b00fd41ee1189336a0e7079c06850718fa21f743b1506788b2205a82fc5c30b821f947d0811b14b603ac350505b80ce3f3a827cbf10cda2fd2820c0eb05d9407617486a0a00b03ac7fdc22d02453f6e7ed9167086241c27edc443085241ca7e6c0a5019d3ee600c808c9f4307ec103811a9eff045401f80ce96db2db43398bc29ef311649514f698daa4c927afc06707f93cf6116811a9e4b00d47e64e67806a399a76ec5e51db939b62f08e6c9b1f00e46c74f1daa0e4872788c7ed29c9292610f8a489e131feca0c4f05844e508a605d4d318153bf626d8e2c9a33183468c4a4196f2290222ac56708a939ce01a8e729df300e49804ef58bca4ee20bac23502e9096e304825a9ddb14d4a744eeb81ca517a2a4c1a30a913ba6113944a9dcb08a4a12422184424f6a66cc17d19b1180e26086029d5b00bc7b445058bfe1412748c21d28993a3e10f944891cb08d44724e8b89e653ca743c0ed26513a0e2d292a69d030dd41d34e7983f6081c0904e77802a005c54f4e37808e4f92716c5ef07b1385e2a5841a9c0350b415f4dcb8e7a525a6e0c60d0c1e1f9a6ccc5891b31366e05280a1258536662518d4a9aff007c009811703ba03326a5c1ab0ab534ee3ee87d90dde2a7a699c20503fa07a268cc64f0bea1772688c299012533ee30a83fc99eb01ac10a4cd984d60d32669c2912a252d2e6748b3399a214c45684af9845a03a410a4aef86de0de413a4ae5825a113a56cc247050609fc78e4ad3848e0a046a74a5b8b5203b410a4a598b3a168468a4a41a5262be44f0d2930a4e34524c2c6970bb925063ec92be926f087c3fe947092471ff44a048ff8cde1fb435648e7815e154420d4879814a0b123bbc7ff0ec51d3e38b87688c07132426f84dd1e92290479c4455833a114610f81c2841708749f541bf86ae0d5457c405b8daa0c0202cc059203a06fc02d85af1f41016e0df8af300b60164286850b0bfe169c101820b0b5e4f0c6f681e908a2543c6bf818d14b111466e58033017e1144a878d7e88a301540c683ef10f601f20dfcaf300b601642d38203041616942b081bf0a164f0c0f484510af215b468644518b4e16945a58563169906fe2b0805b00b240742ff82030416187c6e2841d029a07a40dd85a52a1e296c6bc405b80b22bcc80e8ecb0bfe4074aa493c300b637b402383e5207e142ca8785a70b4a06fc6b8818d15ca158c57341bf8b4e16942a08d0d15ca15dc81e8d110e1e33d202dcded207e169c2d285a91f423dfc285950f1afe0634572840515a5016622a861f00b237b4756841d1d661794579805b1b52) (ReplayFast.packedGroup 6 0x1c240114a898ff63a749fd4a6190e23d9248bcc07018a245a527cb13167a2c34a908b1e922f349464487f70336095a463c6f3220a2a2a3bdca4f14c11d0e1d295dd073a1d0c3bd943917c51dee3bd8535184632bc59788c718e51dee5488abb155a231c5294743995a31c45958c2117be06743bd80c505524c1a169cc45113a244444c886b113e2254422889716361a1416993d308fa30ec29a8a8915662a5c9f98af085a7222c43883a92c26323464287fb122e031416986a918062f5c3a1859f27b5321610581c3033a321248bc67118062f5c3bd820b0862245a646cd1d1912301ca088c36987734846068c8d1a4a4fcc61d55ddabd65772a90c6712981293e1b18a4ea833005401080d293c3506429a952091c70aa47b245258a4a238c4f08cceac4308ac1118acaac3f1c74b03560fa51a3392b06cb3b041631e2b05c2231301311658d961f2c1506fe0df8c4506c62a9a886d10d15015786111821d14a914ce1d2853296b71fec1df45338fba193c29986950cfa440434f869d16b623847af848927d9572e84d874b213d2d6e5ad95b30a653b763fd86ac96b714cc34a87d11612193cae580890cfa1a54331827d220217f42fa80d328a2435ca22829316b6581cb0784c123c2475476e913eab97193c29986952b3e572c33e49ef93de14d44f355cb8d3e1f7488085f5053e5784af455ad8f6e0c742834c5198b211dc62853edab3a57a2299c3a50a661acc5ac86b50d261a44b068f5f27da567435853ed8a661a4c348960d0cee543c04480870d662d6435a864f02264a8c00b80d3003e0084ae58a9f0f6e5884b1294432b5a4fb2b12c36d062255640c15621ac42588e8fe91eb084e4822b10ceed29f55876adb9442ac1b14cc35986b52c411ac6358944298cb31941aa8af68a670e943e887dd2b1e14ca09ec13d02d514ce29987d116125112299c64f0cfa17d42fe871b0fa22c24331868516362d6c3fb8533053a0e74128961f112e227443889112c1a30b45f7961105c114ce5ad87f7163609f43428351077e227448885332c1b5834b0e45338fee0efc44e8911113221ac939961b15962fbc59d80c50a660b5c3a48edd23e5588614f82a5023e0db4a6a95c096b31f443ee837916b145e67769179157925de1b1835712ed587e3fb92a0ac3b14d45665273a4e62bda5adcb1b0d0a2d6cb05561b8ff61aa261cc7d10fba2d66388876485a730e46048d2516b2322c3fd86a90552530417082d301861824a2c56198ff61aa4b0bc91d27f15856afa86eeac272c845a98b0f28222c52b08cc2d055231e2b07c36306ae2a82b04c1fd041a04725adc89d1222582467387fd16b6583623e86ac96b715e45ad560b963652ec9fc8d24ac13227c47a8ce70ffa52fc2d85521aa422a4ab03d1791dda2b2a59ccb39163e2c4ca088b0cac0b136c76e4b1babd6088c10e8a5c908f1dd40cd88468a8f1dcc0ce856f0a8d211e423879894c32c6c1aa8a6098cf52b42ca4c45837e319a55acab506aa3112b01c4a90b3149562159254abdf161c3dc53e1845202fc2bc93e0ab13161cac453fd8b024ff29f6c2a5053a0194ae053c7a7da009a9dbc7e50fc657bc9db827a8293052425e4a2780ba4f1a512c03f011928265138a0906c60d745124a27945a284c1aa8a2680e70fd403955d18d665742b00c4bf0a053bb68bc8eed0a66332a825c6d5209556263ec87d12b1156be12895aeab6f1f7428c8bd12b6d541e3ec87dd2a0d53eea7d8acaab5b0db4ad64a4f94a60d5c5274a9d955a0d5c54e55ff8bf619e29f6c7e50fc605049f6531d83624c72afec34b05260d3a694c1812885125e24b8d28abf714d44f255f98482051494f55f78a3a510a2e7c3d10b9d34a6a4f8d28892f527c24b55f5827e05aaaf9c615080157c6336937e8b9f0f4c2e78c6b81da119a25ac4b50ddd2aa65548357157d31366358c4cabdf01b4ae055ed993233ac1b18accabd708ac10f822514a5336666c950cabd3147ca214525958a2b1c2928ace8aeb159c2ba8cc8abcf372ca21557d8bee55f2af2c5f92af9578e30a83f8a19f07f486745d58b821752af0c07119f5577e565836319cd53f6a829443a88653f2a82cbd12a09567e0fe959eabbb2af410c8b2aabb714a461455d988e232f2aebc60d0c2e0a7aaeacc992ba711f464b533b843e4ceaae8c5f52af917562e186a08b9f173c2ea55c18fca1f643f187d12b81573e32b8418ab9b03b424455cb8fca1f8cae4c0a30142085250dc47f08e2286a979c7e50fc656d4a8992f2ab8f01ac1fe55c58cb20b0aae1c0ad042957069ca827aa8f3072406941fb83f651e2776ceed19cd53a6a748c96ab7f011406995bd803e05aaaddc207072556760fe959cab7300641fe55b7894a2a7aadac659058156ce34a917491ef0ba447b55b186220a92ad7c61f053d529e11f823d0482529a6b6c7dd030256bc6b683d126fa08f4120834eab5f1a6434e87dd07aa551c9be823d069d56b63ee8cd925da060467d95abaa8e14824d6c9ad13561772ad4c53117d1569e30a9112ab4b183431f55a3847a0a6aad0c5cd0ba61a82995c5872655567e1068122ab3b0834090559b8b1a12e2acbc4a50a39565610292ccab1f0de4ac6c7110ecd17562ea86a0ab131c1c3dc55838c9e19eaac0c23d04820d22abfc6591a1d5286395819b294155f6306863aaaeb))))) (q (q (q (ReplayFast.packedGroup 6 0x466a527d4d10e87334c818828d1fe5173e8a1910f228111560098c1a88a30a3c1419008880b1b4c37e401788a21a4c3e887d9080a115430682d3149e190438887b90ac20e8435b86952afe0e741d2959f0fba173ca6a8017283209dc54f8a9106a20c4418e851f1a762aec59c84a90e86245c06a933f29a62d3e8198ff30596404a59cd307261e4c8ca7d852b2bb12a4607d87dd069a2dec8f19191204644fc1408cae949f293c22a84510d6e18ccacf86b0949f173c2284937999a32ec23b8cca922f2b2c5408ab7155e2a4c9f98ac88e872dcc5c68b6517422e149f98b9e8ddb40247f9827f2045114622a860d05a618fc2e1839d10f2190c1d294d50dda02d422a84050c1a0b4c31f86430e220e943e887d90f720e74a6a84510ac217e42e1874107421f742ea82770e86245c237876706a20c4418e8937267e3fcc81293cb206a40847ee80391ed124de5658923156d245e0768c7508ce03542c395612b7e2e0c665847d199911462b0860d05a6190c38883a10fca1f443ee8fcf268211749ed869f042e1d9c1a8836f0e860354aea8a4f0776227c422960d08a2082c0f88c7b18324c846204743a34a50e2376d04104f20dbc6904621a41a0b2c8d94455880a11543ec87d10fba173c37687b90c4250bc27487770a32510a376c3a5002e50647f146218fba1ddc20284550b9e0e94a08941926f658722e7c69319f60e94a6a4455874a11548ba9419002e101422a846f074202d4169868509120e742e78a910fb21f4434287b90ac250442c395b70e86293c9e989171512188c67345cfa34a505a22ac3a508aa1bb42e78405074202d416987d90fa2005ca0c937b073a2ce45a7937d2baa583c94687090c42066c3dc8561126d2d3e169840508aa1bb42e78b39073a55fca69928d29fe30ac5eb82a922660a3c8094b39a41a40ac8a3920b051e46922e7d59f03f610143f28a5b045a1a7c2e78c750fba50649bd80230e1256249f646ed8fca18549ed822d0dda535467d46ed88be1f9430a93db045a0b4c9a083d12b3e10141d080b50fba5064a6a839d07fe1bb4011870928225624aac8b4f062252dc8d246ed880a4dec22ad59f080a1f643e887dd282650bc3dc84e90eee57da202c7d923161ad40fd8695298a0e74327869325461acc34882d30cc60e8405a80fb0f6e0e942ae94d504ee33ec37694e929a653fc61584052976227c44b8899108a222c4358b3905aa11541548c7698572e642388ba08ddb40ac8a3920b1f921bb47b24b4fab3e07ec3f287dd0d3e1a6c6358a5b2682085ca1c94b706a230ac5938c9717b6307c6378b4f192930ae1dd889f112e2264422888b10d62ce4af5845518ee2fb466f94c1185552de1a68b7b29a150e65b98b8d17462d94a608b84a3170b4caeb864f073a21e41d2866307421a14aba94d50b8250e424485d52082462c13c958f2baa4f1ca7d853506be52dc1b794d0ab1f40ac8a3920b051e505aa1cc2d32bae1ecc3ee877705a60e84aeb83a52aea1ecc34f85c129aa09dca1c845d2b1d50e61d082d30fba567c3bb9438abd72fbcb0882d4a8731f74af58311287157ae3ee95dd869a5482a0bcb8d1746505c58155d78c1a17d431f55b78fba1ddaad8c28f1959563eaf3952196f60df4a71d4d1225950e61a7837ca8231f749f6c7772c0d4f6eacf81fb0246296cae353c7974611cc5cc530f956e14c464853079996406e66a852715953f8e38d9306880b32fcb088cdd1fc6101480d49db93b611c44f253078e122a7a946d28d18f5301e4f2847d13d12f865f08923180d46be5d28ba10a522e728d2cba30ce22d92806c37d0622521263ac697265a31aa612cc7517ce0aa46124fc99f9240324f6c9ed2bf625f28c5cc9719ca2cec9469416a27711c4660512d974a2e8429a8a6ca20b1c443bb4fe39fc60a2414791269fc744ec140918a9f933f24144828f22593f268bb828123493f1e7e482cb1f8d3f567ea8fe320053f160298cac995f014c6574f658bce32b2692c2e92b8934863e887dd2b1932be2f68cad805e4c3c9804b5984824f1a556c03b09ce4c92376c05500a646520a4c6ed029127862f693008a6717ac93742d385a62d6434986910fba2ab47af8cad0a661adc9f64533995a14cc16986930d222ab47af80890d2a2d6434786c502221f741d2839d2b6a510cb03851f29e2081420a80b32a0a27b44f089e4995b14cc16986930d222ab47af8b59022a1b1431a94432c0e56dc61dc3a528312ab61698b590d261a44556811f219e1adc3ee94e32bd12ab661d811705a61adc34a8b59074a535455695b105465704976944298770b4c3498b592b3e1f741d294d518752d6631c8b58922f245c5ab42d38fa21f74ac782d2990b451c167909485a73214169869f0d3a3d7c07595370a661f74b038489073a32b414b942d21ae4fb2656c7d10fb21c743dc87dd28862f4428c84a509d24dec9be4c858fa21f74ac78c84991b24641924c8585a603ac34f87dd22e2238424494d52b3e30ee67d95e897af45348db82cb24390b4e3e887dd2b1e0b4a58fc423086a47a258dd1ad05964502589d143059646ba169c3a50fa22c24299961f04fa1f443ec87b90ac20e741694af1a19e57a255dcb1b2bb92ab61b695d7053e57049db94d51f410b4eb03858705a51bce3798a7e85a70b4c3a14a978fb21f447e24a918e36) (ReplayFast.packedGroup 6 0x402e35a900a9523078c54845338cc614ca806c7352b2d3de639a95329dfb00c477e4e738bda39ca61cc78128052bc639e93a885a71874949425d8cae3de20bcc12f04b9005e3ee82d3002e05e48068d210c861adc34a935d223a30e430686410bf20e84578835b152d40360bc801705a61f74a6e93ad201a010c04880672a0a3484a21500d85a6005c54494dd02f2348461c83a10fca1f643f187d1201a4484088960728861c741d287b9073a161c0db821503020d6c8605121a01a005c57881791a421f943ee959d1cf2296ca21919f0a3d4036169801702f2348461c87dd03fa046436294430a3e019c9bc8cfb0d3e1a5c806420b859e082a889d19b04fe453261cc17905a6005c1d08d0118721f74860911306b64ea4a21511da53a0d3401f959ca2270d6c30b933ea1831f643f187d1227e4784a21912d0506464460586172682372a85ec45d19f539de3d983249a031accaeb4c1985064642600cc01223a448254bd1e323aa110c84647098e9a1d4490f46b1822a1b120bcc1790d2a1ac488980170d260b4c3ee870929ba2bc488286b71ada32dcae794d321812a26009801b01211c260bc869505a6005c9ae83a10fba3062358c179002e0b4c34a935d07421f7433b86b10e121c4473b9131270e0df2358c1790d661f743bb81790d6a2bc4ace8691002e1a4c7af86b08e3710cc21091e882f3005c169871b02f20b4c00b94dd1a021a7c889935d0d361a5c54b8561063a0d443ee83a5074230643bb861f0c7e17542e28a890b0e106c8068c6b08de04546b6912aa01b458c0338091007e2f868608bdd963e42f2544c5610d0a1f74806929908de04546b68bdd15122f8294ccc6b25324f9c6b68b3917ed4a6628c854b28b540360338091007e2ce45f48d6da5324a3494d82c921393066806944282f305e400b82d30e370e84388871d0a4a1c44384871b06fa06046b6935d261d05e60bc82d30baa005c02183a10fba024403280630eee4c8a2eac60d0bf218fa0bcc2d327da1754ad28d010742568400b935d063a2a5c3ee9105201a4c8c1be8179183214929f6c017233e0b4c00b87d90fa20e7407587e329ba50b4605836f2bcd2fde5418bf90a562fda59ccb3909b6137487a53d58a4614c45424a8992462a245875265a1e648748e88667244142f685e8425086e499285ed0b5083e42f29e5cba308fa2e829d8d5e706f94eb600a801d0121467e0338cfa9a0355d42fe871b0f6e0c7428387dd05a6467a67fd1472ace47aa650ccff1a012ca62fa867c8acf328c594856719414dee2fe950ea6f3185422f8f5ea6bb019466950b9884e42e296dc5ef0076139c9d886fe9ed300dc7b44ff194d614c45c744e3887611048f544e189c643d427090e489c7139427191f295e3005c169803f0122044c3f287e325b5005e16987dd002e2bc499091050742433c7f895dd0fba441434a86912682579c8ba506fa0de47027f8c3a1002e2bc48bc87dd2642441434a9113152e15841a8869105a60df47f8933fa682579a991d30f06f93fc608f845108de3fc2990c6b7023d45e635a811e9fe33fc48bc530f8fba4696188834ea33f575c8829606a26344c41be51758c2e09d2897d12f16b533fe67f8adf15d3148c5744cff8a6233fa89ccc4b06b22af289bc7f927aa1ab2842cb8d174a0d8c5364edd9dba2d6a821c5271769407630b901c95e32bc48218d21210944ae5f793d317b541be89b82cd20dd421657882d30c86293a821c2d3002e047c23783a10d0a2e345d18ba1045646946834af1802e467c578912b06ee410c1a88a970ac211bc989928d22ea444a83ad0750596421283ad075059a44e28cfc3a1233e410c169864322562bc454b8351002e1144987928d08de1584989cbdb12462fba987c2e922254c1e5c689231741467e16991a522572bc48cf8711063a0c443a08791206648848e890f30daa04b4895519fa0862bc400b82d30c86467c07d914f206648748d091fb08ba23828d0c5e700aa32b2898c315069d40465b18a6506c62dba801d01122ca44c48015011a34244c413f9010a343411414091a0a2630a2c1429130a383459485582c923813fc61d08ff1251b4a64165929aa33f2bc48c5cfc7243945e61d0909d229e46e41648ff0a2270e74ada4fc7a0660a3c8a74cf799ee3f1a5eecbdd14fd3fc65b1892316d533de16682cf1fe131162398cf695e331143ee82d32bae44148218af12bae0a44896505f8a0e581a578c7dd05a6575c88280170c2e444c5784c458fba0b4caeb9105002e3114116905e988b0e8462251638c2a11743504c45a086402c23786630f6e1ecc18e8507188944be48e961aa0bf417caba4d079dba4fe2622c6851a0e45e46228edd923a3b72895c4df128e4eb437c5043802e047a807c4e12649402e2fe95749fdf01749ae4fe38bde46027e2c28b20112aae09784d115553a6e017807d261a093a69dc5f124413256016818d1d350a461488c9520023fbc1438ff6992b3254146827f201d325664a9042852334ec1488285051644ba7b2c285225134ee69d912b0512458a69dc28f0502467a669c61704ed32be91084e721e53256141900a98ef00c49924c41a62617c42f991f298570a047e24c1b8daa1bf260cc5872c012ce68f984df21c92a4602284ed2be91146548903108a23fca548ca9126f244a2548c28f0502)) (q (ReplayFast.packedGroup 6 0x167466e5661aa1e047a485c4c1121559561068520ac97081c2af5429836a50a2adeca911eed541ea8384648f0b1e143c485dcab171a4c95f547d81da11aa9e4c04907c94e76ac583eaa69717bcb3050518b42167466a5047815e106a7bac015004a05aa698c0112b79248630787350bb9242e7d283dd099e3d02201cee1080610d46988921121610e47ba49218b42167479b8749098e411c29b490b9a621214770890b09be131c9e48e1492173b843a484030d4e178c73a88db11b2242c49086250b721bea7bacf9f098e3dd2698c40308463b8421a8439087a34c47978f3b1b5a152cab085d3273a37f49a58e449a63100c21e8439090a34c46e484e907b934c624292d4901f135c79d44039dc2178c24284031db634c4b2583e528fa414401480431b2e364469b828f0e92137c0c6880f0102001ca93564bac965952b2fc3e10a01595677084c11cea237c42d848525aa34dc4ee8d969a63100c698964b890a543a7bacf751f3d411eb2a965c9a63100c770843b208e13046988e750982235c46f88cb10b65974b2584e913ba397ab25c9dd1cb134c62608d7d1cea13a446b8d311aed411e20194051db5193626f8e1a8aa3194c2ee44039d6210dc758864d1dc2375420184cf2cba233446c90468807100c20f8f84880710cc2018fa90bc63ed4b2f854b0ba64e74712803b0aa13dd6b2e88cd11b239d2326cee1090a10dc219841f1b4619342f18551007a3942326c5e30b360f4c329957b254619f4340864d002a00a4022966102b23dd4b2595611d9d592e2d0859d1f3e38542c384e719f919369f280a7254650e4067409f8b46167c04f864d08153dd633e86810d2620043c087e70e6a3dd29a5c5e309be00e473a88d711be2364406885b12425594b2593011b9e3cac781827d05064d2ab33cee706263c0a735c85b13b9121624285f90bfa11bc3628e6aa5e3200cacb4e6b890a39ac97886a70b3a3392b32c06701214bc62fe8edaa08f39d426b84c709be3ed47f2cfa91522389273ac5a10b3a3e72735c4850bf23b5245cc8b908150ace02282b2890b121475845c79cea5592242cee125e212142e34d3191965972464c4331f69171e2ef84331cbe00f42a8c5a10b3a136c3a488c907b1121621b848525e23b842ef8d971cd6133cb30965d005200c401d88cd1162559420f85c90b8e170c2cd8d311a8a377c7258e5100ce078c05392a3004e04e42a84e6b890a365c2e18e592ac2107c72848c99fca14da242d2f10c3e3b843008437083e177c01e96610b861edc33f86a3090a39ac06881e32cca00f427388c89cd7177c01e96610b8a170c6e18db91c2e152c00f84bd098223261ec8ad7208d121635185df007a168c2ce80fb090a23244538e6aaccb3824ab08e14acc722a446d964ea5e34bc4770539d89da4e72609c4ed182559862679662a5e3136c2ef8437086610d420f92f12cc2598e1ec939b2cb959862e1965f0bea37447d88f812ac23e92b2fcfb51baa3e14ab08fa8acbb167c2d086d309314bc601e8ed50bea39a22a8c03f265a1184053855125e208529a5cee7269639eab2dc0a7004d59660528026acaf16842ce818d099214e4b2396559196235ab29c8db1165594605080a7257d593e0c68538aacb168c2d09564ac9b236c29c564b851a3be2b24c4c107bd591e2cf85a1025e126ab22c13f004d590e02a83ea856707849f2409d90c60274159819f1015590636d8300ac7b214cb1e563f916e203442d963d920e3ab43388e4eac771fe42d856398e021c340115637876a1ccc3f356358e461f7419a825105e558ce34a91b69ba702c46e956318a26296a967c48701d64b3cb15c0712c5558be319862d0bb958b600a8021019d4a2e945827aa91b0304a46562b8c3a0ff2b14c7390a3d52961c894a4ac231a54967961105dd589e2e585c30c8154662f89518a24b449496740ef803203bc13c92ceac37205cb0d8418ac4b48648ff84312131587637486e50fcd586e07792c2ac2713a4a02561181de0b12b00cfcf0c22571c03892ceabd7184c13c55e38dbe1b743f355dd852a48529c7c15f02ca4e3aaecc80326154f3607293ccabaf17d431d41c18382210c44c83baab7f1cbc39685dcab6f1f0c3ca55a1900a0ddc9b05589844e5622acbc7310ec5563e11380792b13220c0845559900a41eaa99c46f0d9154163878776a9ff1ffc3dc5439845a121c0769439024152de11687b703d152c6010841aa873121c0768e870d264afc2d48801045a02d495286c70d924b5433a957b0c224a447419113042a50b60f08158a82f03b47fd51138a2601bc1ff40858e62147a041c0850002020a60ccc1922260a341439128a82b1a1c1de54118c321f9aa01cdc10c754e1e9c38642a7f31a2c179869f2bc54fce11e82f4a7db089c95053e780724c0496cd2d902a14ea637084b6a70f0a6c309863aa6bb1734ae3534189c247b490d84e721dd35362e08d4ca67f11eca584c19a3c2306489f532387fe01ac95f530f8fb21f34361529d8f9a1f5c3b1529b8fb21f3436352998c6618b499c52938c5e18d499c405980b23b5a1dec7fb282a0ef28dbc63922c7200c364415b8be61344097952682ab056c0018154a263184431f512b8bea172c32893570c792a9e1af8353154d44862739566a23b426c16491b69d6b00b475a50c184564fca80ec6592039) (q (ReplayFast.packedGroup 6 0x2b5626c84d721e9038e0718af708e62b52071c47101c54cfe3f8819d0ade095a95ec0db267d1f0621492bc870f1f041c353e188fe4f82b37c0c50ce60b5ab35c80720f5596e8ba93850d91570e15f80a92b85595613f828120453f167e29190ac831c443b45167a28e459c836563ba3e6427c21b920ea16b10ec21c90b4abf704d4b2042498bce09228b3c425086e459a92ac6530835493631886370bb9429e2eb85c90d01429692690a3214e107c852524da4aa493c212924ca4ab10dc92a4e438ba2172431d48c7886a390a379c8c70de53f8e2f28fe2ab6f17d4a6b86789a1319c43398d08aa0f53e460686731a55535e2e585c30c79515e2eb85c90cf14ff62e083fea7e7172ca6b5317847e4fca95dcdcb05a62bc2955c63910060dcc3b5515f8e660d2a884c5f92211431654f86c29fdf0c740ac4f7988ae416a790c45708313bde40186c6918f0ee44634e4387ae24fc21b8433218936d611182271421345635d867e9a1b08dc7f74cfd8b4e16a42014b798b5204542474b018b864ba2573c50b2a5129660528f7e903b16a440e4a03814a27f60228e4293f71f8c3e992c70d85260623e963a92831fc433795b7077924f6865915f22b2242e09784d3093f1b4c24f48a1835e052a3e2c5e7051e3ab4a2b8ef68f53201c361479785a603dcb1547138e621462381c7130e0617722ecc3b70d3a1f9a290ca9f0d9112be18c92ec880718441fc43d589ea55720d9c1b3095d0f4e01f965a83e716742d18cbf080611bc0f985fb0bee1b140f984030bee17ec2ff96690b3a33941e996772cd614821e9d5fb03e707cc3e7905117a211bcb3483d30fa216747bc83d513ca177420692bf01da4aaa1eac46f03e61f3c8288bd12cd23de41e987d10f9a100c2ce880308be128c230840d07aa177222fc80310021c821e9c59d13f6100c37081f30f9a1f3c2d0859d07a6156c6a5820508be147467e8b4d0afe3e7c26484c51c364f0c79d445f8e16100a1e9c4030e1607cc20187a90f9a1f140f787bf0b4216741e9845f1a2e33f43788803100e34546558797127a22846fa836315cd11862329671257d117e2d0859d1a26345c67e86e10b8a174c79086790cda157cb358fa92786132471243d383e6100c37087d10f9a1f3c23783d32ce24afc201955d0f52176c2ec85d30b9a1674b0388032576332c672846119d10f4eb2a846a83e7100c237905103e61b8436e83d32cd2242c28e43d3880607cc37090510b3611bcb3c845f2cdd07ce20183d303e61674290c71f19950f4e23790512cd20f4c2cd859d13ca14821eac98114050f4e1ea83d307a2541a290c0231ef225043c285dd081a4afc10885210fcd27ee2cf8cdc92531e142ee840d0ab91b7e36f86e11a951186336966a83e711845bc81f29193166458041f38b4211842ce81f315cd09b67d484d11e8507ce2308a59080616842ce88c9169a27ec4fe859f1a1a1bc43e2859b03e607bc3df87150e221c14ad08d17004632ac6da931719061e5c49a893d111622841c3892905ee0d441af8355176a318cb1b834904da1e123cbc57d0f2d36d63998c6306aa15f46da83be919316842ce86f10f8a07cc0f787bf0e224ff468b44638c22557a230d669119208442cd840308c6578c2ce846f08c2148423283d313ca59d44a052aba55628d2290c7d70a2259c2230c211041a166c23787e70a420f441f984610b3a2794afd87848a4314842a9846488c7232410687dd08c6147ab39cc651961521e50f848117794ff62c0948727f9232646496688aa30f4c2fd85509193100c2cd846f11924afc23583d3081a0fccb3a96732cf3578c37086dd041e1472b3ac4030b3a11bc2ff85fb0bee1b04b3596751e821a9c6725675880617fc2fd84352cd73d0c26284d51f52152c7da48c98806167423786932cd659d42ff85fb0bee57ec2a58ce52cee23247a15677886a1a9c7a05675880611bcb3586e10fba2f4434b869b2ce759cc2ee55fb880617ec2ff95fb1f0a107c7a1566b8fba59bc28e845f121557ee21184351e5d3de62e685d107e625026bacd7519a11bd626f8e208c9b13049e444af835e009a242c4d70c99104e2518f7929e2146c3eb8739040a1a0c2ee84130abd100e2d1859d197e59a42428ee10b361674237840307aa414425184af13ca332c01189410a220fcc3c285dd081a4afc10880ed0fce28d437a92ab8902339237ac59b0b3a24cc4018ce90dea339a4a0c02308ca11ac206820d2c521772201c5a10b3a100c66a490b840a08344a0855e880759a4237966f08061f743ec845f25561472201c46f2cde0fcc1e89669090a167420189e50f09100eb34846f2bf6083495f840f02f659bc1fa83d108061214770966b1f4a242cb2e8813115259d42018ee10b3a3d044f285ef07b200a4013566b88de59bcafd85170b36083c3f39669041a4afc207817b07ea0fcc1e892dd090a3b842ce9673004e2b2c62b96752cee18ec67293590ec22014ae98ce92a7e0d54b355677900620046738ce90dea332c0b48502aceb167456583dd07c24b54a878d992c122cec51a80bf1b22063469b56738b3a2792afdc46f2cde0fcc1e89669090a167428e87d70e6a59c495f840d13ca17724c0d5fb130159c610384610abd59be28d8519041a1f742355437a86e0efab36d46f077d52c6a5885dcacd719b479156698b3e) (ReplayFast.packedGroup 6 0x24f690784db23d524b607582f290a33e9c1ef484b81da1a4c24392be8def1cc428e466b8ce211f42bc91368cd3195443c46658e06565a2dfc92d02a916f65b28a2300f22a022cbc73d29090fbe02982852ae10036221800d238d0f9ea468a22879f13acb404173883605cc78543cd88ae58aa11cc6332b7d05ce6e993cf082d04deb2688b281ff02ac22d8416813b09e4015d38500d24b0a006c4450056003404e9562801b0034870409d87c213dc2fc924480570f3c0068431088a00ac335809d0bc243fc27a84e92206002c87e402b8bc21114218800d079a0f3c04e90cb00560a3c11c90fc813b17849e1956309ee13c4923800b247d00ae1e7805500561784006844521fe37c46f783c90926152c6e990cb21be08d4167828f012e192c9d9963d2c7e202c07f80fd013a54a40b98137109508e6b1f8ae68017142c30383c90e92131c36982390016001c1f788b3101a22c4481890710a2199437b43cf801a10f42188445079a0f3c0a992392ad243ea1e7d0f72ad2489a1e6d2312ad243e20a9cc4308ae4abc00780112b260ff2006c43d0862054c008800d079a4abc2fc92292476310c91943cd888a10c421e859702a6004400683cd098200cc05a92af0bfe0f9c05885bd188648f48ab9075079d16f62608e672d06454a1f3c0332d1245521e7c7490da654621e6d2af079a13a49129237188648ba1e6d22d247100361f3800c84731b4c30385e90a161d2424e88cd1196242448f8f60801b0f3c2f48597079a13a41e48153098210c48ac9155025e1b4c285800d016212747fa9135102632dc11c864b0b7e181c8ae43e7879e165c1e684e90792054c00884c1046a05d4429885710aa232c48189090cd224f409786d3141616f41f3849c927b4ac492046698bd25a1a2dec5e90da619a420243cf8b2e0f3427a91d2879b054c0088445079a491c2ff92ae879b11142cb84c10bd20f3449e85f922b649140ba860710ae215448189090e923d6a1e6c44502a610c491880b1237e0b342cb84c100aa456c0c685bc82a7165c260843d086211141e785cb1c32054c27484ef246248e4923865f031a46fc16683cd244e01548ad85bd8bd2381a1e6ceef2589054e6ca91cd1c320f3c2e185cb0b2e130421884451c524abc007800d1cce0ff422b923109ea48d2006c18d025e0f3401980550a1636c42de85b907de22dc41e8827001a054c05b807c9ccf489c27a922a9c5338640c6812f079e165c260803308621b4c7338f211c5136c60c6812f00660154285849d1b622352714d15522a6197c89a8239012e38a2790c5c30b964abc8aa8eef801e3ab622b83fc9b2b38642cb84c1087a48dc0978d949c530f3402a850b001a235424e4e198b2e11141e785c3127a13a427a950f2072017c957493daa1e40ea1e7c597088a0f3c49e950f1c3240ec27490389c3324f42cb8e1909d2473270cc445086210f449e8ead0b2e1304918923f083213bcb3f84570bd2489c0c6805522b60b3c703c1751d36216405f883b02a924f61e78597098210f42188445025e24f4918923908361064a87853f0896115c81d922711db015428588ec893f386424f493d8b2e13d409783cf098210f4957805f127a36568ab818d1ccd24f62cb84c109ea0f3c957805f127a10c46ca8e07246a3c849154d95a2aa3c848a9493d825e10c402a8d95141624f48aa4d9580aa48d449ec41b0832142c29f844b11db4e7424d43cf8b2e13041e7843d086211142e485ff0bf20f6c7148027009a23b491a923d249259fc20d84191886490c29f844b245604bc2858eee91db0f3c2cb83db0b9238a4013804d0bf210f42188445127a3ab4792817510a6203447684e9246249146ca922c91db17e491792410832310c22588ed244948b69188c43244d3c969169158927b0f3c2cb83db0b9238a4013804d0bf217fc260814d087a10c42498a0b22aa455c20d8419188614fc225893c941704bc1e68033046a05d47928a0b10a538a62cb85f90bfe177c2e084c1006610c422296851c5248bc8aa92332d1348d4b41c6d3059e1d24a8c4e298036049c0a6841b083214fc450844b02f60ffc49e968924864924714922a927b45748a99159127a181c285968311995a260ba885310ae215446589031212127c92092252d0f1d243038f5aad0b13a4255841b246159fe91a8e17248d48b68ad8e1722a9165e2cb801307bd165eb43922d0b2d36c641e882702a602fc03e4597ad0a01d40a68663016a4eac1ee955d07be165c8ac9241031a36c2916d67f2d0e48b4b428431206e06348aa93ab1b6248cab3fd685088a456cb44817510ae240cb3f93ab24895a1e9168431088a137c26496872d1240dcaae9234ad1355749235687aaba490a203c40710b148b62e283dc9d5b48e49168e17246d36c62f08033059e3ab414788591b6220ec41280bf0102001c0a9568588621114335568391620fa27adcf5b0dfd5a0637090378a9612f2335c3dd28ee0f7c2e1903b206e00443358e17207159fe14780390e9202e42dc9458acfb0994179544f843602fca274edd86aa3b720e3c56f038d0fd634983f508d54ece14793b2acf7152c7455679a88651862d39460acef1b9c18756758b8a19e2b38c47b1a0d59160628256870b066c1c255358a0e385c2814afd8da604bca9a41ed989a2bf2085c0412c89041608281ed0215)))) (q (q (ReplayFast.packedGroup 6 0xd544404965845a429c4b281e103ce429c4f8897d0aee19cc82c818d223d25962e48015255e11bc2eb811d1cce2f721cbc96d074a08fcb3f896d074a0cc411f80b5214e281433989c310de22744b289d5072e46e415489ca92cb1fc44b249c386620b54154839b1395258e4b683a5047a270c0f081e7139e04544b189d313c73f14894913f050a3fca4e9c31f1672141c4ef49cfa14e272611f86218c42451a4e1c96d074a08fcb3f49c182ce07a24dfc39f135126ee26e85be937308fc899498381da4afa418c481018219c4418497792ee260c4e149b5a9764d0c17249ad938e066c4c74999937625ac4e7498386aa0d5c4c1496d8bb617242eb85d1135925ae120823d06e64df24b2d2a12976582a4b1c5c9002a4aba342c21d287915964c680bd12bd123eb1690a72d3111de4b1807912f90cc64dc823d047e41041984383804208fc00a924086630cc44dc93172b12123a198c9b907060cc4a9b8477138211e4ac4896c86630e0c77289b9066208f411f95370dd64bdc17689590d0a1f444b681ff136a08fc4b0822b12b646cc8a382cb1a0d0cc619880fb1dca26e411e823f25ee15944cc85c90042175c11f8015073e0e8406589950cf635b22b2c9b90662274c375823f047a0bb40ff94da86630e0c11480fb0b3a26e498b823d047e15944e4896512d61bac17687dd0d0a035ca538331137d27361b68346939356244f4456593720e0c2b28241047a08fc37592f705da1f64add89cc93834c5c11e823f25ee27da2b2c229262e4f4c4b589c90f7627cc2b2839d13f125ae95e844513c50e0e4dc931713ea3b944ce958914021a1c2d18241047a08fca9b86eb05da25ac23b87dd0fa21f6406b820703fe529c1c989c113960cc44da89d486630eb4120823d047e1fec11391cb236646641c08383065e0cc49995589847a08fc97b4ee5937208f411f92f71dc94eee3f893ec9dcb26e498b953727763b9423b896d08f227da772c23d137208fc13e80151dc94eee4dc953704fa08f411f8015140211dc772d3bb01a911ee06d958888ef26e498b847b08ee25aa23dc9b9262e120c23d89f492cb3b949e9847788ee2592b4dc57b27a55a6611f8cf6ab1f0d7cac7531781ee1a7c98b56978f760e9a6c7c18d1b1d5a5623e83878af24f4a199c387066559fe8538d6c8f7706d4b3f479d92fe03b41da81810e7a57f452d95f901460482311c6231ed51e6e3ce87bb0f354f66154868927b21aa2a50c2190af6063ca5056939eb64102b48c5f318555a3e309829727313dae11584770d0e3daaa9ec0ed2a795a360f1968b814e5082b44c6b50d7a578ab43cce90b062ceab42c4c9229118ae30485e7050618aab11c5f30bca45327f6c03b1fd947fe56a90ee9fdb3fb41ec408f8086023a38dd6230e3647fc20f91ec9a1b25fc3c3878b2c5d182e3058d0cad071a4c8b15681a9ce1a02515c21f043a086c515567f848208fc3c68392ace3087410d8960acb3157c2ac87810b31595684991e90886480a7b5c7fb1ed519e62fa8678ac9b1c442c753978da6545c9cb5645913a0eea74ece9d2541420605e8fd5855242027e2d6551f8933de67b8fd4910f221c42a563f8e660d32b1ed2190f8247faaffc0170d8d49160ce856d2c8911c62389244abe7005c496558d802e1b0aac3c20d08d955c634986c2aa4b46ac89f82cb23c550ae8d5913f059242325e8c7dd08d9279e403936093c71a1cb38497f92fe278ca1589e693df18e4150497f97a227bc4bf54c789121244a46c0ed08d952163fd86aea89f1204a27542b8a5625fa9d9c28120414e961458d668e57531c3954257817a095a9cec5f3272d4df63998348894316842cf84a0a58b005c9fa52ab8e664aaa960d2fd07b14a363eb87cd0ecd49263ff958ca48f198c94652458ac61522921c1e50a0549060658d6ca47f0cf413c523d8e6609825e8c73117a148ee3498464a47303dc9605237860a457a91ac5c10b9a18b486252338dd212da918d42f2ac607a283cc47d0cda44da7edcfdb20f1474e1b7948899f7524c67d82f28aa71f9c2a991d2a45f1eac3d087e698cf319c2cc522d8bf643ea915c231078948a62488468a44f1c543b4522588ae3dba8e9d61d097947368ad834ca37f0c141a7519f890e1b128aec8010d49456e30c873d2abd45663d186a4968b11dc5cc45718ac615e42b88b44a2af03b424381209f07110c2158f82a2ab15ec10f937e8f1f1864398955e8a9b15343c751538f3e19e27bdc44108563dea89ac693233d440e32786510fcd43feae495249ec317cc7b050fd8d2a386287dd37d0bba195496150f98ca654d42fd85510e0e1a0222fc5fb0dc2117a87bd469045a085409080c7255129f63998a7ca1c31ffc3b550df8c9e19549fa4b2f8a6a2cba83ad4932b9e41d2865d4a507861f9a83ac81705dd40ee2988d12a07313746b34ff5894e3e9e0bd86f68577561c05682bb1f4e08526cac0f11b291c06380870d0bb93e9e0c095849ec300f4a1583d89eb7524c40b4f25894e140a1e8c23f00ce0f4401f96589e43200c2904f0b8a96140a4f5c5ef13d53bbe18392ec88eb11d45d44e6781da039c20c4e298daa0c0a70cc8010d91381e6cd80d29bdf1f3c3ee86c89b6306140948e5282f313240bc4d9588224afa6b3c5f31acd2b9e1699279279e4bb49d24a238f6257fa505c6932be5) (q (ReplayFast.packedGroup 6 0x255c4ad821d0336030c448889f01bb4f74a1840c3833a1b444b8839d12be090411e884501ba030c17c895d0b2e25444b389550a5a25ba06ec19d0da225c44ad8331073a257c1548241047e46a2061c233033a1b444b8895b074a255c11f82411292008400a80cb0742258410e8331073a257c154819b033e038406e81a105be030c40a887d10c2202c429823d05f60caca9593010b6a0c0419691c106524632196c19d0da225c44ad8331073a257c154823f0f6646ea195c19d0da225c44ad8331073a257c15489b885f708f411f8663059e449c7cb83291a6a098a16fd06b210606f40a68039025a39dc405908703eb214c4f041a18662067c06e80e103ea067436889710742256c1d28957073a257c0cd82a912c2087401080150196252423b8233047e0d4418f836d0776257444c833310d60be417d81a120d6070c0de908905aa00e49c4894283430674368897112b60e940628956833f067436889710742256c1d28957073a257c0cd83310552258410e8477075e21d40cf835106da0eec4aa895d112e05bc43881f90f920b8a0cfc19d0da225c41d28957073a257c0cd83a112b621d419882a912c208741d78241047a08fc0cf895d0342461c74b91bd065a07e20d0c331075e08f411f81a103f20cbc1959188834308f411f8e7106523a620cfc19d0da225c41d28957073a257c0cd83a112b621d44b0821d06620ebc120823d0b2e0d1c4b3816d0b4207e20cec19d074a264423b86d1033a0e841ce83a50042005406581a1033e0e744d3819b0bb617242eb85d127aa26ca0cfc4770da206741d0839d074a008400a80cb0342067c19880bd05be0e0c44f882f1dd211fc4e54383a7da0eec3fb899906aa25e216fc0bd033a0e94010801501960cc411f8fd48343067c19880d9075e090411e823f12b226b44c789c7017a0aa443a8d9f210641f40fc832f02da27344de419f844e086c4c7419d8da20674113821b13b20e7c4c9419d8da226dc23b85c90bae067c4e887bb07360e541c189ff132606744db80bd13b20cc406c82df127201d43de889f108a06823dec23d27da0eec3fb835113de281a16fc9ff132606744db80bd1056210c0d0c56d0385067e36889b70662036423b82a9130e066c0d0819f13260e7c4ec82df105220b4438889d05c61ef49f642df873e276419882a912a603641198a052976225c44c887110d60b7c06094b902060b4401780532bf1261e19880d910ea261c2ce8a04930f0cc41d78241047a07e40b68987139a271243ac331055221d444882e30f8650c24c3c16f130d25667f189a88da311dc4ac962d0da21e4485385db0b92175c2e8823f1ada26ccadf89a88da3007411e801506ea1b424acc791047e256cb16967e820f02f40834477803a00544ca8959011611dc2474959932a25641988021047e00541ce83a5132e032c8408988abf3205442c89e088ef11dc4cd55ef888a47c2adfc47f17fd56ee3988766870719ec1c1497392e601e44ca5595847a0a7c3af829a8cd71a2433553e18946146a83cc68920f126c64d387bb13614f563fe93e097ff15dc9e94bf797ee4f54543852717fd33d60378cf4ab131c1c25484fcaa1b15dc4c0541f817a507aa6dd34303d152c6058865f0585529e34386711a0d525607a8026a8471fc43399422a90b128ca5685872b2951ee16984692c550006000800702ad4e3601e828b271a4e72597c04528f1294e5298b2f165551e605194788cd7087c335546b8fba1f443b2546989da4e4aa1ac6392d0541e62bb9078a8231b8427793909e43184c11e85f70eb64b5caf1865d0bb937960168de48c2b1854a08497f92fe3c8287dc97f21f543de4bf90f6a45b25fc916470192fe1c0291ac97f24694ede4bf9494847325fc11c466592fe1992085c97f021549364bf924c8e0725fc38143d392fe0f4a9d3c97f296124a64bf89288f0b25fc3c2441392fe104a490c97f124143164bf90c4836725fc0d9452192fe14829c7c97f271d4d664bf946aa68725fca34529392fe4a4a94cc97f25314ce64bf95bea66725fcb1c532f92fe58ba5acc97f16b14c764bf931c834f25fc0d34cd992fe336298fc97f2bf1008e4bf80229a3325fc68c48f992fe23e298bc97f2a194bde4bf931ea5e725fca3d4a7792fe29da954c97f274d2a7e4bf8a9ea4fb25fc93e493192fe24c294fc97f26b149064bf932ea46f25fc99c51a192fe4aa2341c97f0d05447e4bf929e804f25fc01345dd92fe1772445d4350f350cce44d8897110a222c199506f807241a636a95189fc70e844db49758bb617242eb85d112e92546120823d06de4df24a7d069059a449a4a5c94b129e4cfc4a84f97847e41ba7cad6311f9d3e4e1be835b28550e5e13e8015003a02441cb496d848e398c1438e3c92cb1cc413049638fb21b221cbc96d12c60e944b283968c470d843114f8f8d125212463c46f118d3dc63c095ee9ea30dbc91b4ad395a638ca1fac0f507e93cce34a967c9e1f17cc7f14ee5900e4c2a6dac22b1b693b1605294a49b2b1a5c6ca4e0f83e6383a72ac1f31d8936f60f98f329ae707cc6b94c7583e63e525eec1f31f2528060f98f0e93f307cc72a49f783e636f24fac1f31f2d27ce0f98f7093e307cc7c749d583e63d4202bc59f00ad274e63a947c8ef70ee43bd49cf8cb24bca4e1c28f2341185e30b93b69103) (ReplayFast.packedGroup 6 0x253671d8de11c8e252e0c689ea8b6f169c2d28df2891f0aac7688603091e3d2471584c51c163eba247c60305563b4426d84c71bfe382c79c40dd8fa61f7c226893901ba3834426444d8b4e080e80d80df8a4614c456340dd88f2084c101884d01ba02d406f811b089a28d41bc8acb00f22e82226c2ab0b4e248c08ec3770203324c2958ab681bf02d410985a7040611bc080811d146a28cc2958a0c81bb03742c98213040616a42db848f08de113406f811d145d123e24793c51d65123e6d7848f1b7d037e2d285a9278a037a06ec5a70b5203722dbc03107ae11e4426875f06571d042d385a51dc616dc36a86d3065524e62d386d99996331c2958ac48b2733f475c448f8426080c2d493c50db111e62c98d5f1c820aac76885a71272123c7138479158e3c5c67e8fb6865b0aac76887d30b4e1f7c71384e90659164e2c98df8929300bc1408b8a88f33b5c02c847913b9164e1558ed10fa6169c3ef89490a4a164c3b3494985563b4427c89398fa6169c3ef8767288521fe3b3884c90f736346bc84cf1ac9208e43d82ab1da2169c2d2964d0a491dce1f7881f1046203441c8773058e33f4702487b8b4e1c5ca214875904620e41634861904e3792426c5a728851d1e6b293251b1916de75993251dc5166e2d385a51ab224646bc453d90f61dca23cd30d026700bc0298281010104c669786d30556166c2db882900aa14f424e83eb0a7201f43a381310266036c23c822926ce16c2415ca11141e14a450948299cb6142c2db48159cb635846f047bd8c2618fa257cce9095e2b423ddc50d1ea916b62d68ce08ee7142c98846ed8caa1ecc33d46d1806a5462342c5f11835159636986d50aca396a2b7c5a70b4a3bfc48c8faa8acb3fe471d432b86563aa2257c52b19b5123e0c6818f1abd11de1288da50512351a1c1c41d1b890cce2d38524865b1d9c292432b92323b2a17dd3c50ec50b7e2e985c50cf90aae15582df0b520cac210842720aa0bec155832b05be16a4244842f08420cb217dc2ab05be16a424482fa855716942d4888d05561052195c2df0b520cac798843320a50cae16f85a909120bec7b99017087636ea17cc5fd0cf90b7e16f85a90b4a0be420a8ebe85bf16a42d282f9082a1084217842d084e0cac19986bb05be4f147a243338fc61f4c19986c68657109c21784210fc61f4c3618eb30b52405c1958dbe86673cd4196d0171b7d0be617c85cb0ba6175c954832d0b4a15dc2b18ce2865f003c77d432d85f2172c2eb85d32552169466e856b19d10cae7eb848a860730b42bb8c3285f31f4c15582df05f20c0c7c384271e890c0e21f842d1e610bee17d8439085a3dca17dcf8708423e6217cc5c30bae174c9e290c485bf0b7c6eb842f1f0d0b7e222842d1b750aae2e185a50b524d1c20b92e905563d142228dae855710fc2208dd684ab158c4c042438fba1f4434d8697046704243b3422195b225b20d0c31f095d067e2399414833b4efca79827682a315dc49141098e2a1c142ee40e186a259ac1ad40dd997e32f42958ac281870a74049409b8be600f4267809a811722a4453890312124ada00ec1090342038400e839512f100760ce819f0182067400e83310556068408480dd044208cc0a88242803b030c13e8241003a08f400a918f227a022c9d942438342067408480c3004208f411f80150486032c1cd8978848741b483f906304fe0c74a1542338342067408480c3004208f411f801512f20e6c065906d20fe427c13f831f2855054609680c306620084119823d002a1b54181887d10fe20ec12a80cb03ce06e40a88155048613948a54255a0da41fc1228255109908864a689530f760e6c4a541a1833a030c0cf80dd04fa007400a80790116123a0cec109033e03744db89a713620e6c1ca898b135202fc99f410981860cc40cf827d004208fc00a81090372032c84089730662030c00a827d003a08f40ce82530341067611f83310186067c0848021002a06e4065908101ba0dfc1d3827d003a08f44d2836b01161bb2084c0c30662067c13e801d047e0054110810905be0aa40ce42df937e262a084c0c3033e0424110c331047e01e41108281277a25d2110c331047a08fc8c282a912e90426061827d003a08f400a81090343022c8044109818609f400e80150212022c7f9410981860cc40cf822704fa090400e823f002a09fc1dd889f0116404c81082a9070204220cfc0e101ba25c41988021047e00544ad82a912be1eec1cd839512d2255c06589610ee615bc923868481c3030c13e801d047a08fc00a819e81bb0374061827d0662007411e823f002a0e741d2898b0342263206ec0c3004208f400a81b907420e74065967101ba066c4d6895f134e159407094b320fe20b413f964481bb030c13e8331003a08f411f8015073a03744ad895f03430aa40cfd18522660a040cec08b202503763c883a1073a037441780210372005406580c3066208f406c80bf0339042619880d9105e0ebc120823d04a60a044ba89a50212165c0f99499135d0676836940f20fd038619880d9004206e400a80cb018608f44d38565296624e4140907e81bb00840dc80150196030c198823d113e037406c80e1296602f443a907f138e09fc1dd40e192b208844ba40dd913e2244198895b12c203744af40c386621b440ce897107420e741d2896112be))) (q (ReplayFast.packedGroup 6 0x43fa3f1c00b2205154e00585528fbf002c91747d38016432a3ddc00b21ed1dce00595c28edb002cb3b45d9801617623a3c00b28051b9e00591248d83002cae4462580165872301c00b2bc516fe005928a8b6f002c9eb45af801644aa2d4c00b2c6d169e0058af88b4b002c6e0459b80161b9a2c9c00b299915be00592f6828f002c0a3456580164bca2a2c00b26bd0bae00582ea8a1b002c968448f801624ca23cc00b272911de0058c0a88e3002c9ab445380164a7a226c00b25ad107600592e2878f002c98d433380164b2a196c00b0fcd0856005821486570874b3693a085e72af42918ab885570aac1798baf0a562eb2179c53120850aae5378a710a4629ca109d3390ecd04765cc8b7317422e142388b9e81bf002c67a83fc80b30e2c182876c80af00fc68f400b8016015c20f8ebf0016015c21b8435111a40fc6eb405780160f5c1558ed1023a037c2858059065a3b2c713848f00ae00ec195884c80af002c1eb82ab1da23b2c713848f1c16113402b87e30426169c6c98e2b0b6e00dc36a93250e8214a43a68df9078e0a64b478c57235e378c12982f318590cb608e80df0a163e4406f800b05563b447138e0b1ff23e6c7788e110daa27ac2968aac80b3037c00583d705563b4476b832d00b2389c705848f1bda3bd44538909083a0aac76880591c1637b43e987df1c4e1d8c0058ed70bca0ccc06f441d80ae0aac76885a70b4a045423b80d11092566a02cc32d0016047406f850b07ae015c1558ed10fa6169c3ef8f91022a03440f18ded0c0601643b185030a490cb608e80df0a160aac768832d1bda10747058dc4865b002c08e80df0a160cb402c8ed71dea22a4481847908a639bc3a4874688a7002c77a88ad10b64bbc771800b023a3bd445389091152240c2f280df0a161d2496d8dcf0f761e446bd856e80b33b5c1558ed11c4e01642298e5a88f30aac7688dc51c4e3fe46ed8dcf1b510cce9bb833288ef002c1eb860300761794286805705563b442d28b790b2a1a8c0dc86250a5a16fa08ec5931dae2bcc23c811d08ed11e680c805688ef3934229c00b0506359a226c81d00ad047600583d705563b4424784c508f1037e2d38cd50b4e510c3e985a70fbe04743b380df0e2e331a1c1c065052e501a08ec5a7023a1134663411d86de3f847ef80570fa6169c3ef87170ec65a3c08e82ab0fc6084c2d387fd045616c447782f3118a2f64614432d80160f5c1558ed1091e13143018e270705002e196805726f60cb422980572032208c65b8ed708ee3e6c7a98f990a8a3e442f1800a8a8b0cb41558ed10b4a13a42c783a50b2111de1968057196e1f4c41187df0ec61f8c22986c11dae16a423b86a71f861d24a5a8c4488ef0cb402b8cb70fa6208c3ef87630fc6114c3608ed7203216a467c87491eda3f0c2118f8b1ffe3c042858fae88a7015c02185a9196e27ec24443c78b4e0dbca21432d9046015c3e985a70fbe16942d488651e5a510c3b3876305323444544836f2d1e39f4229832d158e2a84536850b04a63ce41e38a9288a71f4c41187df0b4e510c3b180570ece0dbcb478e7d05322a2468885a910ca3cb42d28cd518ae2e8428582531e7230b41e3c4bf274617342e2863e865b0dbc3f182130b4e14ac5ce8c5504a60bcc614413198ae094c61640dd8a52576c1298c5480af0cb402b83c71ac9015e19680dd06a20aac76887d30b4e1f7c1eb81311b1a1d9c3a6852508a6382c02b4131826200f419680dd08ee09fc73082ab1da2389c6bc84c52a22229445688cb107a143c1638d590636350223bc32d02620aac76885451a720f1c6b290391ace110c23b8d40878f0aac76885af065a03741a887d30b4e1f7c6c68767078e14922a2c32d05563b4481f8d710a8a3594aa4901f078e36322a2c32d02620aac76883d72072359c6a0842908ef123c80a8d8888a70cb46c68d7910f61b4c2cd432d8fbe03741a887d3065a21fa04dc6d301350cb61558ed11c4e0374098828b005e114c23b84c109ea359c196447781ba0d441558ed10b4e1f7c2d28476865b3ce419688751bfd114e06e835105563b442d387df0b4a1512196c3ef1bf6114a098c0dd06a20aac76885a70fbe16940988de1065a151627c84778a4a49242c7432d826237846a380dd06a20aac76887d30b4e1f7c3b38e6f0a4a29042b2874d09ee31dc72341319a8e0aac768814d02620cb47138ff9129a39ba196cd4701ba064c09884771dae180c723802d029a396c40a812f15561dcc41a85b510521512098cd47005a03740c9835105563b442d3832d1cb613241638835106e2034465882111b20fbc09888291cde13d456d47478aca2ab223cce271eb111de1558ed11c8e17945558e5b1c4e3fe473789eb1c750cce1558ed115563e447138ff91f3627ac77840dd88f203744a984770666350426f89388667351c2f886f108ee0aac7688e0b1af21b4c26383330df6249c42d859b1a8e0aac768901f200e34e49778d888b37351c6b2803d0e8d0cce3a0833288ef254c18e80579a8e130437883c71aca00f4a8888a91206229443b88ad1a5a350428184930b361b544f5874700ae40f21e3cd470be213041558ed109ee13a46a08d7900721b4c09783c7093a142c6b58e6119fa3b5c286874908ee51621e3c4c105563b442d288d5119620f448f92e1078e10124a9c31f1b19) (q (ReplayFast.packedGroup 6 0x2e842988b9a9ea7530c67a953901ce08527a4d3390ec53d160338f3990023b5c1964f35818e429c9ac49d9853a09843f089d89e63107c85d4f2d90061c54382871118364312790c7e30cf53c5e06393589d9719747654f0195e2510a77fd31d0d06085277dc78d25693bde36080d29de30ed4102820d2b3a1eeca628eb89dd333d4a898ecb042a0cfc1964ee3a55e0a7c00789d69daf18541ff873525513b46976868a9d970e441604ebf8c4a4e4275cc393074d3ace14f82a504a20db412385be9d532004ac64e998402084408d4e9788a244b273ece6f0d4a36fc1c94e71873a0a7c3528e3904f539be1d38e812cd5258e3e689629cc320142d44e5d8a0e149272dcec5071e1eba0dbce410d8206da726c22d03d1391e2e192ae8f5f11e42df47a58f4a1eba713c62703fe389a720c117021e085271dcf3d07364a5a71cc36d054938ae3138fa11e7a08b4713d5130b9616fa708c5e727cd383633a88010cee1e8c705c737065923de1db82ef258601a46eb43c580d209e21b8c805078a0dc447b85a89c0b20141964dffa9aa060a4ddc03b13750d368d2834c9bf304248384df38e660dbc8704ded8ffe16a26f1c69505b20cc41db880326720cb26f0c84b1bb754d4b034dd788f209e26e2c33d0659370618883929b7f19446ddc7870bb935aea3087390bb9016602c8d6a9a8317142fd8d40995758ccb034ca386465852179c2f3158a327c2958ca285e70bcc2988527195532ce15b94fc957b312c55e8cb29b5f311c64d925d156d36a62fe8f8c894b1bbc0a384a503053446a30839d1a2136963d183911d0112b616c8331076e0adc1c88027065a052c25384ad0e7d364e28385030b2a128ca214d8da8360e4c6c4c78b0bb935ee0c9818f1fd535e60a393908f5f1ebc1964d718ed2581a652c38f039e0e9a62fcca515be0d5462f482b828e079c280473b8c2a0ff239bc73b0e6e177205dc0bb10550f8e38b83e29ad70b142e9830e9acb196c1964d6185b20cc41c582b902120c926afc65f270604249944d59a8c22b026a3d35910f2174c39f475d85b20cc41db82b9071e177410a946103051d5e3ab875d065935061928059061e007c70e4d398caa1772697d3f501d6099c13482d906620adc02c911f02c20c92696c059064934461db82e719ea387410a801f030533f6aa0850299f30cb41c9859b0e7d336616c8331076e0b143418cd899eb0e3c0568e1c99b30e3c10a4cbd873a4e0a080c101192d32163d187ad065931561ce867e989b326462c8ceb11022b3255ec35d1579164e35f810f022e0cb4069873f0d06164a622c0172b0525c6037897098530804108812281f302a407c4c1f840a4c743b94c1b8fc61a0260bd11f11f202ca54ccc1706aa2a62605c7d50fca1b0a5ecc5032c0d2eb6340877d0bb915d666585751669285606280c114292e7e05e8b26973b1f8c3ef86809733186c91f434384a2091c2cd83430fc617725c5c0a70832034c2e5934516892de639e81810d824c5a5a2c251048e08548d085be962709e49a191a104292be63eb87cd0ec92bce0ee81d10429033e067900501a52b0e08b8ac295b71a0c4d8486189ba063475a8fed115a001c430450d814a1434a104ad98cfa43f4340444f824e113a561c045105251e44a6450d814a14340ea806d0add2ae60c18214955317ec40a86809527537416249cda8c24aa240ac677100220543cf89cc94e317f43404a53a672114a045c74909b6022c77e4a41808e033a519c5450119284e14f86a504f528461188120941f0db4ac24a0780a6182472e4a05983e2a4c1b18c3093ff200c8b786c893f717d471c863a93df0424a3549d98c72200c9b792ab13af11e413d49d18d82033a4e6c4790bb9272e31c89c784c21da42fd9338938b0ecc1ce8391101216924e0d145229610bc83649bfa432480c217909c937b17b41679527025e425a4dccc852419156e0d9855a936f1e8c2d249b3802e114a4bdc201042204824bbc97713ae25ec1ae89bc8aaf1e142ab49b18282060a282c5052a820c923bdc77b14a507b66268aa903d926be58991fa935b452c8da82cb243126a62f88ef8934f540c8f149a58d06146a4ccc241263e447c0a082149327594c29b499191b614da4c7c7312a9d1c0e381821293170b0c4c59626931b005c1d3498ba9860b0cae285cb1dee18fa4c4cb9d174214ac5364987a12a451c16491b292f327041d34975a1e641bc8e849738766343419641b1836206b401349718a2e51ca4b7c5f52a7d25b6277955c92d3169ca6a4967863a359c273872892c3423c8f5842523d1257e4af86c5278a32dc08f495fa02e17f4b30495da4d2256e58f920312b3107c8f84957890e4b4a4aacba314322e84a3e8b448f1310343c4964b08d9254e2fc8640929b01b4034821492730a3c6b349338be64eba477c4e71acd23162f793b8911b139c45193691c5904c61db83b50262091a3e9c695100e0ec4118966b01d64e8c3e982150dce44543d485c10b9611e43d186808fa74fc4b358695100e0ec41c780ad0fa6387416293b50eb2589a43fc3790ed121ee82788758ce24a9a426d151106f487c1479034906b0db466c4829822e15ba411c7dd0c32260c1fe48219042064c0c690cc90433fdc0c78fd88017002c67a481d80163c8230ac00b0c29205600596888577002c15d47e78016) (ReplayFast.packedGroup 6 0x59e495444a5823e1af435d953929863b2c00c836d13ae0a7a067c059015a0a4c9d18087019e52c413e831f12be459cb1d896712c1033e32a94c3003e3b2ca9c823f0d7a1ad408c937b065a3d4c77481830e6a1ce428a85dd0bf60c745ec40ad815a0a9405680590caa08fc04380cf01d64e8c34a8f3304d2129487e8121045a39bc15b8ad9223e35040b08caa894b016406786950caa4e8c11f95391552046435e826901d63ccc04384a51f1a3504199850502ce581a282d3a30d2a02247378d2f02d5129634a9539047e1e8c68892a8819f021c0568059053a1954a518ecb2a7208fc067959d092e09ec8ae89d6892f0d2c82a87cf0fba4a92067cecb2a721af435a811913ae0cb41a28f52815b016432a9539047e18d43178d550d721acc2ee811f052e24b4765967880b302b49d18059052a1b1424b826701d6045c9678bc1014a09a411f80cf019253f2067cf330d2a1ea4188831f076e1b0c4008ca5042a2f04762823f1d02381c15c80470c021774252960680b302b49d184970a0a0a9405693a30c6a125c28280a504d208fc02c930b200a200473782b9071617740678045064a1c2cb034059892e3b1405280ad2746099c13480eb1e661a541db823f022e1afc19680590736351a02cc6bf015a0edc24b93a304ce03ac41481170c6a3ccc76280a504d21a5422a875d00b23e1c7374505852e1ac224bc0ad2746125c14a82930d8a2f0486792cf2bd1125eb3580ad01d64e8c13382691e661a541db8497023e433c79e8487259e205c15286350d7e269cb0386dd0ef65954062909d0852423a24bc0ad01d64e8c1348f33047e022414b86c5233e2f04967881719663aa45e0919f1e3a581c7378167134e510c3a8954f0a0a307a056cfe10b261b140568d0f2a5e1ac408b85cb071e3aca056c5930d8a11bc60580ad2962212c7658ea9063a0c7c94a8f1d2c0e1d24a2184970736366480d8d330ac231f46188ce10a92330a24bd44329623b2c740838f284e165424b96249a7717b469d4979a04240d47b6902c8b2725e4a97838f1a1e174cabf80a52a7602b414c94b110963b2c11f85932b3e1b1c7ac90868b2718bc35f93c51c820cb419f873f0b261454022831f17b125e605682991d323b2c990811f0d7e581c7d090cf0c6a52c4425823f28860c7418f8311203641844bc92af001e00447e782bf0a364f841ce84e92c4a2d565aa968692f34a5419694430e7a581c260827d210231043c88fdb2602215c4818685001b422c00691d0815b02b44bc86b10549307e394818f159d25e605686c5181608fc1528f1d053a269c08c8c1f2962212cb158ecb0ea2510caf384951d520e6ca1384970ef616540629098815b02b450194b112f232dc4d38be10d7e1adc08881192c0e13044258cb720b609f4a2195e71dfe0c8c0b3929518821dec737874d0f221bfc493885b1fb603149ce908e92f318d40568a030c5e52c44258ecb047e0a6c08f8fa11d324c844bc827b0d7e38ac24a801907c20e7416185d31fae509c84449bd82263f8a4bcc29b2c56579a056d4b1109638ec65b905b04fa396c4d396072886579c2608be10d7e1adc08881191dfe0b0415f85d3003e02b418783250e3a39bc4bc81b909d61ca40c781551072215c7ed939d137a47c277fc0890c5e18d411f83b3078e3bfc15e89209cb7022411f953b014a54bc089810d1dfe510a71dc62f0c6a0a6ca58884b2c56421c72d90cf1c76581ca2195e727c209ec24a800f073a4abc844c5950f95396e313823f2afe54bc1c786c7078e045c72083451cb5421e3e786bf2b3e57a2841c18f03263f72840d0810f95406e116901aa10318bc31a85990b2a3f54a138fd6a0fb34c4570506b8c5e1acc35d85f5003a17745178653257d415639b834aa0a738741ce8f8ca09f40f4a30504b8c063972821c0ad21b140fe16296110c2603ba81ec6350c5e1f5c94983c7074d407e7ec829a9b8337041d3501b87361dca80cc4a70a3526de4db95b6962708b40e780c90b4e2c4a80ad6030b293ffe3f18b28936f26dc9a84ff98b4a4cd27e0c3b727e24e8c34a8ec5014a184c70394d5007e09e47e086bf065a16a41a2962721b239027e0d30b2b3e1f3c4008fc09fef18b44b98453074d3fb692581fa9fd717d4b138641136e1a027f1c10d0666447a7f0c807161114ce2f785f30a66460a6c4c3930f0e36227efc0a708d93f6630985be9faf177439f848f078e39ba7eac6030c4a140a376c65527ee1bb499c87ad0ecd1d1e2fa95d71a9a1eb43d1874682b7062c0ad4fc39a1e18827e0c34b1f6f0c141d3498d872626327d7c73124913eae05292ff2a5d3e6e174829a9f330c4418e814a9f2f1f743e887669ee7042c0ac81469b771844b1449cd8d721aeca6a94190c6a18bc61481fb1ee624b414d94c50622273473e43c787660cb41e38dba9b7f522473749cda526273267cc6bb03f630a4acf89690d7218d431786391ee633e43348e6f27ea24c433a89d70e6e107267ccdbf073a3e3473e830519f13dce35c86350c5e3dcc737893113993dce6df8f7308393e4614a892d2a5e4f1405a8635283239bc18f831d252620047b8815912ae0cb47c5d3470cc224827c3d61f06493dce490873d04f60ae49f84f6da0963f04a8e4f5992d23f3a36ed2af07c200440098059294a0c9419686dd09de146c39f4f5594da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8fc4d3832506b605a40b0826f004d272e02c96271ada1ebc86782c30032501c9d88921934e0d1c1ad482980b2589c6b689210582579c81f47af822a35b43d78395090e0164a6e8829259e3d7c2e582c2905320a49d889a692cf537416147af822a35b402c81110f5e26344908bc112ce57a24c6c0590fa656d43d449679ada259c41489a692ef03bc1604967a9ba0df419d8e009243121c967875c9053579c1ad47afac4e2a4a3aec2c1057e172cadc4737a0fe42449888509288512962528acf15420d5c55b46b1aa7220a22c9c6750cee48dc70545498f461944340405980b218e43d780590a921ac4401837b0c7202240898115286650d48db94c51c461f942c98963202e44443ae46b1900618e435886c5261e4ed4152829f022e0dcc067454980b218e42a487ae8b271f7431c87251e5a51aa2a4c0870a924fc402c83790b2500863d987b70cea1cdc0108f6f0f95164e31c89d88a93152402c88030c7219542c9811f2b3a4f048db808729461f7434895fd04f655aa2c9c0590c72164c3d7c37905491cde40186771e91164e2a486b519ea54e402c8803010e046408882150b260dcc14993a31d96530c196801f0e62060a2c9c54900b2195411f89ca8a9301641bc86390a0b2f0413044978e0241c2067c251048e275c88b87ae80b31414067805927e2125c152829f0a9207ecacf86c50e6a094412389690d4a50022a4c505092e0a7c11e80cf00b24fc408781170a921af435a87370d4a164c15294d51ce23a0239bc251048e1cdcb0345498a0a125c14f84872c56033c08b805927e2510c2a4892104a2091c11e80c7039e03243418e4092430a9474083111df6185e2ca8b551359152640086c31b96570488b8616892f248406785050a9207ec24b863500b2259c34086510ca60dd480b875d8eba1c6a4b3c9210f6e033c80b854912ce031ca1c8f6f0e35259e49087b70f66141406786b3202e125c4e6831d1cb924862828549092e18bc06780592536567c61481fb0e761f3c40388012886370411693db0a3d1cee4af89570d8e1a3c951895c8a93125c06780592886581c1ba85490d7e4f1435b84870d760c7418f831121a218bc31a8e81283240f477d8f8b078d152635b86bb074a0e747c844978a0a1524acf81fb0536094412395a30c5e18d4067805927e2257c4b4827b0e761ae43598343092e19d43298e7d03ce1c6a39dc505053618bc02c93f104f61524acf8251048e568c067929b288618bc31a873d25da1cec49083051cdd248611680c916f11cee400848f12ae1cecad545498a0a0a6cad1966b0c5e18d4067805927e21aec243810f022e1adc35f94430a9240f42c9c0c7039e03245a2454984a2091c19689210e7a19844eb800f1715141602c80cf0a0a15241ba8089019e444402c85050a9204543628963021a044c04385930d921f5440090a71b82031c9ac94428b2704542c9475d83ce1edc6e045938d8a1a4c711901712c61cd438d81e71b81152608a810d0226022404387252cd60a74128824712c61b149f89111042a152440086a504f60d04778454984a2091c4b186c527e21b242c987bb06822632282c29900b24fc41c18f01019e152435986b9053259ac3178635022a1d7434086531096259c75585051d85259e34086510ba6429c04480cf2222405c0868113010e016419682150e7e3cd428a8e7d062e0c645ec475d8a921acc35c80cf202e0a6431786350f661edc3d18c3b0cea177436696791d5638cc76f8eaf1d9a00f43a6900e8a930a6402c93f10706033c08681150226022404395250c4259aca218af10a91169e40095fe8a9325dc282869312ae59443ea924101a5033e0678549023e1af424386bb1d3245e47d090cf00b24fc414f96070e6e58acb038c1f2886003c00c85a727c24b1c7b790888e6f08f43d987b70f4619d433b832d08f21cdc9548ee30c4a13f239ac801002e1b222a4c0590e6a261c2a480cf0eba2844a1d864f12be399c36e475d80b2259c2a4873512c639e43ae869322ae1b2411688011b811d764b380590e6a033c4af875c92cf152414e805927e2033c414873512c61c94538942b2cd6259c4c344a5894a38ba60fd4432bce2b66b14827a94e302240438e870d2603b434595851e8a1eec6df4967a9d253ec1b194bd19cd1cd6067848700b21cd49bd875d863a0c7c3ae48299d2653246d0475d8112510cb0385030a0e129c25187b710ce165485381a7182d1cd606786bd090e1524043805927e20a74b1595e70b270944123827b22b2275a2a4c0cf00b24fc414c83832cd650ac2c985488dbb258421b841f2125164e14c966b0c5e3554ace897b0d661ae431a8e871096455c23191cd0ca608b44bb904f0bb9152614c942b0c5e35544c3905b2bce1416a7494fb094b0d541b18c5a819f01646b640ada356478c166908c80b30a9c02c86632a7233d405680b5298a3b1416a93a304ca21b44378885113a033c25293a306a2094407585052662048c10b83bb1b5d141634a80eb0d7a3904196816d2c6a2a84256cc570a6a316a252c0ad00b2033c15280ad00b253149d180cf04d21a5411f8d55200a33e2067d4c501d6029432a808902263364a2140ad80b2195467a80ad019e047c86791790d7a129407593a304d209941338f3d1b4a0c74188850514e23a0402584ad2c0d141635e9539047e) (ReplayFast.packedGroup 6 0xdf402c80e129c5281e021966492bf05ec80c48a38b2a490c2c7460b84a6182a41ed09f22a20b248dd434d8e6e0d3239dc1150e511cde08a8fed022601644af8b8a8e530d3c39a434d80ae0d3435a869500b21a4c4af94dd2b8a573c58d434d8e52257c02b834f0d92200435290a7287656746f7805929ba1cdc2e185fb107a1cec1a680412bce376ca3d483d80ae01647c993992746530a39bc6a50d023e3486f940d140d1ca602b84870e6e17042ef85fb25f2579c02b848700b253747b7937b01c24e649d194c3139e581ca1584c1063a0c44394473780ae121c02c94dd1ede4dec35e86b1069e15241968c190d023e3435290df2886273cb038f5f281a1cf4b1184c101c250ac18e8311063e1ca6394803b07b22294456880d107a1cdc21580c5240a228c8e44c198f6e1f2a4edc37d18310d3e1a780570d76276c08f8c292b3e07ec35986b90bea01642a489690b520cb42388dd70e6259ac5bd913f1f8a262260fd33912e5302e8a391eb21d640e45ecd147233209fc8ed49db93b6044c02b90170d7601647f68b8b807e02d4a6e954501a650b42a249db93b6015c35d85f50d023e344af865316371b744c349db80ae1aec4bd834f0c5a1acc2fa86750f46294c20e823f0f1e261c74389da869f0d3c02b85f500b2589c3404b13a6a640921a7c3a500ae1aec35c8059069e30a47f5434f869e535402c954496035354af54a07869a3e4a4e7d08f22820b248d6434f80ae1aec4bd86b900b23faa02bc34f00ae1b1203dc02f00f521b60f0886c939b179c61549b5874e0c141c9498ba81644a2048c5e70121259e8e182cb22ed0246017809092a746841be42898512281a436c3171d711cee68f886c836306c41d34091851e42da02bc057100602441a7873a833b40140ce405781224f1402b468d86ca0d7c64d460b81ca1a344da405780ae182c8a7494f874e252e1888efa80af252c02b93f100b2184c048834f0339252e4a5860b00ae03ec3e996912339252e02b8b4f01220d3c02b80591396044caa28fed0a8921b6a6e91a10699182e02b860b086a1f4a305c057069e188202bc0592c4e02446878879274648542ef85f70bf2182c02b894b0a8710d48a04057869e3b9402c80912746015c8028251054e02d48f8903324420b541c58fc110da474418e88850daa2ce4879854318ed252e02c80912c4e343c43c93a3242a17dc2fc860b069e3b9402b900506fe252c017843523e60e2c7e091c7063a2ce4872818d04bd252e02c80912c4e343c43c93a3242a17dc2fc860b00ae10d4812460b869e3b9402c80912746015c80291eb241e40ac1c58fc123960c744a590ea872f019caa240ad815a33dc1458285129e400a137c3c90c1502461a78059023e35b404886332bb253744c5409192ce0d3c08f8d6d00b2589c1cb93a304e209bca21921512a60244a6e85f700820b141c58de113b1259e1a7811f1ada0164b4793a3072f047cb138966869f0d3c4e6839710530dbc4a88a70872f0d3c4e68733076a016435b922b105235b458980c70192073c72091a1072e266a414c9cd069e48ac40186b70b5218cc39983b500b208fc32e8d0d10f20b04b0882c504de004404888291fed27364e78117069e346c08a880308de01644e693b50d863aa48ba8451171a2e845ff8ba6939b273c08b834f1a36045402c80fb0d6e4f1458093f1270a272c5bd95250ebe1d6462089cd16362c4c0f3843f13592c4e319880328323fda580c34f0c5a273c0878059047e54ec0528b01069e273c35b8d0f0cba54bc7d5804507652c069d195eb26122c4ca6a4a71900648d45e086c30eca1a3c08449cf9ada08fc1a7880308de016491a8a71219e20a45bc8b01276a1b0c13a89cf08a208c45bd875c96f352940778eca96031adc549834f00b211c4b358b7b134d29c61a78803047e48d402c9399274629c436194dd2b892b0e72382c295431c5caae4a71a746046408880590d6e29c2549cda11db20b3c7194a719d9629c41d994dd1c010ece1d9838b089a11c41924a7180820c74191951b012253742a2838f057d27662cb898dac56372a490d4432bce58ac2cb47af84ea34f4139475d971a2e8458186e78af2248a148c2c116020afa110c291044211e413a46178b2e510a1a7c34f0f5e016407d86e71d52302c3ae8bd727e22d3c30b8807073e1ea483d944329aa334c85e831d0a1211444d79465138600b486447d3963647c230bd4430fa6060472081cf074e06d430b475d8dce24843738bc10f5e121c02c95211a52579c967962b237e1d72373c34f0f5e121c02c80fb0d7e4f14b1392a30dce4fc44c6839f20f6535418f94071882273458d8429228a40a46159196939b453c8ce8c2b206526364c6839b29aa501ca2187d303021cf48df49cb9d263b641658e32931b510cb0387d3030206841da81171c82073c22a83a71ee206da3e9c35b06fa5492373c0592c4e043c08b953b1a1e21e49d19215158617dc821838b0dce0c921a7cd6d0f5e121c02c87d317823aa41a78921872a26321a7cd6d1052433c6b683a7071657a4b15834f06fa2482414d0cf1d323cf4075901a8fa735b402c962710520e543e982c09053016435f87af1d3235b441483910b4a19042fb86b7065a0e2cb1384872c0e273416189cb00323f3a4e6cd6d071601649d182b7139a0cf41be49cd9ada)) (q (ReplayFast.packedGroup 6 0xb3c831436186c2404263bccfd0649316e28185070b1212fa61dd1f3238e450483790e4985310fc9044c1f8abe1574274859888430d3c93b90bf0856499a1a7c421069d306e60d909d27c6425260dcc1b23d6110c9064c1b887a10dc8f84abd957a476a60cca4f22592fae8b08f61249d2f9e6778ad106c6327255ed1e3086a47520dfc1bf15792f561aa8c5c978f294c380951a80af015c10a4145828a0852070c0e1260d10ee21d8a6e846718b4401823284ff091c13f8e3297733b645c5c4431b412a8e1af8353154508ce11c823296fb476c5bcd1d5086e42325b4c57f0b0634125b1c7f1286d2c166748b3b192e4dac2c1946f038925fe0988ba092fb1a0c28e468f8f0a509a24bc801246a1b0c347849684a730c41298c5a8e6f25f429889de8d23200c348470f8aee15e459846918d221b0a243cf7b1b8d0d3e1a792631e610086010897e840319dc40092a9246e5182010c20100421cdc010848710021c3a243c48712fd0fe6b15861115e20fe24cdcfcf20b650724c6c98d15e1121e1008021090e1cde31c8b64890f266c24385048ccb04640888214890f008439b8b05090e58ac11e86a510061992582c737047a266c3628d530e451cde39b863916091cde4cd8b05004208041518737090e1c944018a710d4a3d7c332473790061b2439b872513292d866b5832c8e1f153c3ae870f2b2d2c6e94c8470960f200c91a499b93362c16100802116c9266e1bc897e8ccb153c3ae80850e62199410787e292af3f1489f484b8d2a45d2414cf651fe51d96192860b873a0c3a2d3d3391e921e7c196448f929a09da100c20112fd0d3606380c9004d08062d3801704021ccc1da85a7091e0d34316863312a2294a2d3c34d0402200c01085a712ae182cb1583968c170804010836f15e21d722d3c6330e66200c1da8c1a869b08046f98201069a20a21cbcdcb0eb90d363998803076a0d32100c97f10060804010936d17b508064bf876507720084100846f0a9e1d743989485160d08063b2827d00422c6c9d1860b0a9e1d74387873125e25214319862d002e169c33a820129a6266a100c80110960e5c9d382010efa5182305c76528720084305476592fe1d940108b0508de266e1dc899a8ecb09f43b28b1b900608f4b2d93f10d2a576486f93c1254a307c81f4765a7460ee4010875d0a9e1c5c9788633100600843b2884b1e8e4b4a1cbd1571d0e0e5ca9e4a7b86be0d4c53d4b0592fe0e6c401802117de0ee41158bf5160a2f5423785ab29a61dd4a1e866325a5266e4cd8bef161a15e49894b0793362fbc5f6856326252c164cd8bef02a22fd2545c577151929960ae8163004d27be2fe8681255e1e04008925493372f6c1af8a8092ff0084a12476597b6182e5e38bcb17de182c5f3475d95022fac5f746918d1e1a446fc4285848e1d74142827f1a8514a62948b688ebb091c6ad82811c790d861b08be306be2a2a1b0c36106ca29fa0d8d34303611cee5b18a6506aa2d8239bc68f0d2227ba346c25104ea11e612384788a9f2a04ad48bee88ef1a3455b8361159d0d3e933926321610886529939e81c32e9c5d0857b1605033e2b1857916090166191815880af06cc823402180420384401936c8043033c02b80211aa61a9485380e110060d3c02c873708ee1ad4087854f0ed24dbc3b5922d0b521cc411089888a9f0084067847701c20d3c18f835100ae405c23788030ec64bc43f08733063a2ce439d854f0a0e140c72081e7028637fa39dcccb19a2054464847378e6e033a23bc34f01c2015c0108d53214e11da391c8031bde25fc2fd876488ef200c23b40cf80ae008435280e110060d3c02c80cf22f21c8c2fe8da90a924fc42d482751d321144196873113111c8e067802101c20d3c02c899b03fa08b41d38f510e7611bc3918b7b29a21d72391c0570e76121c23780e1133607f4010822d074e3d441008217019e45e43528803069e01641a8831f0eba11441288aef27e2437cb0d8b790f960cb42b092f10e4604041dd93d31136315c565888528a92ae65398b9106aa2dfa4cdc0cf00ae008435280e1069e016439d84871d323e84867811b01be03a4075808504ee1d0e22889888e77033c08f443b971e0d545be44218876108421990ac8e6b0ccc0b5454f8a0e140c0e9854f0b291ca62a28ab8819f015c010834f01c2200c0678d53214e11de6f794e712fd033e02b802101c2200c1a786b1019e0d363f19680819f015c243805929ba3dbc9bd846f01c2200c3eb87330e6211dc9d194c3019e0d4408089892c420eec44b88710f9615849e98c57197e30b412993cc819f2deca1540218e520d3401080b500ae19dc07087a30cea378c3d98803069e016435a8117202e37b406784510e6a1d947f7832c8e6b266c99c434d8e7600861a680570f6603841a780211bde1dda010c05726f603841a7848700410d3602b87a301c245e46f686770cea378c401834f00b23a64196872f267209d4228899a833b2ee42b68b0681c3067407088072ae5067658d80e1076a0d341a780570cc60164228874329a20cec5c5811f03f61cd405a89690d4a09dc0ce93f115760a9c16a886f113a0eeca224b8b869e0d3458d874329a203842288339090e248258dc05922591c86301872081c30d341a780e100ae2c6c02c82f10d4a09d474b4b1b874203861a6834f00b2) (q (ReplayFast.packedGroup 6 0x231c85a926b087a42c21a7c34f084225545104e5d8fc619e25d9c6710a8929765a6852714b92e3e2f89284943b28745d98b8f2b7e2eba72dcdd308d1255622090b88a8b031416a41d383be074c10a42718a8a0ed41d8827116f63aaa138c5451c6609c4aa280670126045476182470fca0ed41d8802101f60df43a08e5b196e3b4c14189549cb738cc05a8eaf030e056401e8ea706423b7c36a9325201e133c7668a911d8d38be71791e095132a24b034545812609c4aa2811324961512726c1e11ee9262e4c5919c936f535c2fa89b70f5a19ea6c6c22520f106b60d68d8c9c8f076c0e78214828b0ed4a4d81418282051271ec3a11c77008433f4e2f8d4e478a715c1ab0b123932650c5fb0fc6454a574cae9194129e65d9853114f137fe70b85d3206d37e630491949b5f36bc84795ef23d936be6d7843f088242726d7d2191acb110c84c4d61871635b225fd5350a06174c20684be95472a8cb2a46578cae196c23894d697ef475426e90e297a33c2c2834bc98cae35925b3cb6726812da625886f696cf152c5c144b98a9612e2552cdaf007600dc8314a21a15e10bc9304a11a90e11fc23e8a2090cb18ac2f38b668bb32194aaf869b13050bae2ec911505d5281e2d48dd68e1b1c3422949dbabd2579c3e787d71bad1ca680a850284e3276c049872904e2010c5038a1129ea543ca6e8d1f00c6170cb498085058635b43ae4a1193b6024c3948271140e32dc5b4842502222a8483894ee93b7024c1388a0716d2276ca7a94dd2a1e170c03194771422106c544d3e128852846088804309122f4467049db812609c40218a07196e4eb45448d1f2bce44b450889da8e772f24a5844258e762a94212909c954b10f421190928e7742548fe84312419109621292028e534dec13843838af22d021b0c7c3287909c66fc94dd06c22a8cb2a8e270e522a5c049811917ee346c5b48aa5194610641c18d6d296209c483a4383872e1cea138d68f1a3e0e0c1388041279e35846594aa5a44e1da438b8aa49bf32da43948df917ed084e10986789bf319fc3888de30ed130ee870867e97ef1ca45fb8a9715465954a128d6d29d611da5fbcb690c861ca41b0846f0cfe0e845fb86530cfa17ec6e3847719ce326c8ea908d0882248a5fbc4770c4d1ca618f831d0e5125d6042875c8e531ca45fb836f0e822a8cb2a897529ba024c5b48ca32d1e54d4b4985570a9d2fde18f8b690e522a8cb2a8df901260c7459c95e706fa0bc41d094b110f635b461d91f08e532da47158dff06c22fdca6e809324aa194c08c811108de2a2433f93270ffe0ddc1b783510ec61f84398872925221554080831d1706140c66586e7168538ae5b48df90cfe0e849d84df986c253746fc8aa32caa389e22b95931ebd37e61b094dd244a2fde5b492fb0f950d865fb80932b3a25eca6e86dd18363dbc73c8a5b04622da41b04bf78126537436e8c1b1ede194c9d68e2717ee51f4680869b1bf12fde36e8c1b1c4e024c4bd8b690f1e2fda713c0932b3a25eca6e86dd18363dbc73c8a5b04620df4af380932b3a25eca6e86dd18363dbc73c8a5b04620df45b4915b17ef4de4642867e96fb07fc2364aa58e0a2df46b694b115820c8c83a8aa504e210ea5bec73b1b962fda1b0d3270cfe389c5be80b106c1084e38887ff0425389e33f86dd16fa3dbc9938e2729860d8671583611be61cea715c9cf130e10dc21987b72131389e1ce94909877559c8a74aa39876518c84e4975863e0c445518974987710a47134975967230ec4ba84432ace41b2551caa31e39389e218908e9c4729b45d08b03174e52845c24cb3a79e4e0c91c4a7b8e6632ca39dca7b0e7536a601e8da887c7489c1f1876886a70d4c21d4ca38b96170c31f4aa5994a137463e435385e60aac553835f06a6148c5524bc9a996205a53dca7b17920d6453f4c499f6e0c92574cc4915d22bda624c527207525d68a7897524412ab63ec80171b812a8e59c8c7d252a329455685b918fa329401d8c7d252a32946a0932525b61b5433791d0942323e450846ef8fb21bbc011426f9ada509204bc6d5025a025c325826e8aaf52c46b644a98952155a52bc57b14ad10ee21d8aa318920d64562413d827a328a705d08d23ca47547b491c48b4f1ffc2d34b47ad0a43225a1cb47168614ac52b4ad595aa47fc26f921a9c031ac46424dff8e2219fa6f1c5f50c7e172c5944de18b5e2ca26e3c70923c21d248f24dbf804611aa6d7d08f006643926d4c03720d936961a0832488ef11dc8424d6b911a44f26add1db23aa107c8ec4d478ba659d26a1c0171909199e333800c8d23008400e86909a8317947dd83d88c4f4764846842b23a91436313850c92e7200c4b94d3d88e6529a697c56b284534a667c90fa9987088c661434f88de0d3a4f7c65313dd34461738e26988b0084622488d80762232686c5872b111bae37593b699fb33e493e427f84fe3aaa3c4c6970f1133e6a9b801c99ef152c27485c30836007c2e284bc99eb19dc33a8021003a177223cc25108f107061af81c099c327b4a7e4afd89a62bf2661c6891db9238601091708577008447040a981520aea2d7c64f0b5d32ceac093169957432486e82c920c52da6010809292c353845b48b468dbb1b744b091fd085642525b7d2ed04e2551a294c52916dd32968a091f1059e423a63ed0c921e6) (ReplayFast.packedGroup 6 0x1f8c1428f5482c31d5440181611ada2a4c29341618d621f8a065c02b0ed2200c3b3873113121cb47cb928d0b520084319862d2a3602b41098dd704ea49e403488f71a522b04aec9239091502b601580ad0e2e032c0a7c2610e62293c15540cb8056008400e80ad1d56200c3aa82330fc6149ca9240ad815a00ac3b488030ece1cc44c4872d1f2e4a342d48021003a08cc316951b019605841928957100616a43168dd7001e006c0c8814e82c32624316880312ae375c007816b0396075c4a640cb804233d41d281610eca004c00f80cb134d0586010907d134d02b601588030ece1cc44c480ad10061d9c3968f97251a16a4010801d0ed208cc319862d2a3605841928169072a31dc1878013255d05a6192814f2bd6255a0a7c01b029e0e6c1874161900616a4316816102ce05a40a789570323200c2d486330c5a091413a8a771a52269a0a7c3a712ae00846eb827522460ae4a1540ad90061d9c39687690c5a008467a83a501a2269a015c02b032101de5288945149900ae32181c100ee053c0d18285042608f4309802b06460c6438b87110212420c2938b4f15ce0a2c105914f15d219bc9a48aec8057068c03b80ad04264a347cb802b048b2014ad085a90af900ae7cb81a300ee02b41098613047a0a141228325210600ac0f381db039e2b544a68ea904f2366c1838027008e141c562402b9f2e4a3431e83a7189210ec994802a848b3e5c94682130c26280c122463d9bda2c022bed5eb270a0bc489143c1872a0bc4a97424583c22cbca6a886d1bda09e2109cfc5105102b60e080ad1f2e18342fb87051ada08fc32c85dc815b068c056871110ea39ba056c1a300ee07040568d6d1946091410983170716528c02582c5003e1baa109c1a300ee1d041094245815a184c1224371a0663fcc1678fca848b08fc3a08213062e357c5514213a52a329426d8da9264a1b5489e828b204102b62fc8ca30c7e0f8455092af0c260c940088fb3015907060d18285136e07042fb87550eb61c4479041e58c86328c10940778322079403b81a3050a15f41e08ec5014a18f43a089572046438c89f8d25005a091440e83b3064a4794a97929715fa4774aa08ded06e20d047238c488c7b535c43c8395265227142fb863c87830f04a92443b940e10ecaf5457d8782269a293c6590cba11321acc23f0dd9082e6e58e9883cb06440f2820b06b2280ca92435983ca082c4d341e586b201140f094d903ca54921acc9a703cb068c142832303833e5c33d40778346293c9b886430646070430f814f0a6214ac11281a3050a4a347cb80771666331c66687ef16da1cc47028c9080ef068c0a781c10782079429a887500ed079694681c1029e068c14280490bf2187c29582250c7e0f9430885a509e21fa440287131926336c5b68cd6838305341e0814f0a6214ac11285350346492469087ff0e221f5c3988b950ac207941d0839d062e070427b83591c1507065a18c9f18fe066c0e043c18782082a21dc80518910f0633f85f524921cbc31f4359850a5354503895686a71c7433f414f829e0642195c8a90e9226420a7c14f0c850bce1999554841739c40d1414f829e064652781a282d734c40b5801b14f609e20a7cacb029e068c21d8ca3169619e4672866f03220d7c1ac820b1cde0bca0c8c43b029e2d2c672866f194619e430f81a306561cc47378ce50cde1d9c402904524be06446728ccb192e135c743432b8dae332a179c731251a3e5c3b383c1100a32c4625866f25da0c5c6bd420b86b20d7c1058d7b06464a347cb82f3100a16a42be420b95d219bc68285271a2d053e56592490e661cc439787d70e2210ec574863f0bea53fc1d2839d0742158455d8b3b06a60bcc3fd8b5b0656227c0a6814f108a4c54410820b190115f662e852718c50cae2be8b43065632022bec52714ba0cac641443b8afa1be203bd04500ee10ea37ccca30cf230143fc9045032206346728ce9220e1fb40b38b3b2d0e03144238b05072a31e22bec717251a1e449248a7d0e5e18fc2fa85f929fe0e741d08c7709da33943388b7b24be494c8b2809b24b115ce37f85b50df110ee92f84c124a64c9436a831724450f0665a8e6118d1068e896857d1742068c53a87690de21c5c38882ab14f21cc4337876b100a10ec5378a6b0ae6222c1e0443b8e2e14c40d0843a94eb29b42be8ba10346328c298898917361cc438b92490ece2e9c33c88050cde35ec5bd816723a64bb417b8e2283472ec453a87170a564a347cb951b176e1cc4924832d178620145c08b9323a6520c97683c11712321c5dd82f7112e068c97a47f9832640ca2bec7f90ed21bc438b871105562ec4398876b100a15f453c89411fe115f65d88a73175e2efc5c8866f04462d6c44c89050afa1e6a3fcc61f174229b4112853113122e8c5cd87310ff21c5c9248767174e20145b68b8c9dbb19fc8f14eb984462d6a759d2bb270939c6738935096db4a1c44e8911113224143378b6d225e16aca404ea9929a501a4a0d287113224144a085ab1e213a6693c930901093a1e89787c316c539f696e92790a32146c30d93089ce3184c4ab4e6f850a17dc3ad87552b4a18fc19686131942400a5b6c66f0d55288695d827305a609d40bf962892ab17e4898467b994617d433d863f0c1e321249fc0eb2a25231e3378b4a887b19c45b64421927e)))) (q (q (ReplayFast.packedGroup 6 0x22d44868e4f23dd2ede88e914c9763007c253897c9713450c5c49128973f45346b391ee972747cc6b3915097133a8c7274a0b9006282a314c6291c9e37e25bdc71d2b592b96132949295172a2c54340bb817640921e2c3c52282439457291c6878b359c5bd915085df4f441e282ee9417282c3644b81929e16525bdcd671ad643224dbc9b708d92dbe26e90ea96db24f467f49db8b3a16842d18cf29107482c8a3828d23b5211e2c188468e5311e413d45978b2e276a081c2271106040a2ccc7290b311f1690d92170e921f1207cc2e701f12da60c68132954f2a9c89c4b53849a179c70f4b4789ea36125a2c825000e02022c9c3b50b25205633a881492d325a41974a03a246280a53dc36f14f506b601281ac8a9b19442a64a9382f62da2358c6b115252d0e1038d10960f17445834b3786da09c2599c23f1a7127a600e802113d1267e00e8021133d08866808220964300947b94b15847e357a587c7cf1dad06de08b81b6960b33641614aa9847a2aa2580c089182d2bd67ca951e8f770ed43dd45939002164a391c7230d892bb6010906a902b08f440a4ae9847a2d121a1c241068523ee01088fa81b7036ca334a4b8a6a292a573c9030ae52a6654c8c2295c31a1c61a4aab96ae2c544a28b208137026c8a3456d8ada2c3a53cc517042929de72d814e869f3d6ca5840ab869e02ac92a4a7584ca2bc2504c1bf08fe2822537c56315e929ae10887e5257d119e95f84670d360ffa534cb3b166e14ac52a408f80ca023a139d279247209ca4c8c46905a6264252ed0eb241e40ac8a391990be206344a447c58f8a485a528d62b08d215c23e2d02f22961f148fb4a4d827e2692510cc851a99286e009938a90f321e4787916d0bc645a2125c035049528661bc8270942b03c4235455f8366157a507cd312bea25f2501c01d1e4e0f4a4c2c4db1d5d0f0e1e1880885774f3c15d47a781ee56121fdc2950f7903de9e787a681e74fe407980f707f51e9e4c2962b0b824d3204dd20f23d6026c903479f8f3e1e9c7fc41659eb63a7a0afc15f02ca037a240d28f090211f451a49e3930a0b4a4edc451235d1236a49892d091927469e78dd3247127168a091ef051e40924dbc0f504f526aeb07847d227515d650782d28ae31a2c96e95848ad315c42b485749323119c23280f519a526169e7962b19fa4d74176497192e24fa4904497189c6423c219909492af451c905828f205523de2288a1091cf452c90b828f205d222e0c68aaa84e70b4c139917500d211b2078c0f12929221ea8a85728ff301a4235419d88d603c492a40cf819e06723efc8e70ff10ef634483bc8a9b1e84374854c8c1f183c3ef48799e1e17c42f3926c90eb1f3c43a45698ad215fc5a945598356156243ac7d70fba2d823f3c0bf02090d3e329904680af194c22d805683bb49542c8834e82c703440b181d513a107460ee81d10fcd1fa63f486c48abf1e142af47e9aae2122a083c229020d03be3f493d301dd20a633986fc81bf002c10a80df01e2009a1aec35d187d0f9e50a83e68807100c1ff801901ea495495f48058e3a4c0a3fcc45b04291fa65cf8a288f6b2a345e98be48f2f2a1c5ef8355179d1c66aa68a8080e705fc039471581423f7a37fd02b228e482c49c91ea80e703d403946f98d8a525c3d446edabbe325a375ca3906c6283236cca55167614d459f46d783fe4e3c0f440ab81560852294c5290dae1104221925a8daf42ac21f90a88cf73a946ac465999de14d4674463d853600aa2bec7070e321772056c5030a2602b2294d25324a21114851447593c62622101c2030db110ee2fc93c887f34c8c2014369943611d450f430f8f6219fa183c5fd2a950bd61b4888726010aae2139202850b19bc668427988f2123a122c5151af108ce0f180d0842725c4236420b8f6a16620f2c23f0a4e04220ebc021145d072e010848a832314a45b5402b832200ac0e587690e2e153a0e5c02b284906460e585f5005626aca1281e5100606420e5c02b16ca278c01594250a9e1c5c3ae87310ece200c65192490c26288474c863f072e0fe4a4481810bf21e5c9e7949110f24e0c2488f3d18ce4dd20e0c46b01ea501a0d1d14720560a2c8ed41918eba153c398898482d717e4627414f8d3e053a0b4ca1908fe2e820b0c02101a1053e07b82f481df28d405e8b3a815b140c283851118cd00ae01580ad1831032e84193708177359c7f9402b817600ac2fb80ad24290276309809c817702b44f1912c805702b4a2180cb017602b4015912d2c4e084c3098eb3242a4e7c2fc8d6d01de52249c18aa281df0d6c0778a68819702ec056802b288600848969627050a084c3098eb30d2a032c43c82e70a1a4ca2065d2c3279e083403495c713b502ee056802b004244fc8f285f1017644b4b138957019617d490a40cb8196549205dd13f20463aac056802b004200744d3942b0d761acc35c85f50caa476c9b980bb18562d848c88ecb294a184c73e8b6f01dd032e43c80a515c24ca2056c0cb0e2e00ac0a7802b0042007406587150e0a2a7c38b80ad100618b43aa823302c205a40b581912a76272a0c8c7550e2a1c1438b844d0a4e1e145a7945b0342064c93c821314d905ae015880301961c5c3aa8021003a08cc38a80ad0e0a05a43168a9f13120a1422685270f0a2d3c919832303260a2c5a38ac482d3) (q (ReplayFast.packedGroup 6 0x17f42a492c70916003c00889d720a64f3a056c31d20c20c4424886a300960f14056839f078502b618886b50d7a0c7400e80ad25e20dbc94e87630e5e1cb467a848b0e8649e45038aef04e6006400d8cb3182e12fc1cd9391119102b635a837d1c1a44b422896071242510caf3833b0a0e3c9407881d301590f1643c90610d4609f41bc942516722e4c1e283c1173e1d2405e8a3887872ce41f383c1a13e41b484d908f0e922b5c6a0433d867a09d21c7d06d1f960a3c84d42538ce6094a19fc94d173109be867811b01d61dca0c8c191017608b41cf83a507360df413783111e7a433c07580ed0ee635b44ec8c0084df11bc064810f018e391c19d91a108a20cc44cb89a3133e25144ca4191817609bc1d0837d0622165c05d826f07420df400b819106220cf43d2832700424d049328507186909be3008191871e0e740c88291071e02ec1d0837d064e005c1888747284a31f478e86672529064605d838f0742005c137837d008e045c8888e371dee060419f833b0f4a11449ef80cf135a06421c7c0bb0f960e3c11882f107820e548678772871f00841e1837d074e0e3c1c8882b29621f1460f8b550b2a5892415c0210912524c34f8dc48f9702ec3e5836b05e21ebc74b47cb929e2e045aa88e7135a4d3a3e2c0471f551d1e0238e068adb063487844a789462d5205dc31d01750b3e07694930ad902ee05d829506f20b3c00b839d125a129c01093f30e8e0b0413744a781760a541bc82cf278a005c496839d2a5e0db400b83a504fa008407d87470a662ce4a128b4f2c0e510c3e28b66859f0de405d82950042390c9f98679059e3e8486787cb0096129c79e8600894f03aca8988f91ada3e64aad84a718011f2e01093f32bca17e4958892d0c7600446dd82c30c3735b460042cf86f202ec14a827d00424fcc33c93c50a6603ec43d82cf195e2eea300cd932c0d173e49489188b330084566847d159515d69fe92ae8adb0294a3a449597e211f45f7445599322cf466f933f19d90b3e8d1916b18564122129c671197102ee12980bb059d104e2e7920a859f0a7c2ba959f03f6047c1b6802112d2570413d841328fa172c9518d0f059e03ec3108bd7135e2d3c24a89c3079b108c8a242cf853e0db4128837506f22a02129c253053e099c13480bb200a047c67c837504fa03ec22a8aad008e21e4167839d29220ff42b642cf8042047c1e6900503f633e433f83a71b82180415c859884a702ec08f8021059e094a24ac495229d173e8a3902b138647d2129c29f04ce09a405d9005023e33e41ba837908aa2ab4023860104a60e7400b949127ea205c38d4253823e0f3480281fb19f200841d38dc110120ae417485dd16c2412a05dc36d04a6173c010829f0826003cac292fb258e21e413e80fb268202ea2e7c253004219fc2e790df05f24bec1ce801727ea4e0c3e545cf84a60084167c2cf0cfd104eae0827b0c362882167c39d002e19a49fa425386ea0a7c13e82cf06da0de412980710aea08f420985ce8f8b02b42818c4b0a0d173e128942516722eec3388c4c8827011c8888aad01e605ec720425397a60de41b682cf053e09f407d8253082615b659c80ba8827045c087823d01f6011c8888fab179639044a685bf07ca186c415834d0306104c28c84e90ada2f5c5a789af1386257a2b6c02116221f142b68c7f1495094e1bc82cf053e08f413e82671906094a05dcb9f0176173c6b389c323cd2d9e60487d284a700842448cb313a248e41ce8b6704a5320e08b810f008e44447208aad02f620ac2924aada2220d340138e07014a2ab2415c82b08a92f2e2e08601256616fa540cbf317962f6c4408a80989b0084626495fa1923fcc8a88c952285125681989c323f50f363ec8ec527e90b3e830829f04fa0de418882cf04ce509478e929518fa2f4c24a83cd12be373c006495f924e216c980914f228a10c48364495a886581c4af823d00420aec24482e919660e7415c82b707222024013849516c1312e30a87a4892b0f6c02542cf853e15d41bc836d1f42008407d849507360e7440494251ada155c76589d708f200641618d250ba60cb439f94270b2a2d548a58c4b059e426224ac49504dd3206398877698ff15e42b646e5804226aa30ac5110c321b9439f44218c2a0ffa0cfcccd192230d40cf41dd8b2207742104c7789625962634c0210911318e80f82a486af32446298357199d067e0cf8cba8a6714cc93746239922332c6678ccd0c4632ea62ec23d00e2009a58cc57b1631312e82c917f24e2270c9414c3faaa6440401140af815e106261acbe90ce23332611c055271930662fa8489264e55d42364c1781e62742606cb3d08fa2cea21ec43d16c9302688789ae8ba30454aaf85d90ba20f4a129c87b1775037606e825297eb2dcc5818ba3174219ac5b24bed804211bc9aa89aa978700845e1811e8f9b1f5c3e68ca097c7179c2f185e123052f4e69d914f0bc245322b6c56d18052f3e59d8c97248a33725e1d5cd0235182e33f82df0c152c465f18b11181a5a546044b8fa60227845c7456b97da15ac5fa4bbf8ce24862446d1f12442474444690f2977747c46b3914e971348646b291ec8b3316642ee4b6f886647c2486cb6f23d522d6b1191410bce47ba314c8b5121a4e744298855101a242431491f92622466a486cb89229922d68f391932622) (ReplayFast.packedGroup 6 0x84b39401f803e09c40bd86370c620a64010848901661164071953f0ca6042c5e340e384e20a5c010801f0912524c08a80b30aae021c2a680e302f60dec1cb87188167007c08a8aa3004219fc0598021003e04440bd87ff165230643c787e2821718dc010810a816709c40bd8637004202cc085c5d70cf902ce71d8021003e12243f2948d08c6044409e8115041202cc1388eaf041e05ec5808ff5021631dc2c88569090d042e0bd801f022a09c404394b702161bda09ec2710042007c08a817b0c6e18c414c823f027a3abc7528165166619546a387e5178d05967c182591b6d04f611f8271052e008400f848902f618dc318808701120a6409e816503064ccc7cb4183822a0084ac18aa282cb09c40448087052e05ec3188637003e0084244813d047e046408a829902ca0794231878f08a6060c9ba81ad034e2bd42af88a2835b4a342ca81b3284d04f62a6906702c9038e13882991d56007c1388299022a2a5c71d801f027a09c414c817b0c6e038c08a8021035a07d6398875c835b06b492b852908b21e920d6c7ff1ffd059611f948d03ca02c432f8ac102ca374c01393390f0e0c3425a41839a8e2cca09ecc69003d038e08a802128563e244d3401f84e20a64010801f01c626ac8ed40e384e20a6414b817b003e04f4ace963f06f6060c07189870e31038e01080e32baa0d54628802101c60d5462b4183830609c40bd813d12f618dc3188021047e2ccc39689b31a8d060e0bd801f20b604f4ace8085004226ac4dc875c827b05ec1208755027a09c40448717030639345078202830705ec12087170e0a1c4409e8113021a02d400f905b04e218dc1bd8631010e05640c181471af212f404282052d2e0f4c347418384e202d40ac810d02f618dc1208711027a044c1bd8631030600940a081090a4e06b41d3418384e205ec318801f0482263c18c8271016a05640bd829704821c5c089808701120a649be81830d8207d40134241827a044c08680b5003e09c40bd86370c621d0414c827d0dca0bcc0ac83250482050405380a507262e0c1674393864a0084aa38f97251a198433f8ded0c150bce3728113021a09c413e951b05e613048a38d6723d50b3e620920f228e47ac9cb92068483044c08680b502b22664192413d84e205ec14c813d018e044c08680b5010e022453d89fd039e0564192821504822b6a0eec887135104f6138817b05321d54924817b003e00844d580c7016a09c4318867f0e2e07d488f810902ba056429386210a9d007e138817b0c6e021c04480ed027a02d408981dd0eaa0b3c00f8025164225f423187051b7d0b3e0bd813d04e20a64167911f04865942167c17b03ba1c5c0fac73713c907760bd82710532546c138829902f60dec318813d03ba0b3c0448087022607d401385d70c6e3e5c946947d1306118c3c787670ffe0e4c57a855526590e4e2ed85d7047e14741028393074e079c6a593a6859f090488f81f59f2e59420eec27101da021c09e8113003e02d4590817b011218dc01281dd28fa3e9c23141dd8fba2d64377413d84e205ec14c897b027a07d47cb827102f604f4012801f28fa118c7fa81dd09663e9a0eec98301da0484116924d081a07720fac0250eaa1d6c0fa89830c062f2492641f5804a090a09ec271053205ec318863703ea447c6ca924d059e0424138911f1b2a4ce41bd8087011203b4090822d2b3a39e41d3830b0f0e362419280b1027a403423342cf84e2447c6ca897b14a61c047cb41f58bae008433e8c1a82f732dc01093f304e20a5c043827d16521d8c0bd82d9292603ac67d89ab23ea48348a3919923d608ec01e885d03e905ee3b1802127e62ca465b8e4304e20a5c0438089284a1dcc4d580ed059e35b44e5811322220854a21817b07a6256a167d4b1059e2f823b9cfc313711d8e01093f3165232dc1388297022a1224a498aa30e8f155ca124743804221ea333c36317c918a6049802a8a9b1844756450d853209c21e7c147079d138e31c852485cf0b9c286441381e648e21f3c5490826120433f9095074a0f9a209c54d0a920dd41bc836d06a2007414f84130d261b2440086a51aa6138c9e7949108d2195415b85510adb0c746ed44e3ab0a1fe413d4413945e58ac84a841309c60304989454d8ada0a4c7dc83790a9212042a694932986165e4c394248adb3ee42a48597100215b436445979f720de42a4801d0d4a165c033949d2c0e43e436e45979aa61a942a48fb914360de400e854d0d2648ec50a86530aa201046ed454d9f7215242a6456d8d2615367b786dc8a930cec35d85491bc50cee19d854d016a405c7f7454d8676153476982470d6238cc1418b648a9b0cec1bc86b128490cee19d86bb1bc60cec2a4c6bb06f227ea19dc31f067512fe35a8200867702b49bd833b01260de45bd96068677124418e80ad26f6024c149837904fa286c59b86a30d7a1ad46a986010736581c43c8c5b0676142431440ad863e02b2247c3f30a3d122e96e9442878b15b481840ad815a405c068831d09220e7c83988fb03b60e6c0e7850709161a9433493cf078a123c1b685be878b0a7c2288b3914390f0e8e79021051e44f21d6c3ad0752311a19dc50303a6185419641d38a0e153428140ad815a124435a86bd0bfa152419681d3258e003c5cc8451225a4bc44c441d389221af4056836d053e))) (q (ReplayFast.packedGroup 6 0xaaa17dcc6106aa32a2159c57714dd083e1918edf041e0bec4c2420f9c660c8c76f80b505f6061c75382b303c60bec75785f3007a083c3f083432a56215c48186852a021e443a08c6728850ace17d8eaf1d9a109c1598eba868709f41388ad285f70bec02283df041e1f8427895f685f70c8c3ea87e105f50cf61908eaa859f289403283c084671d0431d4221804253b20c1c0eb0305084602392de840329e419641d981760a920e8c18d15f9073601a828310c906764d88324830b25140f9866f0fe61a243ba81850e8a4f620c2c7750fe60eac48989350d521d2c3ca415f8fae1f3c23c833c81bb1b4c44940d7946211fc665409b81360474108862f0c72037435c86b30bea008400e80d70262107439f86250c0603dc27140d781360474108862f0c72037435c86b30bea2e74420873e8137047404d8295042218bc31c80dd0d761ae435985f5004200740ce80d70c4a17745998cfd0ca61f8c30a85152476057c517859682bf0cbc0e880d081af06743598021003a047431780dd0402026c31c86bb0bea08842ee8b330ca6194406b923b1e2628bc2cb901704660c7c28140d7804200742fa811d0c5e08842ee86510ca6026c14a8b3319fa067435980dd0402142414c82110c721aec0af901707c24abca028307001e13047e792bf08c2035c2ca9425195639541ba8351075a51141cd83111b6a0eec48b889f031a06140fc902112f20e04809415f8d720374010801d0bea047431782210bba1f8c28b86510ca6026c0ce86b304020c7c789801d0a06057c2ca94291d01057e0ec81cd02bd08863598021003a047431780dd0402354a0cec6bb0d66008400e811d0c5e037404d8299052a084431c86b90bea067431285dd0ca61f8c30a923b145e0c7c18e8a5c833b026c2fa819d063e03da0cec6bb0d66008400e811d0c5e037410085f5280a1a04329871a81ef597c27e409b84220474317863901ba1aec35c86b30bea008400e819d0262107407b873f07f218942cd86031aa648ec3c88a2f013617d41f08e7681ef0374010801d0bea04743178131083a067410886390d761ae4359887528c2195407b923b145e0b3c28a83430442405c2cb43438042279c0688596844309f41108343130e47d48ed914723d640ac0b1908318450d0e5f98bef0de614bc5f54221ad1e08843798d5a859f17d428d820503fa08340bf8d2918c632dc16740f781ba008400e85f5023a18bc098841d10ea19540ce86bb01ee0a6c65b8067059f289436e419d8bea047406e86b30d72008400e862f0ca61774312860304721aec098868116c2067468684e2833b100c0ce88668473194c1f092af280a1a0400885010b0e106a108c021003a1acc08e862f0b26037435d85f502621a0420e86530e7a0fe41084221930e446c60542118c72579a104c8750a3104c63288bac823b1aec2fa82090d02037409889310f0658443598021003a088430892990fae1e0404982112af648ec51780d50239084670094248413037435c80210fc6589c3ac862882631ae42fa8021003a10742d282390c81037635d82091d86083c3f086b3004203743168131042214741678a6b0ca625fc2d58ecd2c263abcab084371b410b3e7af82ce8423118c16741319d8608442358a2e81bb0824123820f076a0edc9cf8dbb235e037409842098d76083c3ed821104120ec431c95391d263b0c5768343069638cc35882c902b223ec436434b841e0d0c80b86b086873004806955a859f18442fa864100561d6416786110d761ae42fa8021003a177432987e314d60d0c19783fc859f18442fa86410d66008400e802b0eb225cc35c85d3059e0b041a58ad316ca2e145b982a91d250d2e2e986b3004200742fa8b1b0d010d0e3588ad316c90b3e1db82cf01e6189473e40f781ee1ae435985f50c22278c2b8868b0f4e0a54889851106860d2a2b4cae71151155627388c48a530a4c138415b8516056a293c5f1005e0a2c98044b5852e09c2259d0730f6e38ea244c54b1ba5121e0c689ba88a71dd48aa440da5324c3a1e9c03f022a16da1adc7b906b61dfc3be924c87830a741384139827239021adcaf90f710d1613e8271149d0916997929c84270834109405780ae0d6a10bc2450429015e2fa8057061a085c1a2867e87272f7c0628b2a868b085c2fe85fb0bea4bec18e85072c0e4414398820280af085c2fe85fb25f6015c18e8a1920bd015e10b867f0bea09c414e8251048e17ec3b48217010e022408881190b9217142e185c1073a350c244805704f61cfc9628cb32086145c332405784a2091c1a2805707250e5e1d2867e87271f748ad846c86b7124410bc0210bea0d6c1868217008209c40c4829c842f17f42fd82170bea0d6c6e380210a0e41cc3b4846f17e6141c2b084c10d462a941e080210182031450b839f145a4f4c52242178bea0d6c18680750bf61da433b86bd004217f4237839317e62ce451e8d0b0182041441688f3113a4eec6539361266e340c4b08217288d0e4e1ad85fb0bea371a1adc0210a910c36152802a85e75294a7f42cfa926580212cc251048e08f438641cb83961222120c33b0d8506ce6f6877d0efe49346f941ad84e200aa0c1c271024505ee1d883b506b505962d78678827b1cac748401f84e202240bd8637255e007a071c68901c5042e7c7891d2975038e3fd8e9c8167) (q (ReplayFast.packedGroup 6 0x11042158ecd1d761edc4b741879d5e083c5c54059848e1824757818700b238cc0ac803d049a083c4298dd91b4e2174194828a8bbf083c0ac453f8b4a1daa285d10b031a4122269c8a50aa912ae01086430321127e097849e893b03441d64405900e146a201c09b22c50f2e20190d3005a3ff21e2c8ff0cde1fb49b241f583ea5092172c68905c90a2e156800704c507463a4828b21ca136c86482af114e242431590db03a224e47ee428b8bfa43cc2ff90f521920f1414590ef0f262b543a485c90b86111421c842d20c643ac8748047285e029c99692a318861404255844b21ce009c026945d11a10f1613e828f04e23f72145c5fd21e60a2c428942f21da418c67b843121d10a2e2ff90f50bfa43cc30f8749051643ac36286a7174621fc675428b8bfe43d427490ed0da61d2426085df0df643242fe90f31bd2249c42d8e7320c6175c4ee8fdc83a3432401e83d70de22ce415788ad10b6413429490e2829333dc27483e50022004c6ff413b8bda2354465885b123e101412740db87e216e44a140618cc6018478e9201085210c403090b30c2a07442f684230c92036cab4906481b7036c1ea90c681b737346e888e509be03744298859218622bc41d88dd09d236c4a3b8fd3031a251c0008009025604b485084bb0292142429f840b0a723a6c11480da80c3480421491ef2402108c30a954900c249fc02381d10bda50bc27b84e9223249ec06e88e512ce02949824139807226a4a938b4510b101ee285813a80c318540e885ed00c25524ab4942f21ea13a403d928080fb04e4aaa407baa9201ec82e818d099201f20bcc28b2a4d01f6097807b2a4e552441b407baa923efc2eb40618c2a0744334807b28ee543c27485c100c204ec1e585092abd018608a8fa300c101ee33481d10c2a01ec1e583c500fa05e482b407d89be239442c883b031a0004412803900fa03ec8394409831a05521e2c66900f60f2c26f86152ad219c48398021078a48442748ade8797074409d850b23f101ee33484df03a200e402386150bda08d490083cb25aa50bc2e084e9093a1a2c1ff804d003201ac037807b09a604bc06e84091022239448184058ce6101203dcfa320ae469c579818d0502033407d807a893b1854a1784e90cd2074428492110277137c2f6812f0da6037424e88e5119619cc48f813a8cd31854ab490f08c1751dc08a860a8c4b549c003807a8c2b4804216921683a34804216917d240210a40e891ee8c1f06e406841d1a402108c8bb9201086241dc0e890011cc6175e08a806083a355a490090d5086241dc30785df2a924604a1784e922f61b4c09784df03a2510c28485d683a350bc274917b2a924604016874103a1183e21892d520ed04ee2638404827304ec09c8f268c17059c79445d7893a367446a44d38bd21b4c269890b11aa232c42d891f105223920bcc4e9285d037642b890310b200e4369817901b9173610789bc8b6f026c4e3418383064efa28ec9510a390fbe01883ee867f1f8419f4163841e058a2d7c013176112a62e684a88adf083c2b7448f8086514a109c7dd042503e639c848e80d301a407c45ab85823f322cdc01f01250b0601082c087670f5c4ae439187220eca2cbc7e1161d164e7ba8a0e8b1b08b478b457d9c0235b2254c5c5095114be1b6898c8a3b1ccc41a451b8d92026c363424184821b2228ac69303950b0628d867f058214541ce94408a2b09c414995f2858319fc1d085150a36007c3b4851918aa4dec00f8655058219a49c18e1d29ba51b425290a48a37146433f811f073a19a228cc0571f11145ea4981ca8a2b17ec7c4411d823a378a271c09b0d9112f613e827088cb0dd413844638bfa3d1a20ec09b25a5100e01780391fcd0fde201869b08ca0fcc308861d08c61a6c20e840308ca0fcc1fb86110c3a260c25e4483959628342418acc897b282c14f88f688c73f2414f8988883b100c34d84650c22187414f841c88c311843fa87f7192d118667387fd19351076201869b08ca184430e84510d3611941f991ae880710742e585c10cfa100c34d846507e60fdc3088a0a883b1a6c23283f71306289421244038d3611941f9861907ee260c23485cb0b82100c20e8a250c3510765128c011c021a02061c0c30545100e34d85cb2962544c95f43fda9261874a654147864a4ca4aa040ffaac2152c2e980ff097a35fc0a343f98d064b221f3c47100550ede01f92de87571aec6f143838706160c2bb8b3a87070e0c67443738d4a354c3408b330ca61e9c9e789b6867717d4ae8863b0c1e3532183d07122c508e63048b5280c708e4010809b067613041b983e700c20c1c06885892af611a451786fe80c32894794806100c62bca1b9c7d507550c1e11c809b00420c1c1f3837307030944123912300d201b4579430781360a7a11cc5fd2a1e0c1cb0983790042026c19d829f1bde510c2fe8519047229421b9c36d0136284c07bc0f70cee543c04d8021054a1524a87829f054a4abc00788010d9243f434995c106e60ce449040f78f6e03dc1c083ad813600841f343ab8fca1b2207bc7a307561ad433b86751002026c010801d053a094423c824719ea15f431280f6875725c41c0c02101a2163480b83810e3a141a1c0c0211a450d2eac28ad8868f072402281d5041e28ca0bec17d068d0d0e54a8afb1562251454342ab887e) (ReplayFast.packedGroup 6 0x16439a41d980b2076219dc0590675085e02c821687a701641e9416580b20592104c059041112fe02c84be8177016405d442180b210821e7c059079d09be02c826e832301640c8466580b2378232bc05918c502ae02c80aa8c9701643cf464980b21f7a315c05915e5037e02c80de84f3016413c461580b239720f2c05903c9050602c81408b1b01642c6460980b2195a301c0590f99178602c8e468bbf01645e445bf80b2281a2d8c0591635169e02c8c848b4b01646a1459180b219922b2c05916c1158e02c85a68abb0164390455380b21e9228ac0591fa906de02c81b689a301647ec447180b23902226c0591e71106602c8756882f016440a440180b22aa21f6c0591299002e02c800a87cf01643f143cd80b2154a1dac0590ed90ec602c86c087470164301438b80b216fa1c0c05914b50cf602c85a4866701642b2432d80b211c2189c05908990c1602c833285d30164196421580b20852168c0411a3d0a2e306810885130164174881c850f4c1c13fcba70aee2e8212dc05907cd075e0eb89aa80fb016403e424793a2072a114c0210d3e40747cd801f0539084634a840482f71dac31b870282e7015c34040d78af6248a056c7312959023e40087e880f701ec0478cd1015a40cc71d8ccb0fde15dc51892ad17d102b6668867317d1023e02c81cb1996023c7e580ad00423e848678bc3199a517c1188b352d2a3242056ca3101822fa2047c05900f650bc812846f016a277c665808f146212440bd81050452200441688f3015a1e0406b8427087e15e48149033166a194c33b8e8316c2212475f40d7a05e162c06840ad999633242b1902f0b6216443fe83a31921023e02c8ccb00f6277c0878203011e33242b1902f0b222bcc0bf858c811f008403d81cb0f02023c61a9032811f01646658ac5044a080c0108ccd00f650bc812846f0cc60b049e78c270d1244dcb0384270ffe1cc4814825d065901ee8158ccb01ae11f40108ccc80c3016413e807b00c2487413880ac80f7091c90e817323de08dc13e808f149e01ec87883e12ad217044739115088a058c84d407b82e647bc11b827d011e091c90e815323f24534108921702920f54908807b109908460b991ef048e487422282112135091e02c817323de4dec056417384fa09c402c8173243a02b60568a4e82e7588c11b827d088610fc84d92170702029cb46817321e2152c9088271111640c211bc27d04e211420e8c1d121e1052e0a5855d275107460e890f4841f01642fa875b0eaa18c43f187011e4107362628d66838301642fb809b14461ec4ac18d4d0ca21134aeb41878d26532c0e04183803e047a0adc75f2af9024602c802102b6024449f810d1946060c14d831f0175060e0108091127e056c651820d16860a540c1915f27e5060e075809101ce0afc1828b4282b70244086810f016a056c8a3914f229a1a9c07380eb01d2073415380ed0042083c168829f10d22ddc5308baa82b7060c075810d012252c4087815b206640ac2119028830717b42f3921c82b7024449f85cb021a043c0ff8187046e056c02981832339056e0ad8186846f043408780fb046e083c6159198846f00bc07d86a7051203aca58820f0846465a107c93f0b9607fc0c1c1831c722d0a0c3c0e701d604340748091039a24fc2e582bf01da043c0ff838b030e015402991f9233610040c18b4306da4bb20e6c27d1e9611420c3c0fb1959056e07d95b08123043407680eb021e07fc07d8621169e056c0c38bd7039a060c16985cb135e0154107802f051e024403f86a7103e203472b92a32405083e0ad81cd021e07fc0c185cb0c4203b4073914f084610648a241cd821a2d3c0878621030e2f5c0ad802101f611444c582370c1207348a79133086a1a9c2f08e6d0c961f4c4d0899f0512241c023884f11f200b48648317027e44f436d9148839b03ec4e6418780b2056c0868b4f021e188407680eb01ce07fc103802101f63aa44c58053133626bc0c381cd005e0a0403f881f101a0fb48d882cb240507361e6914e830f016420c86570055056e0868b4f021e188407680e701f609f44fe8187039a1f4c4ae84350866105c8a790f3135a17cc2a5921309a2056c6c0952500a60a548ce41cda78a061e02c810d054a0c7c0ec417b8a2a12420acc5ed129101660ac8eab00b20c7c76f40599c6605ec6f485f102b23aac1da83b109be061c76980591352216442b80dd1076240c76395431d4e04b4a8089470e82353c14c837c80b3016465b8ad2830f38cc0bd8de90be200e41238283049a215c06e89031d8e373caa18ea682f7061c0bd8ede830f056419e417b9c66083c358817b1da636840ac8eab06263a9c02c86d50e921b4426b95691d9905eeabc805882b30d440ac8ed3039a05ec02c824704a2061a0e6c1cd06a2546a0e6c1591da60d4402c8247076a09fc0e68cb71a9e064c533832906323a9a0e6c1591da607341a88059048e094414d871729ed07360ac8ed300b20d44123825102f6061e65b829a82b3187c1a89523048e187c1a88251053a05ea02cc24702b2061c755828700b23abc01b80b502b2091c0c38eab050e38cc3588f4f10aa242412d4187863e3b7c0c386b11b4238cc0ac82470e9207320c3c0b50bbd05660c38ed302b23abc05a843717723b0c35d828a830f3b4c1078da1030e3b6404d828b9d5e))))) (q (q (q (ReplayFast.packedGroup 6 0x1eac33f40378d6a55d2019c2fb13e63b840ec8db900be3cbc0198e0908823df401b805709b603747c0934b0d76345419d8f7705be55d43d087ab065a56eca34403380be0bec0ec8ee10132368c019809f1e5e139c06ec5a10b3a095204fc1d900be368c2158eb0813303742d0859d09be02646dc8dd10bea1aec6c58f892aea19449f98d9f065a1d0404f8dab117a063c46d853a8133137c04c8f2f1f021aec22092fb1ef9026621580991e821aec2d1859f1a2a362c3c8864727e6102c3a08ae7117903764fb89f3085636f202fc2fb03b23b8402f80dd03ba092c4f98c75085e2f7404d92fa84973b840ec805f05f603740a6900b258e5014009824b1cca1aec6c58d1527e60b7c328832d059329f43b2424b849626a413e83ab1da9092e12586bb1da9092e42b890310a622bca0284c10bfa0be433f8f890f2215cc3a093f31f02027c75041dd93ee374435d8d8b275634541d58d9727e613043c8827d0e82077206ec0dd2aee364206ec5fd0b46167c1f08e0f1c4238246ef86bb1b160eac04c85f11f12191c13e8de708160b2412588be80bf55dc6f58ee103b20bec1989405258e0054008800f0bfa543c805805f01ba102419a8e51085e397a204cd6f085e35f219ac4c113ba216441d83351efa06ec20443358b3e214c42b8903115e168c04c840b0b7602e206ec5a31b72365c69b89dd10a620344578f19013e36cc6cf86551f120b1434087830899017e77081d905f6501426092c70bfa543c2f1961300be365c6e180dd1a6d017e2fe8ee10b3e017c1e6890b066a23547358e50879b178c72c828f031a04e219ac59f12162354467885b1176277404f8fad1c610cc62f189f713e64dec6b9842f17ba401cb098e0f13e227e406ec0dd13b90bee72a86531b163b8402b867d1daa008435e8749003a3d2417d405f80be35da195c5ef1c5a4c9445385b925710bee2ce8ce6850b131c79b42679c5a096697e956484ab0cac71642478d9a304a0f7c8eb0b09076672a824704aa4c9c0f7859d022a07646a88ed51c6a0a3c5d04247a02e3ac475e81ef04b2045477082471aa23a5404f88af114a3bf212cd01713e636f421384b317b907be12a867f01a207bc61c858b202e4b7c1db93271d9e3ac40228d511daa138449c8e3484ab3954770802101a207846f590731d9e1aec76a90171d6238d427289391aa20edc2138ebc848f3b841238e55058202945208a590d7616ac7588d511c6a3b540228deb09ce24e2123c5191ca907be3e4859f03de07dc3df859d1806290c4188d1c8477168c2d09642845704541db419f95a20d7c64e41238246047a0cac27106a200aa0c1c587048d05b601c92d9049d0426084816d1735048e33f80918122048a0b7c0270962156a0b6c021199a1ac40c1816d02dd060e115822315b905be56280210d622d6c44e891117d20ee46138ccb02de24dc3118cbb0d0e3dac10188ff0c3e1cc48828cd082df332c5ad889f11ea1a7ca868cd1130209542b0857919923bb41018b3503562a4c9ef92cd0e621ffc1e6416d86be2b12084c6b10662309c0b6819503061bc40108ccd158a1fec75c889b110a24ac354810906f2314c5628ccf29be56bca454109830606543548c53004233345628eb9113624ac44287fb0de2042466794df28fe522a084c18301d600846668ac51d72226c44286a918a605bcb1a8be9033e1a7434c8108833f008466693f5125a0b0413491e304b20a120cac6a9030606542949493033d0656a85801f030609f401091e123aa1794114913f04a200f46668c53158a0f64779816f1102229c44d8909110a4e04302833483071aa428b416d984e1ac41dc833105f605b40c1819506a21aa4380419581d60654a4982ed0dca0b044dc854e832b060c08f80210a52476c8f086e5279e0b044d391e30d4e2fea0b6c3310d62309c0ca816d05f608ec13280bb04ce008428b893723b5145e3778ac484cf02d41dc8021279e524415382c10a2e1b7462f826729760e7444c886b118e0b5228bc4691c6e2af211dc0bb0451065619886b1184e0bec075827d010e02240898195292624b467d947121ae1b945ac837f223e466490791cb23ea049c714885f0475065608980eb02da02243348529032a007c6cd946b2c0d06560ca911e833f0ee4010819e85f705b417d80bb0a52145a17dc2fb04fa581c2a78f9727ea0b044d3913f285e0d5e6b391d485f711bc1dc86a906ae1b747cb928d27ea4f4c160856129fe0bea133cbcd06aa2a0a0b6c39b01d605b4176947105824e0c79e9477154505b611680eb04ca099c0b6900526c614a437f416d84ce0994075816d1e7a02ec37fc5e103c216340ce416d84ca01d400f8529034e04540b6419582820c920b6c22d01d60854237802102da0b0496187dd0b4a19fa0b6c16d074a1bfc192814d0e06269c5418bfd044620fc0ca470387721c0237fc3b9062e34cc2b086ff0e031da41ab46ff934e248c5fc422981d624b411482ec8ddf0d5462942fb87721bbc1aa8b1905f51bbe52b8ae28dbb2f5456e46d18cde341a360cfdd21e64cf421e46b98042007c05d86428d6719bc89b46b199220bc461346a981d609941b69451125a0bb400f8f9a8d3709345c7468f86f2438207fc9dd005e101a02cc05901fd175e02c85d689570164255453f80b214fa342c05928bd080602c82008cd3) (ReplayFast.packedGroup 6 0x8ac04f8bdd048f06ec59d422b80660f546d18bdd074a10bc22289f308c627d20f7c4b1047639ec25a8d6283b33ac49e1803282eb1b6c09a84a082bb17941ec413b84b23bd206dc6510625027e1ea803382ea368c04f80472c92027c02383df013e04ec27480db02ba3b8473a88df10b6027c72a803313ba07640a98e511cd210b472f41d99dc239d446f885b13ba0cc4725415d9dc2027c09d84e901b60cc43a4815d013e04ec2748e550066054c0ec8d7d1ade10b46c341d9813e395408a848e82bb39540198ee10b3e16746b48f5d1ece04543c9842d1e9a280c2b981b903de249206dc0db1caa027c9e280331f7a38847d8842d1f02054c7b181370456360a09bc5a10b3a063409b823a8277036c04f93c51dc2167c09d815d1c423e94016818d093d057606d8ee11cea235c465965d079a385209dc0db0a02395409d85d71aed04ee72a8ee12cba232c48f85d71dc21b4c06d809f278a360c05c8d3e81b704ec26080da827750bc04f40db8276027c7708e7511ae2034465965d01b504ee04f93c51da9036e2428e55013e182c9e280330b4235dc7d48fa52a523d5c0a995691eee10b47cf409f9dc204ec04f880f03b2027e125813b0066036c1ed809f02ba10fc06e82fa82bb04ec06d83db0496027c02280331f6a10a496f8f7c813f04ec06d809f1dc2091c0198e1b087e389206dc24b027605d40198ee10b3e16746d68f431e761e4c06d88e902b9036e0ba8dad1dc200cc7a1813b1e761e4c125859f0b3a036c0aec60f0b09036e0198f4302763cec2168f2f02ea36b412588eb124a036c06ec1e12d15036e770880d1caa00cc7a1813b1e7610b4797809f0b4616746fe80db1e56115c2838cf081b7168c2d0805501b5027e125813b02ea00cc04f8dad1e863cec6b1842d076e3cba04fcee109b60a14125801d027600cc04f8fb51afa037470d84291efa029cb4581c903aa057419940dd806604ec7da8e551dc200ec2148f7d014e389c7ae82671f6212d474484b1101a134a04fce5500663b8421f8d871cd200f406e8fbd013e3d9c7bc82fb884e3e12142c13b07b5092e09d828504960bec19a84931ca90cd60ba8033087e375217dce5502ea372408a8d7c850b0a1409d82fb1bfa0cd40198f431dc204ec79d87930bd2133c49288dd09c20c7478144e18b4216743a681930a75133e37e85730daa1d34b33433582760bec4078ee085f70bec77084db00623b842d0859d1dfa0cd406e88a90326236c29b8741087e3c6c35c8fb0892704546a843db82ea00cc6ea843f1b910a160a6813b0b3a4d042838cca849739540ba8dad022a358a09dc13b1d61077671284291c1104ee0ee813b1dc20a141ed824b008a078c54893e51ade3ddc018934a84970f6c7708409049635bc1238e08881300c401d8d3e8497008477084db0b42167406e934b1c5a22a446d85370e9a1024123824b1c2a37dcab080bb0c110a160ee813b07b60a146b7968d081334fc77084db007603746c18e550b4216742aa934b114a22a46bb880d11b6152cab08537268e170c3a0874d08ae35746b484b12bba3522142ce551dc200c477e8247114a4d2c406823b050a10247048ddd1c291026b4695bc87b73b840198d510062091c214934b1fc90cd626d85a10b3a3fa477e42859e9a5a3470140998b4616842ce853911ae236c40688a90131077672a85d7027705d40198ee11baa36b409d8d91085236e40ee84891b3e365c1659120848f139c2d0859d2cc63bf20eec1751dc236b46c8803b2696370a09dc1751b2e05d4770813b1a6e3bf4456885b0a4e0c746d5413b82ea3b8401e84db01ba374409d8dc3006637542f4850d1b561d340ee88a9120610a437d82471b71077677084db055d04ee01e81750066375477084cf027659720bac175006627d40ee844517b907760ba8ee1006627d40ee84431b7907760ee89f1029210c44f941dd898e597446a885b25de27e20bac2fb08860f6c7588335050a0bec7708409090a05d42228e1a82eb3b8417d8285066a3ac41ed840909c2124c27281dd02ea214c40681531eba168c2d083311f6232dcb218d7c89cb111417d44e1888a3df2242c4f12ac5102624985a10b3a1584ab4814909d2077470493ab02ea3e0442c88dd1f390f6e7588335050a0bec77083db1eee597446a885b088a3df4ab48e0902ea39421edceb1066a0a1417d8ee102a61384b3484090396103c1ed8445090a3d7477085012af21392242c5a10b3a16242c3848487b7072c3c484090e2627b410483db134910262d093ab28ee21447d284091aed13961988fb089c322dc459885b1026597422281dd1f3e05d4ab48e14890b345c5a6866d017e344c0108a3e8677168c2ce89db094633c219ac43105f50a1677084c1066a0a1426d84852ac63cea142c4c105f63b8414284db067655a42188f2f0a96304c2e98e17002257d41d2858e8677136c26f8dfd029210c470442858676136c142433b898255a426f833a8963168c2d08a26889b10c42218f2e881354a47ab433b90a2385219ac4d71dc10cc62d0859d0e92264cab242fb80663b6a12ac4f12791027e0198ee1013e3ef426d85a10b3a38b445288a9101a236c11d85371b0e1d342868f22849716842ce8e210dea593a0eece511cbe052472c41d989b63b8204fc4db01b900ce04f8032813339fc1f5405f8d7a)) (q (ReplayFast.packedGroup 6 0x37ac00180330de21f1c3df85a10b3a037404c807d00de064c06d85f700fe0abc45288a9115e232c46d85370ea624bc00d87411222008402c813b1eae184431d413b800607cc3e485a30b3e1efc2d0849b093200242dd840b1d6e3af435784571981016602c8032803701bc03f803300fa064c02c801d0066036c2fb807d00de064c04c809f008a000c2cf859d055e229445788cb02763d5c308801b0a9a157c66e413b8006027c2d1859f0b42126c24c80090b76102c09d8f071e1a184400d854c82770c8401940db80fa01bc0c980dd00660c8478f406f81ba01bc06d809f003e045463a40db8042027c02280030066360c6b98d690bee045c0878611060a18ec31f875f0536569c2b88d9b18b901be001809f006600740378d831ae635a4308801b0a9a35bc2148d8701361ecc6a380da8037006400d406f80065274033813b13a9006e00e942100de006c02281c903aa037a09dc09f25ce0d1ca574135803e04d203ec099007a027c09d89f102ea130426a807c82eb16842ce8fe9055d04ee2d0859d098a04ec29c409993f216842ce8e59098a05d46a28031027614e40c980988277167c2d088d711b6232c4548e130931037606e813b13f205d6001809f022a04d4725413b81ba027c022813b097a073209dc0031eae27c403392e5013d037601980dd1aee13146a282af114a232c0ba831b1aad03762f285a10b3a00c403f83d91152236c29c81931272026601983211c7d01fe04f84c1098a13544f8807d9f3e078c03e405986422802001c03300b2000c18f830c80070164001809f0b46168401f807f01323e9463a8e21022a04fc00e80dd07d60134973802681bb016404f809900fe399471080031f4a001c40688a5055e2a4426a8fb08133001cab2880d120e181c03f80030066037470a8e590132062206ec0072aca22cc46d807f01ba04ec6f5809f0b42167471f8a910ea2397c26a8536827700cc1908dde81bb12f40039565007a096204cc751051a4e0203fc00700b2137409d8e65000e137409d80590be60abc04c88a5031e203478f84b10a523a3202cc03300b201fc37080dd13ea026c09bc7b328ae353406d40dd8066037404d813681b734642fb95d701b6177209bc5f7006e392430183132bad037602c8eda80ff000c764405980b208ac03f8dbd085227cc04f801f076d01fe02c801f1f723dfc04f40598456000c019807f00b2130406e8f371ac613cc09b8dfc81bb17ac21f84c1000600cc06e840907b22294406823b1aee13ac6be40dd806613e42798f9e80ff08ac00180331b7a27c46b985eb08521b8411d89f3101a229475a843f1c1e304c5ee40598cc6000c0198007085210fc2f58059047601fc45b880d104e229406e8e851d6a0fbc70a818986423c5206ec00300b200c411d880d114a0f6445b882700fe00cc75a81891c363a2419083ef045d016604f8d771afa01646b7407f806617dc018823b00aa22dc41380dd01f6008403f827d0f79037611d880d114a000c04f80dd1eee3e7c75a968d1c29037611d880d114a027c75a81891efa037470d4189813e016454881dc800f08ac7584003800600cc00384c1099207640f7817503ed001e001809f000e233445884b103de08ac6de8dfd1cf604dc6b1803f022a0622115c0330bfe4b5404f41ef919a22c40018033278655940f78f40800f000c2d1859f0b42591c0ba849b0932001c2dc83f11166236c04f80330b42167429b822b048e37f46f893c51c421d441334247806613ec18d8ee6845700cc0ec81f786364f0c77341d9813e00cc5758dfc8007168c2cf85a1098a07dc24d8499000607620fbc5a30b42233440988b111520fa41f585b31cfd076600385b525820faa04fcda3013e03142ce8bee813f08ac04f81d9013e00cc2fd87b30d02194c123409f8b3e167466e8033013e07dc72a858920a20c3c3d885fb00421af4349809b0aba15244b2409facd21624105809f07ae368c2ce842b08863e14712854b04da332a123c09f1b4610ac2208f7c845f135478d420b864600ca0fbc1cb1ca9076604f8da3088611047da413580ce527207cc69305d1027e2d0859d19aa076409a8dfd1b46167404f80f9048e3cea07cc09f03b204d46fe80330b3e16842ce8cdd01f213042518f372c8e233446c8539031e0c7c78140f9841600ca04fc1d9026a37f404f8da30b46167c2ce80f903ee337465f89e50b12332c01984c91e6e1b842a5844d1e8617ec6c280232b0e02120fbc0330b46167c2ce8cdd197e27942c4845708ba0fcc2268f431596581c2fd818f0f0a106478140f9826a027c6d185a30b3a3cec07c8cbf08ae10bc79740f9826a3cac0ec8d331b4600cc0f985a30b3e07dc3df859d19ba32fc4f286df03561a140f48acb146a08bc64b958f01f217ec2fb8f431e8239142e38e7281f303e44944135813e076401985a30b3e16842ce85ff026a092c2b0828519ba32fc66a89e50dbe06ac494802303d20fcc5be428582a604d42b08d33006617fc2cf85a10b3a0f7466e93e119a9092e0ec803307aa386c01985ff2a1e35f44b6824a826b04d46d14267862a37da12cd599116d04d601985ff2a1e0f541ee896d098208ac12c8d3f1c36385409a83191be104d62d1859f026a23b47018153085e382212cc1bb1afa092eb2b8f9e8457167459d409f83b2368c2ce8dbd1c1e) (q (ReplayFast.packedGroup 6 0x9ae42e88771a6a52aa046ccb7011909060cd813b11220e220ddc2410d2a008400e826b065a18b4006826d05de19743ac8973037509b61b7826b8482099e00681d88483200c9da8695048219549e781cb22c50906010801d100609042db425f840e1b5a12bc2572aae479212bc6f126f6095c4d38cb70ed2509212ccd2d074d095e9e28115059d090e3d8875b0eaa185209bc1370e0e351a00dc75b003508eea97826e845f433c04f419580ae0dca00dc7550bbe006a046c00d0055010e021835113ce08bc8864043845608ec38481950456090c1a8823b0736514413e8021053a0a94135949d011a28947dc802900860afc65589cf176e20f4273832a84972a741b1835c848f2ad4639423b8476090e117835113ce129211dc1a1032a08ac1a8829d045e1a2caf3422f80420074117823b0ba60d442db423b845e008400e83510476172c2db423b845608bc010801d06a21c8c13087330e621f5c40181950ed215440328413039508be11583510a0908ae006835103b1085e5538ab882fb09ac0be421395322a3c608420b801a1b120fcc66f287907de8f887c123d107ce16093f48273178c147813881731d2401c89a928b2215c2dc8903017105fe265890082f7003414f415b82b6045c010801f02f607cc0fb86431a3605fc00b846f1f2e0d44143887b233a40cc140914e83ef02ec14d41f3ab6607cc0adc0170042072c34b867908b2056c55141f38fa207cc584801f02f602ec00b87d9022e07dc23884d106820c94abf886c83ef005c0fb87d103e62c2400f817b017653545978c492b8107de00f860d03ee072c11680ed1e7a0324063911115d107de34f80eb11c107cead980210c861834577823d1946090c350417f804207ca0bdc17b0d2e072a0bdc01f00421f643e8817f2afa5654145415b803e0084af285d503ee056caca85d503961a5c0bd41f7803e00842ea95e50fa21f7405d876683e71f443ee83e7165105ee30687d10fba57940bd93aa83df00ec34841dd8e661a320ecc0210c5106ee4bb82c482c30084425837d100e09020aec00d0042030a0abc46b041a147a090c121112d003631a86390136057400681bb07c22a8c0ab94930e8d055e0ae8639013600840e58a2f13725092006c6350c7218bc010801d2c0e510c0ee86392c0e055c14a829902ba026c0ec92b10022058435f842520ea00320b0c6392c0e055c0ec82950532057404d86c70396524c006d60709824184a128d6d18fa0dc4148818d06fe3584006825f063e4a520abc1610c6a18e43178021003a510c0ab81dd8fba2a7c349955082af057431c809b004250946b689a702ae146c21289b9100e205c2ab8ae51411055e0ae809b0c7250946b6816103b24ac400894a518fa004c0078cb70196418414d9443098218d4317827d0042007435f81cb0aca0ba433d82130e7a0d2c15c83b5001a04b40ab8325107213d442b89c113c226fa0ecc15d0c6a026c3178021003a306c55186bf0a2a177456085df1ada07d20b0c6392c0d057631c960700423cfc31c94430c6a4b5404d827d02c206e41d281e703c203c428384ff073e068418f846f09465114065815d037e0acc9e941d58cc2551a0e4c3471e5106ee0dd8639284906ee31c86352bba06ec04d89a7052e0dc40c98acf0e9a0c8c94a41bb82c218e431a95dd0c5e06ec31c9442837707240ea8045004200740dd81d91dde060406f41d98f4e0b9cac241bb83aa07241f68021003a372c0dd8695071506ee0228dcb04f6366c5268026831306ec875417f8bee0cf431f417588f209da0b1c021003a2a7a032c29d054a0194394415da3c6438c8ea90230bd62182001c003106504ee00181f88243000c40d4107800623f2078c0f1241a2dbc90c40f181e247ac21c91ec81e310d461440ef8ffe0d6a06ec519279d036e04d89fa815f10342d440a1846e44b204fc9752849026609080ed0dc901fe3298021003a19dc3db84e30d262a7c20a95cf015e4a8c995801107ca25c203eca2b01de4f4c64e8a291d1e041c47881f127dd01ae6748a351676325c5f787f1283e07c412b4059a9c233a459d8581199500ee04d803a809b19d42db403b807601344ff403b809a00ec2fd8803004200743af87050a410136010854900b209c401d863d082e1aec35a85fb00420cbc340865100990166010832f0076289435d86b5053e0a9420086510831013640182a50b7e18f201dc02100661aec2a487688067026c183401b8bee0e8c2ee40079da21e9a001c07d00fe399401980990ebe000c30885f700fe016400d800709ba00ec2d0859d13f235146aa818d0c8201ac29c827d009a243c46f409980fe016400d800709ba05342cf85a110423514b2b8ac9158a2b1c2518e5880ff01646a8801b000e13740c6817480fb016400d807d031a354203ec01b000e137401d85a10b3a3fa40ae40599caa027c001811500b101ae001800713f239a42a684291ca1000e0018eb68037027c019801b0416504c6fe401b803637ac04f803309e61b849c9806f00d601f40fe816280d7027c01984f30dc24e4c037801d027e3a2c0228003014203c4013833b00d613545488f5c80fb027c01984f30dc24e4c037804500fa028c0e480cc80fb027c01984f30dc24e4c022821703c2164a037c13f008a57d472681c903aa0d3447c817f042901660338a248037) (ReplayFast.packedGroup 6 0x63426f8138807701bcabb803b009201048a3920b0bce483409a920f0e920c5c8e59501124e216c73989dd0492425481589c90c4209c405285cd099904d69e1806f808247ac8a3803b1ace012613e827112ad010602083231279010626080490082482426b943f241d010602092070982401c0a4864d0b8a51a421281e300de0342020c4c72786483a01dc03b240e010426284c3038247aa020c03b240e451c18e91db0082483c36985f10e9a04fc37d902b124a32dc45582af23d501068a3831d23b600ec903831b239601048f5818923ea4e9409a902a8083010490484f90bee4f220e0d56f2411010601d9207228e55e48f5804103820abc45288cb0ebe17dc18a91cb0a1e00b48fa41c1a28e55e48f591db03824e9481541c1803e55e42b081c08083451cabc85610076481c90786d3063a476c09f902b12e21c6c020801f25bd04fe2f8874d2a2e149a01dc03b241204fc906843f039247aa09fc03b2412451c2fa809b027e0c8490784d70a1a09541fd81cd23d504fe09f81c989e210ea09fc03b241247ac26a809b0bea451c6b3827d0f7a2f6201dc4ed0392483c09f85f5200e026c49e81e503aa476c3a68ccf0076483c8ed874d127a2db46678359130d075604d90070bea07520f2c01f1522047a0eac93d23d6451c28683fb039b03546b3413f89da04fc21d91ea827f13b409f83d70766306c25c806f2d1907260e693c3039247aa0e6c6e109da361404d8242839359ec1d941c1839225c2040c24d10ae240ca8080538622472a016c61104d900068e5812d029a09f4815818b228e00048f585f3121a549a000c351054a17e400091990c2600348a3902b031600b48e5812d04fa014c19380811df2549c42c84df104a483c6fd91f505124e1a040c351054a053400691470bda483473b867e80a7451c0c5802d025a09f4156920f00a64c044f085b5241a0c040e0887d241220ec26c8e5280a717e4006827d10ae222411983668003472c096827d06520004815802d0316014c135881f010100068e5832904a20d44096827d053a451c01c82ad241e0004a7b84ef240e57ec9ad82c680030ca4096814d23d64e74429885910ba21dc41d83010b72098c486818f00010676001887305c500ee068803b072d0626287939b055d054e2328a1924ea0d4450c9445003e09c413e960709822e7c294818902a60b043388bba82a7007c2608b9f2082054c6b68bbb022a1a9c3104189ac0e13045658acf0e922e4c4a0871d15a1054e59b8a19095a198c50c81531862339c23e8cc282a7007c2608b9f0e920d4c5c941419432509209bc5f504d9036e0f980210425032e2b29442812f447c0868140805f00bc036c6cb04cd00be017806d0d96025c0658da50339032e06d80cb012e04dc017820d0d963e5c10281fd0302134496182970c6e3f443098147162a48a44c740db81961b2c13e802f01b504de065827d0d9600bc309863b0bf2036a065c6cb0359025e365802f21c608f409b84b5005609f41078097019644fc81191e323ae00e420389e081b7036c89f41378bee184c13640db97ee0d5a017c6cb005e0b44015402f852e09f4365820d03fa184c811913f005e036c2fc93c30876095413691e509ee47743a085f123be4c04a8a817e81b744fc8ea8d6709aa036c26d91df23ca2a441e7862681b744fc8ee81cd23a9025e2fb800d00da184c31d951f22264b74144408d8b4e19fa014c18921290056138902a8027172c2e1826c80230044014808c8023025c01485f9255e005400884910396056c009895519461ef4a46933908360f74a8794f108e9006e9e98a9501c62bda009c09709220dec31881cb01da056c01480130bf24abc00783dd2a1e0f849e2801b279e08a48678f3d03ca036c27486f707fe4ca465940dba55e004400783e105e6096200dc0970c6212440ad81cb0052004c2fc92af002a003c9e280db07fe523409b801b06f64abc00a80ef07ba0f8428081531c5632320a9c3dd07c214049578015074e0c94185838d0b9d04de04b849106f618c40e580ed005217e4957800f07ba543c1f093c507aa0a6c79e827b14fa312206dc097092217e41ee863102b600a4009950f07c24f145508325251a036c2749547026e054c8678084826f17e455083dd07c20754148866081b7543c38985710535025e159802981b600a418f86b9092100a618f85f901b609b435f833d255e0c4400680210c22577400980290022543c1f093c5294a35b42de8ff320663f747e590352012409c81090131a76025a06dc0130bf20f7426092af00520054a8793c50e821d7c3ac876101b60084583800d03761adc1e382911ada0c442de813681b70de42fc83fb01b6004c95780112a1e4f142ea8ca3091a0b0c6b6822f0921036e2fc950f0ebe0a7c957800f217a0cb40098011278a52946b680da853f008405d895481b7543c957802907ba13043a0831101b604de7f9903520d2408206dc3790b79004e68a801301b61ffc3ac83e71b15004e68a829f0bf20f7435d8137255e004c1f082c9056717e4a879386853f1aec16f405d80ba14f46f24289ab0a0a243d3429994ca07a20bac175046d0a3606391a10bc10a2e11694da850b543c2e0955e8427084c379877b03da19ac0df428181c6084a136c641001a18ea125ccb70055091e125824683ab0c941c881d50a01)))) (q (q (ReplayFast.packedGroup 6 0x4da067c6891a0d0336a21871d0e7a0e943ee87cf019a41ec06d40cd8e7a0e943e78b950ac201bc0244095804249d2024cabb004206fc0f6877b13020e7447882470de6210ca254037806e0e9413f4037960600dc2c18ba6806f0e8458181210ac2033c2bf8baf0256287c05f80d101ba03443c0899d025a19dc01b809500920da40668023291d04b63c08804812b1e0400080378cea19dc3d98801006e1aec1749339174a152404a40dd96d62e4450f80bf177a284433887fb257a513c000909d175203745ba412b874229cc10c8021177a2e445b593fb018a19c469e889b113e22645d48885108a21ac2a282a7025a065c0da81bd170e05341548b750e3a005c0a78251025e2e940958500825f1e043ff80690b522ed410b817716fd04b696684a3131104ae251852d176904a618e84aa824315e4581411b83d64ffa01ec1d7000100c6018803d1fe502f619f80bc809f11bc02740ff803e124204cc46f013103f6006818681ab1cbc29f4025804a16ba066c5db095102f61758278816f1f5c2cb40a180ce174204ad5cb2119024605d837c81070d8468340818aee57c203fc21f0af619bc35987c322a901d6048811e80df002483d40698e62521202ec491000101565508768807f264411b402d8902000200ac03f27ca034400a803f0042007c08a802d0bb2015480b83df25aa482c2e4805d17ae125202ac115003e00548f7920b083e4802016c015022a31ac00f80211356482a00ac0d1005a01540348015022a00844ac867f002e260c4d54015822a0052034c115005a005402a8271005a01a414991d880d30454138810d004209f4901919723d20b0433f803d05da46c400b823913060e742398c2480ab04540168b1f002900b6138805500d2034408a8423005901a6034848f050a00fc1ef92d50b9201742e08f5f202e019c08a88231306478c2d787d90012009c00b80a31b8101a6794811518d6045413886e50059015602a901724050176033803f11a602941e880cd104616ba02ac03f29b209c40688021022a46c4165802d0d4e2fc2029c021072d014600682a4809f51f437240498ca61a0433e87ad00fd01062378481247628ba01dc535151900e632f8b04805f0c142b7911f023500a63f6866d108d00261bb9425001200841ba802906ee190c1b582f11a1e172c13a80a080530dd4138800904620e54137400986ea119471e8009169e0c74014867121e60634536402980422e8a004ce3d00420ddc3218bd708ca2d3c7e3828f0ce244cc178887b185e0e641548c7a800b17dc13640018002002418c920e8003451c01680012416002490780150bfe00ec8758ec1239604b40149199047a00e4020902b12ae00bc0c689dd1c22132407f885310b2481c8fa886310ee209494486e10c3a0b4c93c8de5010642542ee82d9064e0014028804f043602f432382b105fa0c043bc82408083472c0208039805a1304138802fa28e0004905803b21d640ac4ab8d8e805300049058283005200ec8758001241600e4141824d10b220940208b69205500b6017802d00830024907950b002900be0008009241e0c7c152402d805a000401d90eb20560634004920f002a13bc903812f098209f4905952d228d00b6004920f2aae0052014c0012416179c01d90eb0012483c00a84ef240e13d490484c10bfe539496a8028800300540008cb720550006017800d005a002490780150bfe01d49c38041240e00ec875802f005a476c03a80010012483c00a84ef0dc617fcad1829b0c2617743aa875b07ce177c9448424808301d4017802d0536184c8ed803b228e568c875800d031e002490784c9025e05e42f6920d041e04da017c02d04960052016c0150012483c01d90eb06a21d7c65b914720560f2c11a818d005a44248fa83c900aa01040b5802f062a008404d81872396483409685ed0092093c0b68e9b10a62164405883b016e394c84a84d92a924822024c0150c4226e403480470bc20252020c015196e40ac004920f005a00ec875818d228e46640ac920d0136192c0b2402d807643ac00a8cb720560634004920f228e1d7c2ff827d052a00348cc813302b2207c906880d264e180c01691f52622017428492070dc213bca088b47097612dc0d781430295005600a803b121a47ac8a384bd1acd005601d90eb2056063448691eb0012483c8a3893323960c549d291da801300ec875800923d60054020902b031a27ac0294041897a00248f5803b21d623bc8a34015801247ac8a3803b21d6137c6b3803b21d6476c8a384df001247ac9d284bd2055002600a8041001232dc4414009807643ac8a38039002a476c0c785f10e9a2bf490386f1064a0bdc26f8ec113520bd4a93885310b2215c004812b0252218c41d8903111205542b986fb06ce04f410e8e910b761b3c193889b113e051c442813b23660cdc16d82b4808300ec875801523b6063c3a691470be200e426f8ec12056068c02086250a4e05e417a920b10b2215c0958129044e4f1441d8903212a05542b980fd02423a4200ac03b21d6451c00a827d1352216441d80492056251c09680528093451c2f8803b21d6005413e803909be32dc90587490101005602991470be200ec87584df025a005441c883b10ae24944d488e52a02373c3a0920b196e4f142fc80d51372026c6274015807643ac4a380148083) (q (ReplayFast.packedGroup 6 0x1c010836f010a096ca52809d0d822c4c243887b2065024618f86b880af00c40038021074a015a046c22d000e2f0a042c15b20e101f603e808504460d0a042c0cf15c2341a03ecbdf196a30844a28c7080e745141479028806b0234550803480cb129c02c4035806a019400380bb011a00241a881cb01da00442378f3d00e6262464080e080e7001c01a90cf039603b479e808d00ca0dbc00880bb001200c41a8823723161ebc93c8085020229a403984af073a32ca039c46f004219b406b8ce4806b0234032836f000e02ec01881cb0022045ca17804725aa17042e185c900e6213411b918b1d3201f401a84af0f26239a039c1cb01da001c01089891d32524c039858d17e9023603280310022001c04680910322558c278848a81230c7c032408d80ca0024003831f012101960038011054a01941a2912c80cb004402a405790f6462a024c5f904d900d65ca92b12a0900be0188803025a4c62003c00704e2007c43f94252c0e04540178035285600846b680570cfe3114066857c806b00c46b6402f805e007c1388007058209f408a80492442019404680a917c6453c84e9605006a47c434d9569090a215cb129213120605fa054c00705820124910827104fa023487980b9229d0236024801f05824872032c00705820124910801f00c90126024874280cb1d2490e402f847e001c138808702220464058834f270600bc294932880930124032839d0521019602494b1022a0b045514049997a001c00f8021002e1234294876904e25144032856107420e9416081150092095c92b4065800e0b041ce9383003e09c45ca868f002e0e9408a8021298e019424680f30a52371cb128d71290a16b2032c39d27060a449ba400784e202a404680072aae0192046c71d011a581a054c7b31c75023604687111c75023638895570e2e09c4032c27d022a00842a78ca5064631f443d84dd1775008e1aa8b1c800f1c2c38b871f04e2021c04481150222046400f8021063e0c641918725078201941cf828b1c56069c27581cb1012008c04680070c3a1a2c10094a501521772046c70b04e2007c18f87250e3e008c1e0808902220464046948d13a217742088ae8811b007c18f83c104e21c9438b871f022a172c134847904123b2c30d4065811a13ac00f831f078209c439283190e161c5c38f80650b961874104944280cb007c1e082710e4a021c01085dd015609ec178880900c902ae00f83c104e251442b885950f12072a046c01f063e09c439283230e2e555c08a9375039609c40438089011a103ca548026811b072c22b811513a21d1a032c271003e1c940438089074e06c46c4878b0b220ae415e91a100c900ee01d8c0e80c70634871405f98fa06341b840438d761adc010801d1002003405781bb0b62166c9c2863c808315dc956403d807a00c433f809b0ed218042c49606807b00c42c785950a0600f425981df073619fc02f8325123255040c080430156429201ec67f0042163c281859500620c9448c839b2a82074c314852f0e7a03e2009c0130a8e150440c403180c6405c02083a50d4a00f40468021006202f41b683ad144a09ec0bd40bd811a00841978062807b010404680210a9200f41cd9490807b023401085490079027e32a94b12a26562a031c031011a0eb42fe9591011a00c401083ad22e605ec2fe836d00820e9400e86a51aa650147c6827b02c6018c12f92c28127072c01e404180620234010804101ee501424e4041811a00842a4808d004203440468031075a00c41b684630bfa0234010937b1f1a05ec3d3804100010236049808d0059024e248808d812600c4046867e812700c405d937b02a60502046c3792c3d016e1f3817280630234018812a807f019c2104031811a120404d813503ae0234240846f007e027c6a986a5017a130404680930d26007411b8403116a27144c8816100621544193833907b221341e188a50daa21dc17f805b06fe049ca4882d304ee003c50a40bd811a120405e88032c0d02f6046848103ae1a4ca99409f811a12040eb869308de386201fc08d0902075c349846f003a17f401f88010cea027c2b180ca813f17f409889ef07ed00fe09a81d708de118c01f408d8582008407f80bd023604cc04f81f3025e057c04640bd804219fc07f82710f5a1e8c2d3813703f609c401080bd023a567c000845107024f1a09bc271058207fc08e92c30002057c22881348213141c9a0810881ff03fc32782710582008408f82f9025e027c09940ff80a6008407f413582d200849e5412f8756273c97d8271025e2e8c1c7844111cd04be08d82c104e20aec08d82c106a20024099809f25f60eac138815f025e0e3c473808d0882273a046d00b011904be331812e82670eac00482c106a2198c8208237174604be5c6846f077a2dca08dc05301fd027e13890cf05820aec169809e81ff199472494d50cfe0b0407f92c504ed03fe1609041046e2fd203ec27326121922035c38300d64c4c03e8923164d00ce019963c81fb007c24080ff000100ce15581f68027046c7484005807a00cc0dd8013001a4f3ca65846907fa02c488480050ad900ce07e875f100600cc969803c81fb0034097837d062200040eb80fd0c2d04be403841d007903f600682d301f904b6010801d0eb225ca095c549000104863538cea81bb051c3d340db8c22) (ReplayFast.packedGroup 6 0x4e00080078026001c388961e800f00ec00d8013073a0e8400b8053006a001c010805700560d4418e802300b2154c28393410a9e2efc6664059957611bc398806303e9015e00d8007005600ec00d8007025100ee00d8007005300c40154023802615845ca805307422aec00d8035000e11bc010831d095653fc011850702124d043c0861f199a038c2b340238eee004a00dc02900a6015c153801b284a511404a86d927f622644358bb2803701641bc80570582004c11f871101de008c30f8faf002e00ec00d80f30306080a02cc37900ae0b04009823f0e2203bc2b0839d1f5e014c0148abb08de0164031c10114d20eec491889f18f22114a98405780261e4401a800700ae018c3a0871106f2479481191d51dfa136c2b4406380ae09f40098791006a001c01094252c0e1c7405d91e52046475404591e113f6549202bc013073a0d44009801700a600d402b803b2886581c777873d0302520c0db80170b4a154c6d7405786a2004c00b93f50052006c30f80230949006e1a8805300522aec009846f00363ebca2282810129006e1a8805300522aec009846f0042510c0808a690e22492400d8561172a198c02b838718c90166a1281f52491015eb0b86aa803711bc01093d3003602cc1aa80e3182900ee4b581b280530e840094023ac82004e010801300463392009c0230026014c01080290462346c1788009072a2fbc674866f1dba015c5c38ab106ca322a014cabb08de00846028063192d008e0118013000e0024015402388de00a40298023007601fc2bd93d30042326201dcb2708de2ffa014c01300a600d423780290076016403b8a6316620d7c29a892316be1584298852b16922d4438b806480b3008402c8cb880ef00a403b406580ca13f203bd695193900ee0108ba316165a545cb40298046014c5a082f1004200a40428afe80530bc41188d1b005214d43358c3c805308c468d807c8047004c0298b0d00522dc4546803b17ca08c468d802280772a34237835f0dcd00a60298b0d004219145f8401380a6008400982311a3600a403b8bf1161a191401d40778052004c1ba800704620e54178823b1a36014c03b808314c62c5c0408b24810708c468d82f1072a01f41ba8085010619ac60e40858cd62a6a041ceeb01030aa40039013032646aa03ec0211a5614d457f407788de008403b808114be01f4559408188de0084112808116461dd4a044081800e11bc01080c50ce619fc99d8edd029a35ea03ec4531d1e23c4421857b28920b34a84407788de01fc03b822500fa1f0c040407d88de089429a949f0d6500a6010801306ea001c118839505e208ec5f78ce900fa32243378edd0cfe00a203ec0130462346c1788bef19d2015e616846f00422514939402980a611bc0108aab000e40cc8dc802903262ac2014c021055230dc54a8219031600a2011c535181d004e13e80531576015c011807d00422fc46938b571962072ca26889f112a004c44c886b11862114237844b018a160cb37943d0332111c224939d0ee222e203ec0530046015c55d827d08de072c225807d16562f7c65a83930fda071c2c180830d5a0f1448d89150ee22114461886b120a06640e2844705ae1e6c45c89a881071fb43e186890f32308449d93cf10de0a9c16a407d88de018e68387c317de33a41c181f88047014c02b806300fa5a5423780531576015c031807d0106008433f8a630a6a2d7c1bc8023019e2c5a011ca630d52008c8f140838aee020a03ecabb08de1c3c89b87c326fe3272031c05704fa00845f8805308de01645968cb9157e3a3c2bd88f1108621ac46080c5089259bca678d6680b311bc5ff80210109015e029846f0042018c02b8bf100b201f4042c38716b901f6010867317e10166010825280af018c029846f00b22c3402b969b17b50166337805780c6015c029846f044230cc64e853527a6042c67780590c3e0de43a740638042301202bc6a9006a001c2378021180a018c05d807d17e202a402b407d80423014110803508de094c042867300f90216491843f23a901f6010825306aa0212031c021180a088429a95070e2e14c46ba405780c64752029c39f074a014c1a88057000e11bc143831f0175014e02983a500ae001c1cf8e3b011a024403e80c9018e027405580af15164862057c053073e0e9471d808d00fa032406380ab000e015c0488719018e03241d28e3b000e46842388b2f1af502ae0108bf1074a015c110843d01521474a7c866d0ccd02a633687b4813b031c064810f00422fc41d281e30c561a0c8d087b50cda1e5c1d28e3b00ae06e401a80a9150a47c48798523013902a60038d7a80fb001c02b83a51c760234048802117e20e7c116846f1e7a3e8407580e701d203b41cd82990ac202a4092807c81534f4c53f8bc51b1a2f92048d5a3132902361168007011a0e6c1378d6c811b0244046409d82aa20e442b939d229d024601a839b03ce4e0c019408d8192043c0298057045a00d4003808d23e244440f39219055600dc12e95a327ea0a3432b408d874a001c0108c05044214c484181671a1102163388c6c80a7014c04640638cda10fc4918be480a70e9402991e30442001c81181e100c5015e003827d00560c7413e8057010a00c401a800700423cf455186091ccd021602b8091074a031c01a803100ae0c7c299827d0372))) (q (ReplayFast.packedGroup 6 0x20b44798e8f0a6a327464d80431be5008e01680231742004c51a8acb00f236d401c835106de339c6fa889f105e04140608bee807300b400986288047008c00080130072008c1d2803b124615e436c403b80460ee4016800106a211dc021923c8047004c3fe8023077200b401d847702a100ee399803b06a208ac130403b80261ff40a88023804628ea01cc029003a010c24b40238042008c01c80008047008c0168ba7044e0ee4010846f15a2067c03c83bf08f6227c662882f0fce00ec2578b4b1682338c39884a329e2162422b8558807733a49758039947611fc674402d807600b401c9424805b01343c88039007a0ee401f80210d4601ac0168a0d2b7e2b2a026c00d005200e4010808f004500f601e8021009900f6a228039900600341bc876b001a00a45e0402d805a00544f4800d00520de4538402d802a00840168a392b7e339a016c02d0a6a315c3938223289a14d444c89050ce61fac00a83b9007e34bc435889b110a225c3f88791075200840498a351996337462b852d0182537c66a82d504a23664153876f029e041c5b182dd060500b63398015077200b401f836d0052478a016d2ab002b2b3467280150a62333200ac02d003e005464c8039167a33943fe803c8073004c001800719ca005466f822d03ae2fb44e980c9018e2fc401c81a50352317463d8a77218230ba016c01f0012556404a401f892200b200ac01519ca11fc07d805c802b28dc0278c99002a007c676404f874208c4001800702462fc200aca37159a004c00a81ab007308b45668013000627a467281d717da1a1406480c707f1007e5668ce5012a14ac0348cd6802b088c3f8879107724a8444f8845167a11bc00a8455003e333467285350af62924675852b038a4fac0f88cd7029a063c0c68c7b0e2e02b42518503020650a451b80031c6e582200fc581299d005605a846f167a02fc51b811f0007000c18f80070006000413882930062008400a86e5092a524c2ab8424802b008400f80030062001c0008a19007251dc027950f0b9213045e98271010e09f41a8831d03a200540dc844f0699013e8a69151229e1d240904039800600c40038001009e00e41a88c1b03ce0052027c543229d00e60018031000e03c2001c007000200e40018271003e0084372804f180e30fa01cc021003e000c3c78c3b04e2022400380390226043488880010e4a08543728c3f2ca21a0c34583c08073007c00183e3000e306a001c0030072014c0038001074a2de400a913e800700e41d08002807309c40098039009e1f4400386e518d6014c00f8087011203b4392806f00064754a218437211a16349f24039810e022400986e501da007c003872500721eec028823100ae1e74345814501410146a219489074d00e604480130dca03b400f800700a208c402b907b0fa2260cb2883c10d1600e43d340518112004c372800328865094076801f000e0f0402895850f4e044c23480a50071015e118809880a7014c118801f000e0004138907b0e4a021c3e894430dca026407689830b1a38da029c01f002600840018053202e09c408991e323c20f0439286a704a22fc46758acd1932549444080a50a5a316404b92ed19ad014e001801f002600849bd80531c5e2fc2029c00300a350ac16089a6809b003401486f8806b00a4362401b805219fa001c01b094a0d4423b8a05221a0134344805100a62f9c1d28059000600d4af0875101c5000e55b8b27043231bc154819b00060bdc1c2888f10e60b841288af100ad000e15492ed02fa324c0b88003191e016c06c8a29000e005ca3e868b07fe18641a4405b875e0672001c3af01ca238c439800280b3014c1ce8be680a7013400d910d00a228142528351030a014c55b8c6f2912015e2968c9280a70134337801b00a228140c2803506c63c24557839b14a90146502804d0d12326c5678035044601443688be680a3326c01a804d140a0e9459f86711e11013601f95ec803711dc1a884a504ca00fc00d9451094900fea21847708c212941a88a75140a0084a2286eb006a3c1401094450dd6030488640358dda11dc237803f06c6013401a8a46809b0084a5f403f8b3211dc2378035090500f666f924517e100ee2378035841600a6018809b006a11bc6f78261007600a43498157288500ee0eb8035806a008400e8031009a18a407b9606806b00c40d6800100621aec01080c3007600f400080350d2600a4af38194807b00d4349802908da03d491c80010d7a1aec010803104c24dbc06a873304f6030c314403b8002194c0b9403583960002014c0510076019c014809b004200740189135007e00f430e868b2c5600d44b292dd14a215c43d3846329220adca4e90f92c0d00fe010801d016e169a014c09b0062014c014803f0d160a8a01fc6bd2abe456401f402980a61af404d803100521a2c01f823726de46ba029c0510d7a1ad402985a700b5014e39c8021003a12fc0b9865500621cf43d3815c80a309c4014403d8062026c14e40358a2258ac34985a7006200f401a86bd00b500f60388021293a014201ad62b0136008401d86930d92258c0388a251f72123c20285110b4e00d4251925508d2562cac2809f040e07fc0d089b5007a07a201ac5110062026c130803508be037201dc03101360a9201ac0db006206846b840238cb22b4200dc0fd0535) (q (ReplayFast.packedGroup 5 0x2478e831f252a1d245d2918b071e010c2188072800b001c00a8025005a00140058029001235b4007803914da0c7402f4009805a00040058029003640cc81484311f95001e00280290002002c0088424800b00a4000800b15450006002800104cd001604980010032002400280070002008a002c093005a00040048005026a00dc9838055007d00160008019149d00060498693000a0004401800c800b0014000c00128490016002801101260c7c3498001001600a4010832d0c5a18cc32d8041002e1ba4451856b1711001e31e802d007600fa000c001006a002c0148d6d004a0c7c00c8001102e1cec9c194b10c22007c1088049063a374c3c68817003e02c4005802d00962f4400e852507ea001c009848906122282012c02d03b100060008029001635b2000c0192706374c833956d005a0d3c0158001025a1b2c544400188de00a4348802d00020582011c00b00522a5a00cc02d04e1002e0168271001600b4015400f801e0064561401f8d2600ba004c0290011005601493b4801b00a4361400b801a002c01a846f03de1a8c00a8001007a0e7c1be400b863e00540f0800b074a06e443d803106222232006c003002a0784005831f006200340f393410a66073c0ed81b90a0e024c01980f108b60f4c2f0806d173601ec58984872679002e9e28047002a073c0f381e103b600c491892d5282614042e0800b000607bc5e080930d26008c670400b801615d42888513004a009a001c003003d001e003816e8087000c0304041800e0912013c00701bd008600385b0803b001c4a9401b800616f200bc0070f09005600180d08027001c01340098d261ea2003c01d0007000c01080148007004c0eb80070006047c05a801b001200c41a880130006008423e85992ba63ae43fd889f1132211443580170082011c02280c9092a30345e7867117660a9c02184330a15010e4a5960c802f03b400d80090026001c01080190146029c0639651092a119c5e787d9002e509a020c0d3000e000ca0b401b8026001c00181d701da3fec0d6803d00362aec01080132baa12540eb81ad000611f433887fb16764a84062889f112e2264422887110d62ecc15393cf185a1a24a60961918f2187c150825105ca07c40e1839d0705006e0098003000e08c41d0801b2b3e07ec03a838129a500f601680148077200c014826126de4ed40ee403980524c3c0ba4023876248c496a80930a021704889871480030004011802d002600e45c68a29192e2f6c55b8079074a32743f78040807300041b589e6800300b4000801306d618a2000c01300462c9c514802d171a2adc03c87e700462adc5938c970002) (ReplayFast.packedGroup 0 0x18019004a00b4000800b0052001c01a80051006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38354 : (runProg 6 (evenMask 217) (s38354,get4 s38354 0) p38354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h44 h76 h82 h86 h88 h90 h94 h100 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38354 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3292 127),(R Z6761 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z745 79),(R Z4710 u112 112),(R (R Z7543 u24 24) u88 88),(R u79 Z745 79)⟩,⟨Z1817,(R Z5406 u86 86),Z1817,Z1817⟩,⟨(R Z2593 u82 82),Z6134,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R Z165 u36 36),Z3572,(R (R Z6932 u24 24) u88 88),(R Z165 u36 36)⟩,⟨Z973,(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),Z7841,Z973⟩,⟨(R u38 Z2046 38),(R Z5689 u112 112),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6264,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z366,Z3771,Z7104,Z366⟩,⟨(R Z1259 u26 26),(R Z5056 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2185 u108 108),(R Z5847 u112 112),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2992,Z6446,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4106 u76 76) u112 112),(R Z7291 u82 82),(R u79 Z557 79)⟩,⟨Z1464,Z5244,Z1464,Z1464⟩,⟨Z2367,Z6018,Z2367,Z2367⟩,⟨(R u127 Z3153 127),Z6619,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3352,(R (R Z6793 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u15 Z763 15),Z4781,(R (R Z7566 u24 24) u88 88),(R u15 Z763 15)⟩,⟨(R u38 Z1926 38),(R Z5460 u112 112),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2656,Z6159,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z221 65),Z3619,Z6968,(R u65 Z221 65)⟩,⟨(R Z1020 u82 82),(R (R (R Z4981 u36 36) u76 76) u100 100),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2109,Z5733,Z2109,Z2109⟩,⟨Z2855,Z6339,Z2855,Z2855⟩⟩,⟨⟨(R Z403 u88 88),Z3843,Z7170,(R Z403 u88 88)⟩,⟨(R u90 Z1330 90),(R Z5134 u112 112),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2241,Z5866,Z2241,Z2241⟩,⟨Z3012,Z6486,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z632 15),Z4243,Z7341,(R u15 Z632 15)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R (R Z5273 u36 36) u100 100) u112 112),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6046 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3211,Z6660,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3451,Z6825,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4892,Z7620,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1942 38),(R (R Z5588 u36 36) u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2697 u100 100),(R Z6188 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u38 Z263 38),Z3672,Z7020,(R u38 Z263 38)⟩,⟨(R Z1071 u86 86),(R Z5010 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2136,(R (R Z5765 u36 36) u100 100),Z2136,Z2136⟩,⟨Z2906,(R (R Z6373 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z446 65),Z3881,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u65 Z446 65)⟩,⟨Z1381,(R (R Z5156 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2300,Z5960,Z2300,Z2300⟩,⟨Z3071,Z6559,Z3071,Z3071⟩⟩,⟨⟨(R Z694 u30 30),(R Z4454 u112 112),Z7432,(R Z694 u30 30)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5310,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2525 113),Z6078,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3237 63),Z6710,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3505,(R Z6884 u82 82),(R u65 Z115 65)⟩,⟨Z940,(R Z4919 u76 76),Z7741,Z940⟩,⟨Z2016,Z5637,Z2016,Z2016⟩,⟨Z2750,(R Z6220 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z317 15),Z3735,(R (R Z7082 u24 24) u88 88),(R u15 Z317 15)⟩,⟨(R Z1151 u24 24),(R Z5040 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2153,(R (R Z5781 u36 36) u100 100),Z2153,Z2153⟩,⟨(R u113 Z2946 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 Z495 90),Z4006,(R Z7231 u82 82),(R u90 Z495 90)⟩,⟨Z1412,(R Z5195 u86 86),Z1412,Z1412⟩,⟨Z2348,Z5990,Z2348,Z2348⟩,⟨Z3115,Z6590,Z3115,Z3115⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z4565 u36 36) u100 100),(R (R Z7509 u24 24) u88 88),(R u94 Z714 94)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5370 u86 86),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2542 49),(R Z6104 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3259 127),Z6736,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3316 u112 112),(R (R Z6765 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z749 79),(R Z4738 u76 76),(R (R Z7548 u24 24) u88 88),(R u79 Z749 79)⟩,⟨(R u38 Z1880 38),(R (R Z5413 u86 86) u112 112),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2598 49),Z6139,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z179,Z3585,Z6945,Z179⟩,⟨Z980,(R (R Z4949 u76 76) u86 86),Z980,Z980⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z5702 u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u63 Z2815 63),Z6279,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z378 u24 24),Z3794,Z7131,(R Z378 u24 24)⟩,⟨(R u90 Z1267 90),Z5071,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2189,Z5851,Z2189,Z2189⟩,⟨(R u90 Z2998 90),Z6460,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u44 Z578 44),Z4122,Z7295,(R u44 Z578 44)⟩,⟨(R Z1471 u30 30),Z5255,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2381,Z6024,Z2381,Z2381⟩,⟨(R u127 Z3164 127),Z6626,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨Z35,Z3392,(R (R Z6798 u24 24) u88 88),Z35⟩,⟨(R u15 Z767 15),(R (R Z4849 u36 36) u100 100),Z7602,(R u15 Z767 15)⟩,⟨(R u38 Z1930 38),(R (R Z5467 u36 36) u100 100),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2670 u36 36),Z6166,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3637,Z6978,(R u65 Z232 65)⟩,⟨Z1025,(R Z4988 u76 76),Z1025,Z1025⟩,⟨Z2115,Z5737,Z2115,Z2115⟩,⟨(R Z2881 u24 24),(R (R Z6352 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z408 1),Z3854,(R (R (R Z7174 u24 24) u82 82) u88 88),(R u1 Z408 1)⟩,⟨Z1343,Z5141,Z1343,Z1343⟩,⟨(R u44 Z2248 44),(R Z5871 u112 112),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3035 63),Z6534,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4270 u86 86),(R (R Z7398 u24 24) u88 88),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5288 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6052,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3215,Z6667,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3460,Z6846,(R u65 Z70 65)⟩,⟨(R Z886 u26 26),(R Z4904 u76 76),Z7631,(R Z886 u26 26)⟩,⟨(R u38 Z1950 38),Z5601,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u49 Z2706 49),(R Z6198 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z284,Z3690,(R (R (R Z7039 u24 24) u82 82) u88 88),Z284⟩,⟨Z1082,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1082,Z1082⟩,⟨(R u44 Z2140 44),(R (R Z5769 u36 36) u100 100),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2910 u88 88),(R (R Z6379 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z452 65),Z3895,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u65 Z452 65)⟩,⟨Z1389,Z5177,Z1389,Z1389⟩,⟨Z2319,Z5967,Z2319,Z2319⟩,⟨(R u44 Z3085 44),Z6568,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z702,Z4482,(R (R Z7493 u24 24) u88 88),Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5341 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2529 113),Z6087,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3244 63),Z6716,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3527,(R Z6901 u82 82),(R u65 Z126 65)⟩,⟨Z950,(R Z4925 u76 76),Z7752,Z950⟩,⟨Z2027,(R Z5649 u112 112),Z2027,Z2027⟩,⟨(R u38 Z2761 38),(R Z6227 u82 82),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3742,(R (R Z7087 u24 24) u88 88),(R u79 Z331 79)⟩,⟨Z1168,(R Z5044 u76 76),Z1168,Z1168⟩,⟨Z2167,(R (R (R Z5785 u36 36) u100 100) u112 112),Z2167,Z2167⟩,⟨(R u113 Z2955 113),Z6412,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 Z505 90),Z4030,(R Z7254 u82 82),(R u90 Z505 90)⟩,⟨(R Z1420 u26 26),(R Z5202 u86 86),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u38 Z2353 38),Z5995,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3121 u108 108),Z6596,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z719,(R (R Z4578 u36 36) u100 100),(R (R Z7523 u24 24) u88 88),Z719⟩,⟨(R Z1786 u36 36),(R (R (R Z5375 u36 36) u86 86) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2546 49),(R (R Z6114 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3264,Z6745,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3323,Z6777,(R u65 Z20 65)⟩,⟨(R u79 Z754 79),(R (R Z4747 u76 76) u112 112),(R (R Z7554 u24 24) u88 88),(R u79 Z754 79)⟩,⟨Z1913,Z5432,Z1913,Z1913⟩,⟨(R u113 Z2623 113),Z6144,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3595,(R (R Z6950 u24 24) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z990,(R Z4955 u76 76),Z990,Z990⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R Z5710 u36 36) u100 100),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u127 Z2837 127),Z6292,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z386,Z3823,Z7144,Z386⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5086 u86 86),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2229,Z5856,Z2229,Z2229⟩,⟨(R u90 Z3004 90),Z6468,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4150 u36 36) u100 100),(R (R Z7308 u24 24) u88 88),(R u44 Z583 44)⟩,⟨(R u94 Z1482 94),(R Z5264 u112 112),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6031,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3177,Z6632,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3399,(R (R Z6803 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z792 79),(R (R Z4861 u36 36) u100 100),Z7608,(R u79 Z792 79)⟩,⟨(R u38 Z1934 38),(R (R Z5471 u36 36) u100 100),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2682,(R Z6175 u82 82),Z2682,Z2682⟩⟩,⟨⟨(R u65 Z239 65),Z3644,Z6997,(R u65 Z239 65)⟩,⟨Z1046,(R (R Z4998 u76 76) u112 112),Z1046,Z1046⟩,⟨Z2122,(R Z5747 u112 112),Z2122,Z2122⟩,⟨(R Z2885 u24 24),(R (R Z6363 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u1 Z421 1),Z3866,(R Z7186 u82 82),(R u1 Z421 1)⟩,⟨Z1356,Z5147,Z1356,Z1356⟩,⟨(R u44 Z2255 44),(R Z5887 u82 82),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3050 127),Z6540,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4294 u86 86),(R (R Z7403 u24 24) u88 88),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5295,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2478,Z6066,Z2478,Z2478⟩,⟨Z3220,Z6691,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3467,Z6860,(R u1 Z90 1)⟩,⟨Z917,(R Z4909 u76 76),Z7648,Z917⟩,⟨Z1989,(R (R Z5609 u36 36) u100 100),Z1989,Z1989⟩,⟨(R u113 Z2731 113),(R Z6203 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3703,(R Z7045 u82 82),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R (R Z5020 u36 36) u76 76) u100 100),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2145,(R (R Z5773 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u49 Z2917 49),(R (R Z6388 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z480 u26 26),Z3955,(R (R (R Z7214 u24 24) u82 82) u88 88),(R Z480 u26 26)⟩,⟨Z1394,Z5182,Z1394,Z1394⟩,⟨Z2330,(R (R Z5975 u24 24) u88 88),Z2330,Z2330⟩,⟨(R u44 Z3091 44),Z6575,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z706,Z4510,(R (R Z7499 u24 24) u88 88),Z706⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5350 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2533 113),Z6091,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3250 127),Z6727,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,(R Z6907 u82 82),(R u65 Z130 65)⟩,⟨Z961,(R Z4931 u76 76),Z7792,Z961⟩,⟨(R u38 Z2032 38),(R Z5659 u112 112),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u38 Z2769 38),Z6235,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3759,(R (R Z7092 u24 24) u88 88),(R u79 Z341 79)⟩,⟨(R Z1179 u88 88),(R Z5048 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2171,(R Z5819 u112 112),Z2171,Z2171⟩,⟨Z2965,Z6424,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z519 15),Z4046,(R Z7264 u82 82),(R u15 Z519 15)⟩,⟨Z1427,(R Z5207 u86 86),Z1427,Z1427⟩,⟨(R u38 Z2359 38),Z6000,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3126 63),Z6603,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4586 u36 36) u100 100),(R (R Z7529 u24 24) u88 88),(R u15 Z732 15)⟩,⟨Z1791,(R (R (R Z5379 u36 36) u86 86) u100 100),Z1791,Z1791⟩,⟨(R u49 Z2550 49),Z6119,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3268 63),(R Z6749 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3327,Z6784,(R u65 Z24 65)⟩,⟨(R u15 Z759 15),(R (R Z4774 u36 36) u100 100),(R (R Z7562 u24 24) u88 88),(R u15 Z759 15)⟩,⟨(R Z1920 u102 102),(R (R Z5444 u36 36) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2634 113),Z6154,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3615,(R (R Z6955 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z1016,(R Z4964 u76 76),Z1016,Z1016⟩,⟨Z2104,(R (R Z5714 u36 36) u100 100),Z2104,Z2104⟩,⟨(R u127 Z2847 127),Z6303,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z397,Z3830,Z7155,Z397⟩,⟨(R u94 (R u90 Z1321 90) 94),Z5120,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R Z2236 u108 108),Z5860,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3008,Z6478,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z620 15),Z4210,(R (R Z7313 u24 24) u88 88),(R u15 Z620 15)⟩,⟨(R u94 Z1530 94),(R (R Z5269 u36 36) u100 100),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6036 u82 82),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R Z3201 u30 30),Z6648,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3417,Z6812,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4866 u36 36) u100 100),Z7614,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1938 38),(R Z5504 u112 112),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2691,(R Z6182 u82 82),Z2691,Z2691⟩⟩,⟨⟨Z255,Z3661,Z7009,Z255⟩,⟨Z1064,(R Z5006 u76 76),Z1064,Z1064⟩,⟨Z2131,Z5751,Z2131,Z2131⟩,⟨Z2896,(R (R Z6368 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z434 65),Z3875,(R Z7195 u82 82),(R u65 Z434 65)⟩,⟨Z1369,(R (R Z5152 u36 36) u100 100),Z1369,Z1369⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5956,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3061 127),Z6548,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z671,(R (R Z4330 u36 36) u100 100),(R (R Z7409 u24 24) u88 88),Z671⟩,⟨Z1606,(R Z5303 u112 112),Z1606,Z1606⟩,⟨(R u49 Z2515 49),Z6071,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3224,Z6700,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3495,Z6879,(R u1 Z101 1)⟩,⟨Z926,(R Z4915 u76 76),Z7676,Z926⟩,⟨Z2006,(R (R Z5614 u36 36) u100 100),Z2006,Z2006⟩,⟨(R u113 Z2739 113),(R Z6211 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3726,(R Z7052 u82 82),(R u15 Z308 15)⟩,⟨Z1129,(R Z5034 u76 76),Z1129,Z1129⟩,⟨(R u44 Z2149 44),(R (R Z5777 u36 36) u100 100),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u49 Z2930 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z484 u26 26),Z3982,(R Z7221 u82 82),(R Z484 u26 26)⟩,⟨Z1402,(R Z5188 u112 112),Z1402,Z1402⟩,⟨Z2343,Z5980,Z2343,Z2343⟩,⟨Z3106,Z6580,Z3106,Z3106⟩⟩,⟨⟨Z710,Z4550,(R (R Z7504 u24 24) u88 88),Z710⟩,⟨(R Z1736 u36 36),(R Z5361 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2537 113),Z6098,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3254 127),(R Z6731 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z158,Z3555,(R Z6915 u82 82),Z158⟩,⟨Z967,(R Z4936 u76 76),Z7801,Z967⟩,⟨Z2039,(R (R (R Z5668 u36 36) u100 100) u112 112),Z2039,Z2039⟩,⟨(R Z2800 u102 102),Z6248,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z349,Z3764,Z7099,Z349⟩,⟨Z1247,(R (R Z5052 u76 76) u112 112),Z1247,Z1247⟩,⟨Z2181,Z5835,Z2181,Z2181⟩,⟨(R Z2988 u26 26),Z6436,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4074 u76 76),(R Z7277 u82 82),(R u79 Z550 79)⟩,⟨(R u90 Z1435 90),Z5236,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u38 Z2363 38),Z6008,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3137 63),Z6608,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4646,(R (R Z7536 u24 24) u88 88),(R u15 Z741 15)⟩,⟨(R Z1812 u100 100),(R (R Z5399 u86 86) u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2570 113),Z6124,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3272 63),(R Z6755 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3295 127),(R Z6762 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z746 79),(R Z4714 u112 112),(R (R Z7544 u24 24) u88 88),(R u79 Z746 79)⟩,⟨Z1871,(R (R Z5408 u86 86) u112 112),Z1871,Z1871⟩,⟨Z2594,Z6135,Z2594,Z2594⟩⟩,⟨⟨(R Z166 u36 36),Z3574,Z6933,(R Z166 u36 36)⟩,⟨Z974,(R (R Z4945 u76 76) u86 86),Z7849,Z974⟩,⟨Z2050,(R Z5694 u112 112),Z2050,Z2050⟩,⟨(R (R Z2805 u86 86) u102 102),Z6268,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R Z374 u24 24),Z3773,Z7106,(R Z374 u24 24)⟩,⟨(R Z1260 u26 26),(R (R Z5063 u36 36) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2186 u108 108),(R Z5848 u112 112),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2994,Z6455,Z2994,Z2994⟩⟩,⟨⟨(R Z562 u76 76),(R Z4114 u76 76),(R Z7292 u82 82),(R Z562 u76 76)⟩,⟨Z1465,Z5245,Z1465,Z1465⟩,⟨(R u38 Z2368 38),Z6019,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3154 127),Z6622,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3355,(R (R Z6794 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z764 15),(R (R (R Z4789 u36 36) u86 86) u100 100),Z7576,(R u15 Z764 15)⟩,⟨(R u38 Z1927 38),Z5462,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2665,Z6162,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z225 65),Z3620,Z6972,(R u65 Z225 65)⟩,⟨(R Z1021 u88 88),(R Z4984 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2110,(R Z5734 u112 112),Z2110,Z2110⟩,⟨Z2859,Z6344,Z2859,Z2859⟩⟩,⟨⟨(R Z404 u88 88),Z3847,Z7171,(R Z404 u88 88)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z5135,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u44 Z2243 44),Z5868,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3018,Z6487,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z634 15),Z4250,Z7360,(R u15 Z634 15)⟩,⟨(R u94 Z1542 94),(R (R Z5274 u36 36) u100 100),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6047 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3212 94),Z6662,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3452,Z6826,(R u65 Z65 65)⟩,⟨Z876,(R Z4894 u112 112),Z7622,Z876⟩,⟨(R u38 Z1943 38),Z5591,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2698 u100 100),(R Z6194 u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z264,Z3677,Z7024,Z264⟩,⟨(R Z1072 u86 86),(R (R (R Z5013 u36 36) u76 76) u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u44 Z2137 44),(R (R Z5766 u36 36) u100 100),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2907 u88 88),(R (R Z6374 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z447 65),Z3882,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u65 Z447 65)⟩,⟨Z1382,Z5172,Z1382,Z1382⟩,⟨Z2303,(R Z5962 u82 82),Z2303,Z2303⟩,⟨(R u44 Z3079 44),Z6563,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R Z695 u30 30),Z4462,Z7471,(R Z695 u30 30)⟩,⟨(R u94 Z1645 94),Z5311,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2526 113),Z6079,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3238 63),Z6712,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3517,(R (R Z6887 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z941,(R Z4920 u76 76),Z7744,Z941⟩,⟨Z2022,(R Z5639 u112 112),Z2022,Z2022⟩,⟨Z2753,(R Z6222 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z318 15),Z3737,(R (R Z7083 u24 24) u88 88),(R u15 Z318 15)⟩,⟨(R Z1153 u24 24),(R Z5041 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2154,(R (R Z5782 u36 36) u100 100),Z2154,Z2154⟩,⟨(R u113 Z2947 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4010 u36 36) u100 100),(R Z7235 u82 82),(R u90 Z502 90)⟩,⟨Z1413,(R Z5197 u86 86),Z1413,Z1413⟩,⟨(R u38 Z2350 38),Z5991,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3118 u108 108),Z6591,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z715,(R (R Z4568 u36 36) u100 100),(R (R Z7510 u24 24) u88 88),Z715⟩,⟨(R Z1762 u100 100),(R Z5371 u86 86),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2543 49),Z6108,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3260 127),Z6739,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3317,Z6767,(R u1 Z15 1)⟩,⟨(R u79 Z750 79),(R Z4740 u76 76),(R (R Z7549 u24 24) u88 88),(R u79 Z750 79)⟩,⟨Z1897,(R (R Z5414 u86 86) u112 112),Z1897,Z1897⟩,⟨(R u49 Z2610 49),Z6140,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3589,(R (R Z6946 u24 24) u88 88),(R Z188 u76 76)⟩,⟨Z984,(R (R Z4950 u76 76) u86 86),Z984,Z984⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z5703 u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u63 Z2824 63),Z6280,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z379 u24 24),Z3797,Z7135,(R Z379 u24 24)⟩,⟨(R u90 Z1268 90),Z5072,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2191 44),Z5852,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u90 Z3001 90),Z6462,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z579,(R Z4126 u86 86),Z7304,Z579⟩,⟨(R u94 Z1478 94),Z5256,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2384,Z6026,Z2384,Z2384⟩,⟨(R u127 Z3165 127),Z6628,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3393,(R (R Z6799 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z768 15),(R Z4855 u112 112),Z7604,(R u15 Z768 15)⟩,⟨(R u38 Z1931 38),(R (R Z5468 u36 36) u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2671 u36 36),Z6168,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3639,Z6980,(R u65 Z233 65)⟩,⟨Z1027,(R Z4989 u76 76),Z1027,Z1027⟩,⟨Z2116,(R Z5739 u112 112),Z2116,Z2116⟩,⟨(R Z2882 u24 24),(R (R Z6354 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u1 Z411 1),Z3860,(R Z7176 u82 82),(R u1 Z411 1)⟩,⟨Z1344,(R Z5144 u112 112),Z1344,Z1344⟩,⟨(R u44 Z2249 44),Z5872,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3037 63),Z6535,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4274 u36 36) u86 86) u100 100),(R (R Z7399 u24 24) u88 88),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5289,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u44 Z2465 44),Z6055,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3217,Z6668,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3462,Z6848,(R Z87 u82 82)⟩,⟨Z887,(R (R Z4905 u76 76) u86 86),Z7632,Z887⟩,⟨Z1977,(R Z5604 u112 112),Z1977,Z1977⟩,⟨(R u49 Z2707 49),(R Z6199 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3697,(R Z7040 u82 82),(R Z294 u86 86)⟩,⟨Z1083,(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112),Z1083,Z1083⟩,⟨Z2142,(R (R (R Z5770 u36 36) u100 100) u112 112),Z2142,Z2142⟩,⟨(R Z2911 u88 88),(R (R Z6380 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z455,Z3903,(R (R (R Z7211 u24 24) u82 82) u88 88),Z455⟩,⟨Z1390,Z5178,Z1390,Z1390⟩,⟨Z2326,Z5968,Z2326,Z2326⟩,⟨Z3086,Z6570,Z3086,Z3086⟩⟩,⟨⟨(R u94 Z703 94),(R Z4498 u112 112),(R (R Z7494 u24 24) u88 88),(R u94 Z703 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2530 113),Z6088,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3247 63),(R (R Z6717 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3528,(R Z6902 u82 82),(R u65 Z127 65)⟩,⟨Z951,(R Z4926 u76 76),Z7764,Z951⟩,⟨Z2028,Z5650,Z2028,Z2028⟩,⟨Z2762,(R Z6228 u82 82),Z2762,Z2762⟩⟩,⟨⟨(R u79 Z334 79),Z3747,(R (R Z7088 u24 24) u88 88),(R u79 Z334 79)⟩,⟨Z1174,(R Z5045 u76 76),Z1174,Z1174⟩,⟨Z2168,(R (R Z5786 u36 36) u100 100),Z2168,Z2168⟩,⟨(R u113 Z2956 113),Z6414,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4034 u112 112),(R Z7255 u82 82),(R Z507 u76 76)⟩,⟨(R u90 Z1421 90),(R (R Z5204 u86 86) u112 112),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u38 Z2356 38),Z5996,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3122 u108 108),Z6598,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4581 u36 36) u100 100),(R (R Z7524 u24 24) u88 88),(R u15 Z726 15)⟩,⟨(R Z1787 u36 36),(R (R (R Z5376 u36 36) u86 86) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2547 49),(R (R Z6115 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3265 63),Z6746,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3324,(R (R Z6779 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z755 79),(R Z4749 u76 76),(R (R Z7555 u24 24) u88 88),(R u79 Z755 79)⟩,⟨Z1917,Z5436,Z1917,Z1917⟩,⟨(R u113 Z2624 113),Z6146,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3596,(R (R Z6951 u24 24) u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z1004,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1004,Z1004⟩,⟨Z2083,(R (R Z5711 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u127 Z2840 127),(R (R Z6294 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z390,Z3826,Z7149,Z390⟩,⟨(R u90 Z1317 90),(R (R Z5092 u36 36) u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2230,(R Z5857 u112 112),Z2230,Z2230⟩,⟨Z3005,Z6470,Z3005,Z3005⟩⟩,⟨⟨(R u44 Z585 44),Z4186,(R (R Z7310 u24 24) u88 88),(R u44 Z585 44)⟩,⟨Z1499,Z5265,Z1499,Z1499⟩,⟨(R Z2397 u112 112),Z6032,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3194,Z6639,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3403,(R (R Z6804 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z811,(R (R Z4862 u36 36) u100 100),Z7609,Z811⟩,⟨(R u38 Z1935 38),(R (R Z5472 u36 36) u100 100),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2684,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2684,Z2684⟩⟩,⟨⟨Z244,Z3647,Z6998,Z244⟩,⟨Z1048,(R Z4999 u76 76),Z1048,Z1048⟩,⟨Z2125,(R Z5748 u112 112),Z2125,Z2125⟩,⟨Z2886,(R (R Z6364 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u1 Z424 1),Z3868,(R (R (R Z7188 u24 24) u82 82) u88 88),(R u1 Z424 1)⟩,⟨Z1364,(R (R Z5149 u36 36) u100 100),Z1364,Z1364⟩,⟨(R u44 Z2258 44),Z5890,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3051 127),Z6543,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4298 u86 86) u112 112),(R (R Z7404 u24 24) u88 88),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5297,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2509 49),Z6067,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u94 Z3221 94),Z6694,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,Z6862,(R u1 Z91 1)⟩,⟨Z922,(R Z4910 u76 76),Z7650,Z922⟩,⟨Z1990,(R (R Z5610 u36 36) u100 100),Z1990,Z1990⟩,⟨(R u113 Z2732 113),(R Z6204 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3704,(R Z7046 u82 82),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5030 u76 76),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2146,(R (R Z5774 u36 36) u100 100),Z2146,Z2146⟩,⟨(R u49 Z2920 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z481,Z3971,(R Z7218 u82 82),Z481⟩,⟨Z1399,(R Z5183 u112 112),Z1399,Z1399⟩,⟨Z2338,(R (R Z5976 u24 24) u88 88),Z2338,Z2338⟩,⟨Z3093,Z6576,Z3093,Z3093⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4514 u36 36) u100 100),(R (R Z7500 u24 24) u88 88),(R u94 Z707 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5351 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),Z6094,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3251 127),Z6728,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z139,Z3540,(R Z6909 u82 82),Z139⟩,⟨Z964,(R (R Z4933 u76 76) u112 112),Z7794,Z964⟩,⟨(R u38 Z2033 38),Z5661,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u38 Z2773 38),(R (R Z6238 u24 24) u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u79 Z343 79),Z3761,(R (R Z7093 u24 24) u88 88),(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),(R Z5049 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2172,(R Z5824 u112 112),Z2172,Z2172⟩,⟨Z2968,Z6426,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4058 u76 76) u86 86),(R Z7270 u82 82),(R u15 Z525 15)⟩,⟨Z1429,(R (R Z5212 u36 36) u100 100),Z1429,Z1429⟩,⟨Z2360,Z6003,Z2360,Z2360⟩,⟨(R u63 Z3127 63),Z6604,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4630,(R (R Z7530 u24 24) u88 88),(R u15 Z734 15)⟩,⟨Z1808,(R (R (R Z5380 u36 36) u86 86) u100 100),Z1808,Z1808⟩,⟨(R u49 Z2551 49),Z6120,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3269 63),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3342,Z6785,(R u65 Z25 65)⟩,⟨(R u15 Z760 15),Z4776,(R (R Z7563 u24 24) u88 88),(R u15 Z760 15)⟩,⟨(R Z1922 u102 102),Z5447,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2635 113),Z6155,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3616,(R (R Z6956 u24 24) u88 88),(R u1 Z206 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4965 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2105,(R (R Z5715 u36 36) u100 100),Z2105,Z2105⟩,⟨(R u127 Z2849 127),Z6314,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3831,Z7156,(R Z400 u88 88)⟩,⟨(R u90 Z1324 90),Z5125,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2237 u108 108),Z5862,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u90 Z3009 90),Z6479,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4214 u36 36) u100 100),(R (R Z7317 u24 24) u88 88),(R u15 Z621 15)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R (R Z5270 u36 36) u100 100),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨Z2401,Z6040,Z2401,Z2401⟩,⟨(R Z3202 u30 30),Z6652,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3418,Z6814,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4867 u36 36) u100 100),Z7615,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1939 38),Z5506,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2694 u100 100),(R Z6184 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u38 Z256 38),Z3665,Z7012,(R u38 Z256 38)⟩,⟨Z1065,(R Z5007 u76 76),Z1065,Z1065⟩,⟨Z2133,(R (R Z5761 u36 36) u100 100),Z2133,Z2133⟩,⟨Z2897,(R (R Z6370 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z437 65),Z3877,(R Z7199 u82 82),(R u65 Z437 65)⟩,⟨Z1375,(R (R (R Z5153 u36 36) u100 100) u112 112),Z1375,Z1375⟩,⟨(R u44 Z2265 44),Z5957,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u127 Z3062 127),Z6555,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z689,Z4422,(R (R Z7410 u24 24) u88 88),Z689⟩,⟨(R (R Z1627 u24 24) u30 30),Z5304,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2518 49),Z6072,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3232 63),Z6702,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3496,Z6881,(R u1 Z103 1)⟩,⟨Z927,(R Z4916 u76 76),Z7683,Z927⟩,⟨Z2007,(R (R Z5615 u36 36) u100 100),Z2007,Z2007⟩,⟨(R u113 Z2743 113),(R Z6212 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3729,(R (R Z7054 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1141,(R Z5036 u76 76),Z1141,Z1141⟩,⟨(R u44 Z2150 44),(R (R Z5778 u36 36) u100 100),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u49 Z2932 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z485 u26 26),(R Z3986 u86 86),(R Z7223 u82 82),(R Z485 u26 26)⟩,⟨Z1403,Z5190,Z1403,Z1403⟩,⟨Z2344,Z5982,Z2344,Z2344⟩,⟨Z3108,Z6586,Z3108,Z3108⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4558 u36 36) u100 100),(R (R Z7505 u24 24) u88 88),(R u94 Z711 94)⟩,⟨Z1758,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1758,Z1758⟩,⟨(R u113 Z2538 113),Z6100,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3256 127),Z6733,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z162,Z3559,(R Z6916 u82 82),Z162⟩,⟨Z969,(R (R Z4939 u76 76) u86 86),Z7820,Z969⟩,⟨Z2040,(R (R Z5669 u36 36) u100 100),Z2040,Z2040⟩,⟨(R Z2801 u86 86),Z6255,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z353,Z3765,Z7100,Z353⟩,⟨Z1248,(R (R Z5053 u76 76) u112 112),Z1248,Z1248⟩,⟨Z2182,Z5838,Z2182,Z2182⟩,⟨(R Z2989 u26 26),Z6438,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4078 u76 76),(R Z7280 u82 82),(R u79 Z551 79)⟩,⟨Z1438,(R (R Z5237 u36 36) u100 100),Z1438,Z1438⟩,⟨Z2364,Z6014,Z2364,Z2364⟩,⟨(R u63 Z3140 63),Z6614,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4678 u112 112),(R (R Z7537 u24 24) u88 88),(R u79 Z742 79)⟩,⟨(R Z1813 u100 100),(R Z5400 u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2572 113),Z6130,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3273 63),(R Z6756 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3297 127),(R Z6763 u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z747 79),(R Z4718 u112 112),(R (R Z7545 u24 24) u88 88),(R u79 Z747 79)⟩,⟨(R u38 Z1873 38),(R Z5410 u86 86),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2596 49),Z6136,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3575,Z6939,(R Z167 u36 36)⟩,⟨Z978,(R (R Z4946 u76 76) u86 86),Z7852,Z978⟩,⟨(R Z2055 u36 36),(R Z5698 u112 112),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2806,Z6271,Z2806,Z2806⟩⟩,⟨⟨(R Z376 u24 24),Z3774,Z7115,(R Z376 u24 24)⟩,⟨(R u90 Z1262 90),Z5068,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2187,(R Z5849 u112 112),Z2187,Z2187⟩,⟨(R u90 Z2995 90),Z6456,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4116 u76 76),(R (R Z7293 u24 24) u88 88),(R u44 Z569 44)⟩,⟨(R Z1468 u30 30),(R (R Z5248 u36 36) u100 100),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2371,Z6022,Z2371,Z2371⟩,⟨(R u127 Z3162 127),Z6623,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3357,(R (R Z6796 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z765 15),Z4827,Z7599,(R u15 Z765 15)⟩,⟨(R u38 Z1928 38),(R (R Z5465 u36 36) u100 100),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z2668 u36 36),Z6163,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3632,Z6974,(R u65 Z226 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4985 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2112,Z5735,Z2112,Z2112⟩,⟨Z2860,Z6346,Z2860,Z2860⟩⟩,⟨⟨(R Z405 u88 88),Z3848,Z7172,(R Z405 u88 88)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5137,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u44 Z2245 44),(R Z5869 u112 112),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3023 63),Z6488,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4262 u86 86),Z7380,(R u79 Z645 79)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R (R Z5275 u36 36) u100 100),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6048 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3213 94),Z6663,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3456,Z6827,(R u65 Z66 65)⟩,⟨Z877,(R Z4899 u112 112),Z7627,Z877⟩,⟨(R u38 Z1944 38),Z5596,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2699 u100 100),(R Z6195 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u38 Z267 38),Z3680,Z7032,(R u38 Z267 38)⟩,⟨(R Z1074 u86 86),(R (R (R Z5014 u36 36) u76 76) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u44 Z2138 44),(R (R Z5767 u36 36) u100 100),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2908 u88 88),(R (R Z6375 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z449 65),Z3884,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u65 Z449 65)⟩,⟨Z1387,Z5173,Z1387,Z1387⟩,⟨Z2304,(R Z5963 u82 82),Z2304,Z2304⟩,⟨Z3080,Z6564,Z3080,Z3080⟩⟩,⟨⟨(R Z696 u30 30),Z4466,(R (R Z7489 u24 24) u88 88),(R Z696 u30 30)⟩,⟨(R Z1657 u88 88),(R Z5316 u86 86),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2527 113),Z6080,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3239 63),Z6713,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3521,Z6898,(R u65 Z117 65)⟩,⟨Z948,(R (R Z4921 u76 76) u86 86),Z7746,Z948⟩,⟨Z2024,(R Z5647 u112 112),Z2024,Z2024⟩,⟨Z2755,(R Z6223 u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z320 15),Z3739,(R (R Z7085 u24 24) u88 88),(R u15 Z320 15)⟩,⟨(R Z1154 u24 24),(R Z5042 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2155,(R (R (R Z5783 u36 36) u100 100) u112 112),Z2155,Z2155⟩,⟨(R u113 Z2952 113),Z6402,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z503,Z4018,(R Z7236 u82 82),Z503⟩,⟨Z1414,(R (R (R Z5198 u36 36) u86 86) u100 100),Z1414,Z1414⟩,⟨Z2351,Z5992,Z2351,Z2351⟩,⟨Z3119,Z6594,Z3119,Z3119⟩⟩,⟨⟨(R u94 Z716 94),(R (R (R Z4574 u36 36) u100 100) u112 112),(R (R Z7511 u24 24) u88 88),(R u94 Z716 94)⟩,⟨(R Z1763 u102 102),(R Z5372 u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2544 49),Z6110,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3261 127),Z6740,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3318,Z6772,(R u1 Z18 1)⟩,⟨(R u79 Z751 79),(R (R (R Z4741 u36 36) u76 76) u100 100),(R (R Z7550 u24 24) u88 88),(R u79 Z751 79)⟩,⟨Z1911,(R Z5415 u86 86),Z1911,Z1911⟩,⟨(R u113 Z2621 113),Z6142,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3591,(R (R Z6947 u24 24) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z985,(R (R Z4951 u76 76) u86 86),Z985,Z985⟩,⟨(R (R Z2079 u100 100) u102 102),Z5705,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u63 Z2826 63),Z6283,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z380,Z3799,Z7142,Z380⟩,⟨Z1280,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1280,Z1280⟩,⟨(R u44 Z2197 44),(R Z5853 u112 112),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3002,Z6463,Z3002,Z3002⟩⟩,⟨⟨(R u44 Z580 44),Z4142,Z7305,(R u44 Z580 44)⟩,⟨(R u94 Z1479 94),(R (R Z5258 u36 36) u100 100),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2393,Z6028,Z2393,Z2393⟩,⟨(R u127 Z3166 127),Z6630,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3395,(R (R Z6800 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z786 79),Z4857,Z7605,(R u79 Z786 79)⟩,⟨(R u38 Z1932 38),(R (R (R Z5469 u36 36) u100 100) u112 112),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2678,(R Z6172 u82 82),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z237 65),Z3641,Z6993,(R u65 Z237 65)⟩,⟨Z1031,(R Z4991 u76 76),Z1031,Z1031⟩,⟨Z2119,(R Z5743 u112 112),Z2119,Z2119⟩,⟨(R Z2883 u24 24),(R (R Z6356 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z414 1),Z3861,(R Z7181 u82 82),(R u1 Z414 1)⟩,⟨Z1349,Z5145,Z1349,Z1349⟩,⟨(R u44 Z2252 44),Z5874,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3045 127),Z6536,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4276 u36 36) u86 86) u100 100),(R (R Z7401 u24 24) u88 88),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5292,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u44 Z2466 44),Z6063,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u94 Z3218 94),Z6670,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨Z88,Z3464,Z6853,Z88⟩,⟨(R Z888 u26 26),(R Z4906 u76 76),Z7644,(R Z888 u26 26)⟩,⟨Z1978,Z5605,Z1978,Z1978⟩,⟨(R u49 Z2719 49),(R Z6200 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3699,(R Z7041 u82 82),(R Z295 u102 102)⟩,⟨Z1086,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1086,Z1086⟩,⟨Z2143,(R (R Z5771 u36 36) u100 100),Z2143,Z2143⟩,⟨Z2912,(R (R Z6386 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨Z459,Z3927,(R (R (R Z7212 u24 24) u82 82) u88 88),Z459⟩,⟨Z1392,(R Z5179 u112 112),Z1392,Z1392⟩,⟨Z2327,Z5970,Z2327,Z2327⟩,⟨(R u44 Z3087 44),Z6571,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z704,Z4502,(R (R Z7495 u24 24) u88 88),Z704⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5345 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2531 113),Z6089,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3248 127),Z6722,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3530,(R (R (R Z6903 u24 24) u82 82) u88 88),(R u65 Z128 65)⟩,⟨Z952,(R (R (R Z4927 u36 36) u76 76) u100 100),Z7767,Z952⟩,⟨Z2029,Z5651,Z2029,Z2029⟩,⟨(R u38 Z2767 38),(R Z6230 u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3756,(R (R Z7089 u24 24) u88 88),(R u79 Z335 79)⟩,⟨(R Z1176 u88 88),(R Z5046 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2169,(R (R Z5787 u36 36) u100 100),Z2169,Z2169⟩,⟨(R u113 Z2958 113),Z6416,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z512,Z4038,(R Z7256 u82 82),Z512⟩,⟨(R u90 Z1422 90),(R Z5205 u86 86),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u38 Z2357 38),Z5998,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3123 u108 108),Z6600,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4582 u36 36) u100 100),(R (R Z7527 u24 24) u88 88),(R u15 Z728 15)⟩,⟨(R Z1788 u36 36),(R (R (R Z5377 u36 36) u86 86) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2548 49),(R (R Z6116 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3266 63),Z6747,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,Z6780,(R u65 Z22 65)⟩,⟨(R u79 Z757 79),(R (R Z4758 u36 36) u100 100),(R (R Z7556 u24 24) u88 88),(R u79 Z757 79)⟩,⟨(R Z1918 u102 102),(R Z5439 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2632 113),Z6147,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3613,(R (R Z6952 u24 24) u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z1005,(R (R Z4962 u76 76) u112 112),Z1005,Z1005⟩,⟨Z2086,(R (R Z5712 u36 36) u100 100),Z2086,Z2086⟩,⟨(R u127 Z2841 127),(R (R Z6295 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z392,Z3827,Z7150,Z392⟩,⟨(R u90 Z1318 90),(R Z5098 u112 112),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2231,(R Z5858 u112 112),Z2231,Z2231⟩,⟨(R u90 Z3006 90),Z6471,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z586,(R Z4190 u86 86),(R (R Z7311 u24 24) u88 88),Z586⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5266,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6034 u82 82),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R Z3199 u30 30),Z6643,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3412,(R (R Z6805 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4864 u36 36) u100 100) u112 112),Z7611,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1936 38),(R Z5484 u112 112),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2686,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2686,Z2686⟩⟩,⟨⟨Z247,Z3649,Z6999,Z247⟩,⟨Z1049,(R Z5000 u76 76),Z1049,Z1049⟩,⟨Z2128,(R Z5749 u112 112),Z2128,Z2128⟩,⟨Z2888,(R (R Z6366 u24 24) u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z426 1),Z3873,(R Z7189 u82 82),(R u1 Z426 1)⟩,⟨Z1366,(R (R Z5150 u36 36) u100 100),Z1366,Z1366⟩,⟨(R u44 Z2261 44),Z5954,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3056 127),Z6544,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4300 u86 86) u112 112),(R (R Z7407 u24 24) u88 88),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5299 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2511 49),Z6068,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u94 Z3222 94),Z6695,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3489,Z6866,(R u1 Z92 1)⟩,⟨Z924,(R (R (R Z4911 u36 36) u76 76) u100 100),Z7660,Z924⟩,⟨Z2001,(R (R Z5611 u36 36) u100 100),Z2001,Z2001⟩,⟨(R u113 Z2733 113),(R Z6207 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3706,(R Z7050 u82 82),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z5032 u76 76) u112 112),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u44 Z2147 44),(R (R (R Z5775 u36 36) u100 100) u112 112),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u49 Z2921 49),(R (R Z6391 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z482 u26 26),(R Z3974 u76 76),(R Z7219 u82 82),(R Z482 u26 26)⟩,⟨Z1400,Z5186,Z1400,Z1400⟩,⟨Z2339,Z5978,Z2339,Z2339⟩,⟨Z3099,Z6578,Z3099,Z3099⟩⟩,⟨⟨Z708,(R Z4538 u112 112),(R (R Z7502 u24 24) u88 88),Z708⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2535 113),Z6095,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3252 127),Z6729,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z141,Z3542,(R Z6910 u82 82),Z141⟩,⟨Z965,(R Z4934 u76 76),Z7795,Z965⟩,⟨(R u38 Z2034 38),(R (R Z5664 u36 36) u100 100),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2781,(R (R Z6240 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z344 79),Z3762,(R (R Z7094 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1181,(R Z5050 u76 76),Z1181,Z1181⟩,⟨Z2179,Z5826,Z2179,Z2179⟩,⟨Z2977,Z6428,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4060 u76 76) u86 86),(R Z7271 u82 82),(R u15 Z530 15)⟩,⟨(R u90 Z1431 90),(R Z5218 u112 112),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2361,Z6006,Z2361,Z2361⟩,⟨(R u63 Z3128 63),Z6606,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4634 u112 112),(R (R Z7532 u24 24) u88 88),(R u15 Z735 15)⟩,⟨Z1809,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1809,Z1809⟩,⟨(R u113 Z2568 113),Z6122,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3270 63),(R Z6751 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3345,Z6790,(R u65 Z26 65)⟩,⟨(R u15 Z761 15),Z4777,(R (R Z7564 u24 24) u88 88),(R u15 Z761 15)⟩,⟨Z1923,Z5453,Z1923,Z1923⟩,⟨(R u113 Z2636 113),Z6156,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3617,(R (R Z6957 u24 24) u88 88),(R u1 Z211 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4979 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2107,(R (R Z5716 u36 36) u100 100),Z2107,Z2107⟩,⟨(R u127 Z2850 127),Z6318,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z401,Z3832,Z7157,Z401⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5126,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R Z2238 u108 108),(R Z5863 u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u90 Z3010 90),Z6482,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4238 u112 112),(R (R Z7318 u24 24) u88 88),(R u15 Z622 15)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R Z5271 u36 36) u100 100),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6042,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3203 u30 30),Z6658,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3420,Z6816,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4887,Z7617,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1940 38),Z5508,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2695,(R Z6186 u82 82),Z2695,Z2695⟩⟩,⟨⟨Z261,Z3666,Z7014,Z261⟩,⟨Z1069,(R (R Z5008 u76 76) u112 112),Z1069,Z1069⟩,⟨Z2134,(R (R Z5762 u36 36) u100 100),Z2134,Z2134⟩,⟨Z2899,(R (R Z6371 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z440 65),Z3879,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u65 Z440 65)⟩,⟨Z1376,(R (R Z5154 u36 36) u100 100),Z1376,Z1376⟩,⟨(R u44 (R Z2266 u36 36) 44),Z5958,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3063 127),Z6556,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4426,Z7411,(R Z692 u30 30)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5307 u112 112),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2522 49),Z6075,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3234 63),Z6703,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3498,Z6882,(R u1 Z104 1)⟩,⟨Z936,(R (R Z4917 u76 76) u112 112),Z7685,Z936⟩,⟨Z2009,(R Z5634 u112 112),Z2009,Z2009⟩,⟨(R u113 Z2744 113),(R Z6218 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3730,(R (R Z7068 u24 24) u88 88),(R u15 Z314 15)⟩,⟨Z1142,(R (R Z5038 u76 76) u112 112),Z1142,Z1142⟩,⟨(R u44 Z2151 44),(R (R (R Z5779 u36 36) u100 100) u112 112),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2940 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 Z491 90),Z3998,(R Z7224 u82 82),(R u90 Z491 90)⟩,⟨Z1404,Z5191,Z1404,Z1404⟩,⟨Z2345,Z5983,Z2345,Z2345⟩,⟨Z3110,Z6587,Z3110,Z3110⟩⟩,⟨⟨Z712,(R (R Z4561 u36 36) u100 100),(R (R Z7506 u24 24) u88 88),Z712⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5366 u86 86),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2540 113),(R Z6102 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3257 127),(R (R Z6734 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3560,Z6917,(R Z163 u36 36)⟩,⟨Z970,(R (R Z4940 u76 76) u86 86),Z7828,Z970⟩,⟨(R u38 Z2044 38),(R (R Z5670 u36 36) u100 100),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6256,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z354,Z3767,Z7101,Z354⟩,⟨(R Z1256 u26 26),(R Z5054 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2183 u108 108),(R Z5839 u112 112),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2990 u26 26),Z6442,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4082 u36 36) u76 76) u100 100),(R Z7287 u82 82),(R u79 Z555 79)⟩,⟨(R Z1445 u76 76),Z5240,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u38 Z2365 38),Z6015,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3151 127),Z6615,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4680 u112 112),(R (R Z7539 u24 24) u88 88),(R u79 Z743 79)⟩,⟨(R Z1814 u100 100),(R Z5402 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2573 113),Z6131,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3274 63),(R Z6757 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3299 127),Z6764,(R u1 Z9 1)⟩,⟨(R u79 Z748 79),Z4730,(R (R Z7546 u24 24) u88 88),(R u79 Z748 79)⟩,⟨(R u38 Z1874 38),(R (R Z5412 u86 86) u112 112),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2597 49),Z6138,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z173,Z3582,Z6944,Z173⟩,⟨Z979,(R (R (R Z4948 u76 76) u86 86) u112 112),Z979,Z979⟩,⟨Z2066,Z5699,Z2066,Z2066⟩,⟨(R u63 Z2814 63),Z6272,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z377 u24 24),Z3793,Z7116,(R Z377 u24 24)⟩,⟨(R u90 Z1264 90),(R Z5069 u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2188 u108 108),Z5850,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2997,Z6459,Z2997,Z2997⟩⟩,⟨⟨Z577,(R Z4118 u76 76),Z7294,Z577⟩,⟨(R Z1470 u30 30),(R Z5254 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2380,Z6023,Z2380,Z2380⟩,⟨(R u127 Z3163 127),Z6624,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,(R (R Z6797 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z766 15),Z4836,Z7601,(R u15 Z766 15)⟩,⟨(R u38 Z1929 38),(R (R Z5466 u36 36) u100 100),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2669,Z6164,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z227 65),Z3633,Z6975,(R u65 Z227 65)⟩,⟨Z1023,(R (R Z4987 u76 76) u112 112),Z1023,Z1023⟩,⟨Z2113,Z5736,Z2113,Z2113⟩,⟨Z2871,(R (R Z6350 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z406,Z3849,(R Z7173 u82 82),Z406⟩,⟨Z1341,(R (R Z5138 u36 36) u100 100),Z1341,Z1341⟩,⟨(R u44 Z2246 44),(R Z5870 u112 112),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3025 63),Z6490,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4266 u86 86),Z7385,(R u79 Z646 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5276 u36 36) u100 100),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6050,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3214,Z6666,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,Z6828,(R u65 Z68 65)⟩,⟨(R Z885 u26 26),Z4901,Z7629,(R Z885 u26 26)⟩,⟨(R u38 Z1948 38),(R (R Z5598 u36 36) u100 100),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2700,(R Z6196 u82 82),Z2700,Z2700⟩⟩,⟨⟨Z275,Z3682,Z7035,Z275⟩,⟨Z1075,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1075,Z1075⟩,⟨(R u44 Z2139 44),(R (R Z5768 u36 36) u100 100),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2909 u88 88),(R (R Z6378 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z450 65),Z3885,(R (R (R Z7208 u24 24) u82 82) u88 88),(R u65 Z450 65)⟩,⟨Z1388,(R Z5174 u112 112),Z1388,Z1388⟩,⟨Z2318,(R Z5964 u82 82),Z2318,Z2318⟩,⟨(R u44 Z3083 44),Z6566,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R Z697 u30 30),Z4470,(R (R Z7491 u24 24) u88 88),(R Z697 u30 30)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2528 113),Z6086,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3242 63),(R Z6714 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3524,Z6900,(R u65 Z118 65)⟩,⟨Z949,(R Z4924 u76 76),Z7750,Z949⟩,⟨Z2025,(R Z5648 u112 112),Z2025,Z2025⟩,⟨(R u38 Z2756 38),(R Z6226 u82 82),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3741,(R (R Z7086 u24 24) u88 88),(R u79 Z328 79)⟩,⟨Z1167,(R (R Z5043 u76 76) u112 112),Z1167,Z1167⟩,⟨Z2156,(R (R (R Z5784 u36 36) u100 100) u112 112),Z2156,Z2156⟩,⟨(R u113 Z2953 113),Z6411,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z504 90),Z4026,(R Z7249 u82 82),(R u90 Z504 90)⟩,⟨(R Z1418 u26 26),(R Z5201 u86 86),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2352,Z5994,Z2352,Z2352⟩,⟨(R Z3120 u108 108),Z6595,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u94 Z717 94),(R (R (R Z4576 u36 36) u100 100) u112 112),(R (R Z7522 u24 24) u88 88),(R u94 Z717 94)⟩,⟨Z1785,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1785,Z1785⟩,⟨(R u49 Z2545 49),Z6111,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3263 127),Z6741,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3320,Z6776,(R u65 Z19 65)⟩,⟨(R u79 Z752 79),(R Z4745 u76 76),(R (R Z7551 u24 24) u88 88),(R u79 Z752 79)⟩,⟨Z1912,(R Z5417 u86 86),Z1912,Z1912⟩,⟨(R u113 Z2622 113),Z6143,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3594,(R (R Z6949 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z986,(R Z4953 u76 76),Z986,Z986⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z5709 u36 36) u100 100),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u127 Z2834 127),Z6288,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z383,Z3800,Z7143,Z383⟩,⟨Z1287,(R (R Z5084 u86 86) u112 112),Z1287,Z1287⟩,⟨(R u44 Z2198 44),Z5855,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3003,Z6467,Z3003,Z3003⟩⟩,⟨⟨(R u44 Z581 44),Z4146,(R (R Z7307 u24 24) u88 88),(R u44 Z581 44)⟩,⟨(R u94 Z1481 94),Z5261,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6030,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3175,Z6631,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3397,(R (R Z6802 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R u79 Z787 79),(R (R Z4860 u36 36) u100 100),Z7606,(R u79 Z787 79)⟩,⟨(R u38 Z1933 38),(R (R Z5470 u36 36) u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2680,(R Z6174 u82 82),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z238 65),Z3642,Z6994,(R u65 Z238 65)⟩,⟨Z1032,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1032,Z1032⟩,⟨Z2121,Z5745,Z2121,Z2121⟩,⟨(R Z2884 u24 24),(R (R Z6362 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u1 Z415 1),Z3862,(R Z7185 u82 82),(R u1 Z415 1)⟩,⟨Z1355,Z5146,Z1355,Z1355⟩,⟨(R u44 Z2254 44),(R Z5886 u82 82),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3049 127),Z6539,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4290 u86 86),(R (R Z7402 u24 24) u88 88),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5294 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u44 Z2467 44),Z6064,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u94 Z3219 94),Z6672,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,Z6854,(R u1 Z89 1)⟩,⟨(R Z889 u26 26),(R Z4908 u76 76),Z7645,(R Z889 u26 26)⟩,⟨Z1983,Z5606,Z1983,Z1983⟩,⟨(R u113 Z2727 113),(R Z6202 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3701,(R Z7044 u82 82),(R (R Z296 u86 86) u102 102)⟩,⟨Z1095,(R (R (R Z5019 u36 36) u76 76) u100 100),Z1095,Z1095⟩,⟨Z2144,(R (R Z5772 u36 36) u100 100),Z2144,Z2144⟩,⟨(R u49 Z2914 49),(R (R Z6387 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z472,Z3931,(R (R (R Z7213 u24 24) u82 82) u88 88),Z472⟩,⟨Z1393,Z5181,Z1393,Z1393⟩,⟨Z2328,(R (R Z5974 u24 24) u88 88),Z2328,Z2328⟩,⟨(R u44 Z3088 44),Z6572,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u94 Z705 94),Z4506,(R (R Z7498 u24 24) u88 88),(R u94 Z705 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5348 u86 86) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2532 113),Z6090,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3249 127),Z6723,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3531,(R Z6905 u82 82),(R u65 Z129 65)⟩,⟨Z960,(R Z4930 u76 76),Z7768,Z960⟩,⟨Z2030,(R (R Z5653 u36 36) u100 100),Z2030,Z2030⟩,⟨Z2768,(R Z6232 u82 82),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z340 79),Z3758,(R (R Z7091 u24 24) u88 88),(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),(R (R Z5047 u76 76) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2170,(R (R Z5788 u36 36) u100 100),Z2170,Z2170⟩,⟨Z2961,Z6418,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z518 15),Z4042,(R Z7262 u82 82),(R u15 Z518 15)⟩,⟨(R u90 Z1424 90),(R Z5206 u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2358,Z5999,Z2358,Z2358⟩,⟨Z3124,Z6602,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4584 u36 36) u100 100),(R (R Z7528 u24 24) u88 88),(R u15 Z730 15)⟩,⟨(R Z1789 u36 36),(R (R (R (R Z5378 u36 36) u86 86) u100 100) u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2549 49),Z6117,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3267 63),(R Z6748 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,Z6781,(R u65 Z23 65)⟩,⟨Z758,Z4766,(R (R Z7561 u24 24) u88 88),Z758⟩,⟨(R Z1919 u102 102),Z5441,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2633 113),Z6148,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3614,(R (R Z6953 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1006,(R Z4963 u76 76),Z1006,Z1006⟩,⟨Z2096,(R (R (R Z5713 u36 36) u100 100) u112 112),Z2096,Z2096⟩,⟨(R u127 Z2846 127),Z6299,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z394,Z3829,Z7151,Z394⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5101,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2235,(R Z5859 u112 112),Z2235,Z2235⟩,⟨(R u90 Z3007 90),Z6472,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z618,Z4206,(R (R Z7312 u24 24) u88 88),Z618⟩,⟨(R u94 Z1529 94),Z5267,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2399 u102 102),(R Z6035 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R Z3200 u30 30),Z6647,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3413,Z6810,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4865 u36 36) u100 100),Z7612,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1937 38),(R Z5503 u112 112),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2688,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2688,Z2688⟩⟩,⟨⟨Z249,Z3651,Z7006,Z249⟩,⟨Z1063,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1063,Z1063⟩,⟨Z2130,Z5750,Z2130,Z2130⟩,⟨Z2891,(R (R Z6367 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨Z429,Z3874,(R Z7190 u82 82),Z429⟩,⟨Z1367,(R (R Z5151 u36 36) u100 100),Z1367,Z1367⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5955,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3057 127),Z6547,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z669,(R Z4310 u86 86),(R (R Z7408 u24 24) u88 88),Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5300,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2514 49),Z6070,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u94 Z3223 94),Z6696,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3493,Z6871,(R u1 Z100 1)⟩,⟨Z925,(R Z4914 u76 76),Z7665,Z925⟩,⟨Z2004,(R (R (R Z5613 u36 36) u100 100) u112 112),Z2004,Z2004⟩,⟨(R u113 Z2738 113),(R Z6210 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z300,Z3725,(R Z7051 u82 82),Z300⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5033 u76 76),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u44 Z2148 44),(R (R Z5776 u36 36) u100 100),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u49 Z2926 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3978,(R Z7220 u82 82),(R Z483 u26 26)⟩,⟨Z1401,(R Z5187 u112 112),Z1401,Z1401⟩,⟨Z2342,Z5979,Z2342,Z2342⟩,⟨Z3101,Z6579,Z3101,Z3101⟩⟩,⟨⟨(R u94 Z709 94),Z4546,(R (R Z7503 u24 24) u88 88),(R u94 Z709 94)⟩,⟨Z1712,(R (R Z5359 u86 86) u112 112),Z1712,Z1712⟩,⟨(R u113 Z2536 113),Z6096,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3253 127),Z6730,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z155,Z3553,(R Z6914 u82 82),Z155⟩,⟨Z966,(R Z4935 u76 76),Z7799,Z966⟩,⟨Z2038,(R (R Z5667 u36 36) u100 100),Z2038,Z2038⟩,⟨Z2790,Z6244,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z346 79),Z3763,Z7098,(R u79 Z346 79)⟩,⟨Z1235,(R (R Z5051 u76 76) u112 112),Z1235,Z1235⟩,⟨Z2180,(R Z5833 u112 112),Z2180,Z2180⟩,⟨Z2986,Z6434,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z531 15),(R Z4070 u76 76),(R Z7275 u82 82),(R u15 Z531 15)⟩,⟨(R u90 Z1433 90),Z5219,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u38 Z2362 38),Z6007,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3136 63),Z6607,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4638,(R (R Z7535 u24 24) u88 88),(R u15 Z739 15)⟩,⟨Z1810,(R Z5397 u86 86),Z1810,Z1810⟩,⟨(R u113 Z2569 113),Z6123,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3271 63),(R Z6752 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3351,Z6791,(R u65 Z28 65)⟩,⟨(R u15 Z762 15),(R Z4780 u112 112),(R (R Z7565 u24 24) u88 88),(R u15 Z762 15)⟩,⟨(R u38 Z1925 38),(R (R Z5454 u36 36) u100 100),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2647,Z6158,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z213 1),Z3618,(R (R Z6958 u24 24) u88 88),(R u1 Z213 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4980 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2108,Z5732,Z2108,Z2108⟩,⟨(R u127 Z2852 127),Z6338,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z402 u88 88),Z3842,Z7168,(R Z402 u88 88)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R Z5128 u36 36) u100 100),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R Z2240 u108 108),(R Z5864 u112 112),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u90 Z3011 90),Z6483,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z630 15),Z4242,Z7340,(R u15 Z630 15)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R (R Z5272 u36 36) u100 100),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6043,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3208,Z6659,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3437,Z6817,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4890 u112 112),Z7619,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1941 38),Z5587,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2696 u100 100),(R Z6187 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u38 Z262 38),Z3670,Z7018,(R u38 Z262 38)⟩,⟨(R Z1070 u86 86),(R Z5009 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2135,(R (R (R Z5764 u36 36) u100 100) u112 112),Z2135,Z2135⟩,⟨Z2902,(R (R Z6372 u24 24) u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z441 65),Z3880,(R (R (R Z7203 u24 24) u82 82) u88 88),(R u65 Z441 65)⟩,⟨Z1377,(R (R Z5155 u36 36) u100 100),Z1377,Z1377⟩,⟨Z2295,Z5959,Z2295,Z2295⟩,⟨Z3068,Z6558,Z3068,Z3068⟩⟩,⟨⟨Z693,Z4438,Z7419,Z693⟩,⟨(R Z1629 u30 30),(R Z5309 u112 112),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2524 49),Z6076,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3235 63),Z6706,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z113,Z3500,Z6883,Z113⟩,⟨Z937,(R Z4918 u76 76),Z7687,Z937⟩,⟨Z2015,Z5635,Z2015,Z2015⟩,⟨(R u113 Z2745 113),(R Z6219 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3732,Z7069,(R u15 Z315 15)⟩,⟨(R Z1150 u24 24),(R Z5039 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u44 Z2152 44),(R (R Z5780 u36 36) u100 100),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2943 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z492,Z4002,(R Z7226 u82 82),Z492⟩,⟨Z1411,Z5192,Z1411,Z1411⟩,⟨Z2347,Z5984,Z2347,Z2347⟩,⟨Z3112,Z6588,Z3112,Z3112⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4562 u36 36) u100 100),(R (R Z7508 u24 24) u88 88),(R u94 Z713 94)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5369 u86 86) u112 112),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2541,(R Z6103 u82 82),Z2541,Z2541⟩,⟨(R u127 Z3258 127),Z6735,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3561,(R (R Z6918 u24 24) u88 88),(R Z164 u36 36)⟩,⟨Z972,(R (R Z4941 u76 76) u86 86),Z7831,Z972⟩,⟨(R u38 Z2045 38),Z5687,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6260,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z364,Z3769,Z7103,Z364⟩,⟨(R Z1257 u26 26),(R Z5055 u76 76),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2184 u108 108),Z5840,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2991 u26 26),Z6444,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z7288 u82 82),(R u79 Z556 79)⟩,⟨Z1447,(R Z5243 u112 112),Z1447,Z1447⟩,⟨(R u38 Z2366 38),Z6016,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3152 127),Z6616,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4706,(R (R Z7542 u24 24) u88 88),(R u79 Z744 79)⟩,⟨(R Z1815 u100 100),(R (R Z5404 u86 86) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2575 113),Z6132,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3291 127),(R Z6760 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38354 ok38354)
