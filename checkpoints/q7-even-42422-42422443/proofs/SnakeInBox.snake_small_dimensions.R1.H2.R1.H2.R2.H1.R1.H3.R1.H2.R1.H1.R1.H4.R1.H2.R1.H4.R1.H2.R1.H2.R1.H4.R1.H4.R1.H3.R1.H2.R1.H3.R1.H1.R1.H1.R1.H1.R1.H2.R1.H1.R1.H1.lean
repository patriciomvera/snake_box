import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s38795 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 1116971880478343184) (lf 1466531) (lf 1466531)) (node (lf 43435743043599) (lf 900815588623450158) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315699) (lf 8707691942095406694412) (lf 16846315699) (lf 16846315699))) (node (node (lf 110510650499205) (lf 138551552344088) (lf 110510650499205) (lf 110510650499205)) (node (lf 1966254) (lf 100059853537304) (lf 1966254) (lf 1966254)) (node (lf 66526426882121) (lf 9150512902146787754038) (lf 66526426882121) (lf 66526426882121)) (node (lf 8255135803) (lf 8707809040083765051412) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731940489) (lf 1135014320159031342) (lf 9731940489) (lf 9731940489)) (node (lf 1107986675685277862) (lf 1080949679992406044) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 139103053766861) (lf 1117002666804412488) (lf 139103053766861) (lf 139103053766861)) (node (lf 3187075) (lf 115459861659686) (lf 3187075) (lf 3187075))) (node (node (lf 10537361547) (lf 927851487487967304) (lf 10537361547) (lf 10537361547)) (node (lf 118211393167559) (lf 100062001020968) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846266603) (lf 7969732104954111623176) (lf 16846266603) (lf 16846266603)) (node (lf 3440961) (lf 1720402) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 127005338427527) (lf 7896017190651223769104) (lf 127005338427527) (lf 127005338427527)) (node (lf 133605361377491) (lf 900818886352961588) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641320629) (lf 118756651761676) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13624270987) (lf 107212853379100) (lf 13624270987) (lf 13624270987)) (node (lf 133603213631667) (lf 113254932676632) (lf 133603213631667) (lf 133603213631667)) (node (lf 16644776150) (lf 963872581281824826) (lf 16644776150) (lf 16644776150)) (node (lf 14020102025499227619436) (lf 93469494558756) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14161436819) (lf 927848737836482614) (lf 14161436819) (lf 14161436819)) (node (lf 35737953542169) (lf 1116978477548437532) (lf 35737953542169) (lf 35737953542169)) (node (lf 942183) (lf 1117004865827668044) (lf 942183) (lf 942183)) (node (lf 3490065) (lf 1392682) (lf 3490065) (lf 3490065))) (node (node (lf 10478164982626875768844) (lf 112163273048140) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 5973286983) (lf 6442975272) (lf 5973286983) (lf 5973286983)) (node (lf 132507057873101) (lf 8117396129536604045320) (lf 132507057873101) (lf 132507057873101)) (node (lf 3359055) (lf 9002956972751445442630) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11074084997) (lf 927848735286345744) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 85766202163224) (lf 1400875) (lf 1400875)) (node (lf 7852466261) (lf 8855355988668131672116) (lf 7852466261) (lf 7852466261)) (node (lf 16712130791) (lf 9002749779680795328532) (lf 16712130791) (lf 16712130791))) (node (node (lf 112710479126669) (lf 107214866432040) (lf 112710479126669) (lf 112710479126669)) (node (lf 11363716797751741415444) (lf 981896874993221656) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 138003542139035) (lf 1117004865827602496) (lf 138003542139035) (lf 138003542139035)) (node (lf 1139548161054703836) (lf 120957285662756) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 98966516703378) (lf 927848738104918074) (lf 98966516703378) (lf 98966516703378)) (node (lf 1414197357163462698) (lf 1134992876326518812) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1990819) (lf 119853210615892) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 118759201898546) (lf 3522847) (lf 3522847))) (node (node (lf 270351) (lf 13087014996) (lf 270351) (lf 270351)) (node (lf 12175328519691929477130) (lf 112156629106728) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 7449960527) (lf 134149546344456) (lf 7449960527) (lf 7449960527)) (node (lf 3539291) (lf 129756465823826) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208417415) (lf 107214463729688) (lf 11208417415) (lf 11208417415)) (node (lf 164933992267788) (lf 117653515862040) (lf 164933992267788) (lf 164933992267788)) (node (lf 119311441649815) (lf 9298239976024551850036) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554745) (lf 111060607123476) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11745239183) (lf 131954482479144) (lf 11745239183) (lf 11745239183)) (node (lf 1098979476296204436) (lf 119853210615832) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 68725718605909) (lf 1117024657037197376) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105473) (lf 93469628776486) (lf 2105473) (lf 2105473))) (node (node (lf 18143619751945) (lf 112163272884288) (lf 18143619751945) (lf 18143619751945)) (node (lf 1441222253865271328) (lf 98960341893160) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 16577781927) (lf 6051162634893771505672) (lf 16577781927) (lf 16577781927)) (node (lf 3309875) (lf 8707773031077955321912) (lf 3309875) (lf 3309875))) (node (node (lf 6509830173) (lf 131952334995552) (lf 6509830173) (lf 6509830173)) (node (lf 51132458688525) (lf 119853210615848) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657395039200723052) (lf 90169349013516) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3309929)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 98967120789636) (lf 702640712344371216) (lf 98967120789636) (lf 98967120789636)) (node (lf 131405532717255) (lf 981880382318870574) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867123) (lf 1146892) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 109960357789828) (lf 819744752848519196) (lf 109960357789828) (lf 109960357789828)) (node (lf 1966224) (lf 100061195714584) (lf 1966224) (lf 1966224)) (node (lf 66526963769429) (lf 963870382258569270) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980598971) (lf 9002983966861419020308) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422724115) (lf 900827139937992756) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 810733699129049116) (lf 1515577) (lf 1515577)) (node (lf 138553297944780) (lf 9298122893429356281928) (lf 138553297944780) (lf 138553297944780)) (node (lf 3293443) (lf 134151559610406) (lf 3293443) (lf 3293443))) (node (node (lf 14698111123) (lf 981894683016511560) (lf 14698111123) (lf 14698111123)) (node (lf 118210990497927) (lf 102258876825640) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943787) (lf 7969741112153366380552) (lf 16040943787) (lf 16040943787)) (node (lf 3547567) (lf 1998964) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 734172510832263184) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 900799095143661584) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1089988771729391762) (lf 1116991671687970868) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905641205941) (lf 9002956940865608237068) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7453250302387237781643) (lf 89620667432988) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929061901273685835922) (lf 131948912050200) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 918844280247222336) (lf 1794139) (lf 1794139)) (node (lf 14020102025498824900700) (lf 97867541135396) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 29139004497941) (lf 981891933365026870) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279119897) (lf 8043681221830785957916) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925349) (lf 981896875395989580) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 134151828045866) (lf 3424537) (lf 3424537))) (node (node (lf 88521223348365) (lf 113262784577614) (lf 88521223348365) (lf 88521223348365)) (node (lf 5973286921) (lf 918844280247222312) (lf 5973286921) (lf 5973286921)) (node (lf 139104396091597) (lf 118756383326216) (lf 139104396091597) (lf 139104396091597)) (node (lf 3162451) (lf 118760812511306) (lf 3162451) (lf 3162451)))) (node (node (node (lf 738671712145571973) (lf 981891930814890000) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 102816082649227) (lf 981870486713761816) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241820693) (lf 963869282075836468) (lf 6241820693) (lf 6241820693)) (node (lf 16577880247) (lf 9002758786880050085908) (lf 16577880247) (lf 16577880247))) (node (node (lf 918813498284261508) (lf 109962102112296) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 99517816152213) (lf 1135019264605519896) (lf 99517816152213) (lf 99517816152213)) (node (lf 138003407790235) (lf 117653516222528) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056879) (lf 111061680865316) (lf 1056879) (lf 1056879))) (node (node (lf 1237015) (lf 981886984287633466) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 1080949679992864796) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906676901) (lf 138546787385428) (lf 15906676901) (lf 15906676901)) (node (lf 3309861) (lf 108863999754296) (lf 3309861) (lf 3309861))) (node (node (lf 1288047087359016974) (lf 138551552344148) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 120410282221707) (lf 113255335444520) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194347) (lf 8117540244724680163336) (lf 16175194347) (lf 16175194347)) (node (lf 3408225) (lf 134154915053656) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 109964249595928) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 136347495235608) (lf 61026049777679) (lf 61026049777679)) (node (lf 1108004270019068102) (lf 918834384642506806) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905641107641) (lf 120956211920916) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11745222791) (lf 138551552344104) (lf 11745222791) (lf 11745222791)) (node (lf 11437512781245968597014) (lf 136347495694360) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 68725718605853) (lf 918844280784126024) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067521) (lf 101166210285606) (lf 8658067521) (lf 8658067521))) (node (node (lf 48932092846089) (lf 10939433024) (lf 48932092846089) (lf 48932092846089)) (node (lf 5704884297) (lf 98961684070440) (lf 5704884297) (lf 5704884297)) (node (lf 8121098281) (lf 6051198663690790535176) (lf 8121098281) (lf 8121098281)) (node (lf 3424567) (lf 134152767569976) (lf 3424567) (lf 3424567))) (node (node (lf 4362346513) (lf 138551552344160) (lf 4362346513) (lf 4362346513)) (node (lf 7315496973) (lf 136347495694376) (lf 7315496973) (lf 7315496973)) (node (lf 1990771) (lf 91268860657676) (lf 1990771) (lf 1990771)) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (node (lf 1026919682161262724) (lf 900799095143464976) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130855776862350) (lf 819754092523339828) (lf 130855776862350) (lf 130855776862350)) (node (lf 68727597867061) (lf 129751768203276) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5033271307) (lf 89620667170844) (lf 5033271307) (lf 5033271307)) (node (lf 92487031301390908245950482) (lf 1116992771199516696) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526426865689) (lf 102260219052090) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846250171) (lf 91270471270436) (lf 16846250171) (lf 16846250171))) (node (node (lf 10134659219) (lf 107214464090164) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 9150395794262824747036) (lf 66524279136309) (lf 66524279136309)) (node (lf 1135028616763637916) (lf 1135017065582428232) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3211529) (lf 97867943788586) (lf 3211529) (lf 3211529))) (node (node (lf 8043618171440365453450) (lf 1080973874818842696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489772093634) (lf 1080966172666970152) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1941613) (lf 93467615510536) (lf 1941613) (lf 1941613)) (node (lf 3260741) (lf 129756868477016) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409392645) (lf 878297594512916496) (lf 1409392645) (lf 1409392645)) (node (lf 2751782949) (lf 1116971880478670864) (lf 2751782949) (lf 2751782949)) (node (lf 64327403610195) (lf 8043681235024925491252) (lf 64327403610195) (lf 64327403610195)) (node (lf 1117027414004498612) (lf 9003074034455920082956) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5167521805) (lf 1116999920441557020) (lf 5167521805) (lf 5167521805)) (node (lf 64325255864371) (lf 109956800512024) (lf 64325255864371) (lf 64325255864371)) (node (lf 12765696388745191374874) (lf 1080973869248479296) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 141304224719085) (lf 8117396144929766834212) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 83418980840616371656237074) (lf 1116999922186387510) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 66524279021593) (lf 8043699236229295472668) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925351) (lf 9298276018015710412876) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 9003001993354556440618) (lf 3375389) (lf 3375389))) (node (node (lf 720662262378037388) (lf 113262784675918) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13490503816) (lf 981894675969933352) (lf 13490503816) (lf 13490503816)) (node (lf 1080994218402152652) (lf 108860778528776) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3408215) (lf 9002956974950468698186) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4764803079) (lf 1116999919636250640) (lf 4764803079) (lf 4764803079)) (node (lf 1053944579064422562) (lf 98959536488472) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 65426781003847) (lf 1116991671688134708) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150697582724241866934) (lf 97866467393556) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1171471) (lf 113262784528424) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 119852807913496) (lf 134702591025317) (lf 134702591025317)) (node (lf 1126020867820175514) (lf 136347495596096) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1720445434587955310) (lf 134151425392676) (lf 1720445434587955310) (lf 1720445434587955310))) (node (node (lf 5838921751) (lf 1080966176089964602) (lf 5838921751) (lf 5838921751)) (node (lf 137451504287914) (lf 810743593928343592) (lf 137451504287914) (lf 137451504287914)) (node (lf 909415) (lf 1080981565830070358) (lf 909415) (lf 909415)) (node (lf 3391789) (lf 118759604551736) (lf 3391789) (lf 3391789))) (node (node (lf 1269911) (lf 1117010368419266646) (lf 1269911) (lf 1269911)) (node (lf 8043708269824413548682) (lf 119852807913512) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943823) (lf 6051198665889813790732) (lf 16040943823) (lf 16040943823)) (node (lf 3514795) (lf 8117540285406610391122) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133852274697) (lf 13086916632) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745452199) (lf 819754091852234776) (lf 11745452199) (lf 11745452199)) (node (lf 1108003719927611542) (lf 1080963973643763766) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445854497302812229816) (lf 7969903248337021779988) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1187857) (lf 918841538044854318) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 1135043453861691416) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057741) (lf 8855355999663247949896) (lf 68725987057741) (lf 68725987057741)) (node (lf 8657969249) (lf 1359910) (lf 8657969249) (lf 8657969249))) (node (node (lf 84628054252196339615170568) (lf 119859854393408) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 178125984563204) (lf 1080962874132037672) (lf 178125984563204) (lf 178125984563204)) (node (lf 1621357445350228008) (lf 7748299118475156291592) (lf 1621357445350228008) (lf 1621357445350228008)) (node (lf 3391803) (lf 8707836081472738623544) (lf 3391803) (lf 3391803))) (node (node (lf 10805805200) (lf 1135043458626453624) (lf 10805805200) (lf 10805805200)) (node (lf 130305886871693) (lf 1135043453861691432) (lf 130305886871693) (lf 130305886871693)) (node (lf 7718199347) (lf 97865930522636) (lf 7718199347) (lf 7718199347)) (lf 3506545)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 1116971880478474256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 63228026216531) (lf 7379535397975390371892) (lf 63228026216531) (lf 63228026216531)) (node (lf 112434676557187077582258228) (lf 7969903243938975268876) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10403029131) (lf 918841536836894748) (lf 10403029131) (lf 10403029131)) (node (lf 133602945179827) (lf 102261024309272) (lf 133602945179827) (lf 133602945179827)) (node (lf 66526426767385) (lf 900822185693216826) (lf 66526426767385) (lf 66526426767385)) (node (lf 68727732084845) (lf 8117315080136474017828) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013723795) (lf 100066497396790) (lf 12013723795) (lf 12013723795)) (node (lf 31339772715033) (lf 918820090991345692) (lf 31339772715033) (lf 31339772715033)) (node (lf 12987084341976316444704) (lf 963882476215369804) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 3326221) (lf 7969822195638356869162) (lf 3326221) (lf 3326221))) (node (node (lf 85837127537679366701088780) (lf 112161125466188) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8486466157489704943750) (lf 113254932676648) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194637) (lf 101164197019656) (lf 7584194637) (lf 7584194637)) (node (lf 3211591) (lf 115462009143366) (lf 3211591) (lf 3211591)))) (node (node (node (lf 172037) (lf 107212047908880) (lf 172037) (lf 172037)) (node (lf 31338833158153) (lf 918813494458548240) (lf 31338833158153) (lf 31338833158153)) (node (lf 5704933397) (lf 918833285667848244) (lf 5704933397) (lf 5704933397)) (node (lf 8121147447) (lf 90169885884436) (lf 8121147447) (lf 8121147447))) (node (node (lf 112709673787531) (lf 107214463729704) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339638464533) (lf 1117002666804314136) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003542139091) (lf 112155823800384) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345131228) (lf 111061680865316) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99516339626131) (lf 107214866481210) (lf 99516339626131) (lf 99516339626131)) (node (lf 136351858475188) (lf 963856087936303132) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990891) (lf 117654187327572) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 118759201898546) (lf 3359007) (lf 3359007))) (node (node (lf 990878240020267148) (lf 117660831105108) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663051) (lf 1135017065582231592) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 115457848393736) (lf 1957999) (lf 1957999)) (node (lf 3391835) (lf 9003002010946742485066) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208302727) (lf 107212852920344) (lf 11208302727) (lf 11208302727)) (node (lf 2885984269) (lf 109955994943512) (lf 2885984269) (lf 2885984269)) (node (lf 119311441748167) (lf 9298140896832749518900) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131065) (lf 101165002326036) (lf 8121131065) (lf 8121131065))) (node (node (lf 5301723143) (lf 119859854393384) (lf 5301723143) (lf 5301723143)) (node (lf 1098979476296319140) (lf 138546787287064) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332555817037) (lf 119853210615872) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056439) (lf 8707836070477622345764) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 109962102112320) (lf 14429642887) (lf 14429642887)) (node (lf 175926222979104) (lf 95663149137960) (lf 175926222979104) (lf 175926222979104)) (node (lf 6912794663) (lf 1135026961187078234) (lf 6912794663) (lf 6912794663)) (node (lf 3440943) (lf 108863999754296) (lf 3440943) (lf 3440943))) (node (node (lf 1318945) (lf 1080983768276009050) (lf 1318945) (lf 1318945)) (node (lf 1679437) (lf 138546787287080) (lf 1679437) (lf 1679437)) (node (lf 16040714415) (lf 9002677717688710758412) (lf 16040714415) (lf 16040714415)) (node (lf 3342691) (lf 9003002015344788996178) (lf 3342691) (lf 3342691)))) (node (node (node (lf 79791760605869319544422404) (lf 10939531288) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040452263) (lf 98961684070424) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603545) (lf 900819987475267638) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056315) (lf 129752305074196) (lf 2056315) (lf 2056315))) (node (node (lf 1224996691971784712) (lf 981891932828155950) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135801968418983) (lf 900805692213231644) (lf 135801968418983) (lf 135801968418983)) (node (lf 51132995575837) (lf 963880277192114248) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249050865) (lf 129753513033766) (lf 17249050865) (lf 17249050865))) (node (node (lf 3959660571) (lf 131954482479168) (lf 3959660571) (lf 3959660571)) (node (lf 47834058006599) (lf 900819985864507432) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742795) (lf 6789140484234552836104) (lf 7315742795) (lf 7315742795)) (node (lf 3522875) (lf 134153707094086) (lf 3522875) (lf 3522875))) (node (node (lf 417827) (lf 79169132363792) (lf 417827) (lf 417827)) (node (lf 129756131049612) (lf 819750795330633774) (lf 129756131049612) (lf 129756131049612)) (node (lf 16443662515) (lf 7453313345080875483148) (lf 16443662515) (lf 16443662515)) (lf 3309941))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 702640709391581200) (lf 1351717) (lf 1351717)) (node (lf 1504245711217672206) (lf 918829987132964910) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16309182643) (lf 9002839847275296391180) (lf 16309182643) (lf 16309182643))) (node (node (lf 79174032212100) (lf 89620666974236) (lf 79174032212100) (lf 79174032212100)) (node (lf 16107552912) (lf 900819985864507416) (lf 16107552912) (lf 16107552912)) (node (lf 48934106505241) (lf 100062001266742) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980599027) (lf 9002956945263654748180) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805715085) (lf 819754099167117364) (lf 10805715085) (lf 10805715085)) (node (lf 1107986675685277846) (lf 1116978477548240924) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 121510733389981) (lf 1135017065582329928) (lf 121510733389981) (lf 121510733389981)) (node (lf 3195139) (lf 118758396592166) (lf 3195139) (lf 3195139))) (node (node (lf 12550643867) (lf 109962102210632) (lf 12550643867) (lf 12550643867)) (node (lf 127007486189767) (lf 1080963973643681832) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906726091) (lf 8117306057544056471560) (lf 15906726091) (lf 15906726091)) (node (lf 3473729) (lf 1769560) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 810727104206766096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410953375891) (lf 918833285130879028) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664576181) (lf 120955675049996) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11476885643) (lf 963877533110681628) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273753084066) (lf 5637668888) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 136354006221000) (lf 981886979791339578) (lf 136354006221000) (lf 136354006221000)) (node (lf 14020102025499227619420) (lf 7969759141945038684196) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 7748434236364146507923) (lf 107214598209590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023605) (lf 7527172387765978988572) (lf 66524816023605) (lf 66524816023605)) (node (lf 942187) (lf 1135019264605585484) (lf 942187) (lf 942187)) (node (lf 3178773) (lf 118758665027626) (lf 3178773) (lf 3178773))) (node (node (lf 86322065875085) (lf 1080976073842098252) (lf 86322065875085) (lf 86322065875085)) (node (lf 4899528713) (lf 131948912050216) (lf 4899528713) (lf 4899528713)) (node (lf 139104127639757) (lf 8707691939896383438856) (lf 139104127639757) (lf 139104127639757)) (node (lf 3408207) (lf 8117540278809540624454) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10000375941) (lf 89619862028304) (lf 10000375941) (lf 10000375941)) (node (lf 3959808043) (lf 900805692213133336) (lf 3959808043) (lf 3959808043)) (node (lf 5973385237) (lf 9150503893848021368884) (lf 5973385237) (lf 5973385237)) (node (lf 16712130775) (lf 91269397528596) (lf 16712130775) (lf 16712130775))) (node (node (lf 112710479093893) (lf 4295295011) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716973740197) (lf 112156629106712) (lf 101716973740197) (lf 101716973740197)) (node (lf 138003407855819) (lf 1135019264605519936) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609204256988) (lf 129753378816036) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 98966046916740) (lf 102265520816186) (lf 98966046916740) (lf 98966046916740)) (node (lf 1414197357163462682) (lf 963856088607408156) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1597603) (lf 1135026961187029076) (lf 1597603) (lf 1597603)) (node (lf 3178789) (lf 134152364916786) (lf 3178789) (lf 3178789))) (node (node (lf 221207) (lf 131952334995540) (lf 221207) (lf 221207)) (node (lf 120410416455883) (lf 1080976068271767592) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449927759) (lf 7969939270536971042824) (lf 7449927759) (lf 7449927759)) (node (lf 3244381) (lf 134154512400466) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13355901063) (lf 107214597963800) (lf 13355901063) (lf 13355901063)) (node (lf 164933992218636) (lf 119852807553048) (lf 164933992218636) (lf 164933992218636)) (node (lf 135804250415255) (lf 9298276004821570879540) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775325369) (lf 1212436) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13892722831) (lf 136350381572136) (lf 13892722831) (lf 13892722831)) (node (lf 1499191) (lf 1117012562409111576) (lf 1499191) (lf 1499191)) (node (lf 51133398294557) (lf 1135039055815114816) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067577) (lf 93469628776486) (lf 8658067577) (lf 8658067577))) (node (node (lf 31337759285257) (lf 113260637044800) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630403) (lf 900818886352863272) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 6272523563778688778248) (lf 15503777959) (lf 15503777959)) (node (lf 3326259) (lf 115461069619256) (lf 3326259) (lf 3326259))) (node (node (lf 2214797329) (lf 131954482479200) (lf 2214797329) (lf 2214797329)) (node (lf 59928551710733) (lf 1117012562409111592) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194349) (lf 7969732107153134878732) (lf 16175194349) (lf 16175194349)) (lf 3244397)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 125356406513826) (lf 810727101253877776) (lf 125356406513826) (lf 125356406513826)) (node (lf 130855776895174) (lf 95663954755630) (lf 130855776895174) (lf 130855776895174)) (node (lf 66528306159701) (lf 115458116829196) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 109960827576454) (lf 878301993364799516) (lf 109960827576454) (lf 109960827576454)) (node (lf 1466419) (lf 963870381587218456) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 1116992771199860790) (lf 53332287332377) (lf 53332287332377)) (node (lf 16846315739) (lf 9003001981259928535060) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570207763) (lf 107214463991860) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558581) (lf 7379508363183486566428) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510666272924) (lf 981894676372734024) (lf 121510666272924) (lf 121510666272924)) (node (lf 3482023) (lf 9002956955159259398182) (lf 3482023) (lf 3482023))) (node (node (lf 12550627467) (lf 109962102308936) (lf 12550627467) (lf 12550627467)) (node (lf 127007083520135) (lf 900822184887795752) (lf 127007083520135) (lf 127007083520135)) (node (lf 16846250187) (lf 8117315064743311228936) (lf 16846250187) (lf 16846250187)) (node (lf 3178821) (lf 118761349382226) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 878287698908119056) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 918813493921579024) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1089990970752647314) (lf 1135006070465888308) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104664461493) (lf 8707836057283482812428) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1155085) (lf 107212853477404) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 136347495432216) (lf 1482805) (lf 1482805)) (node (lf 51133398278219) (lf 109956800512064) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245805) (lf 101166076067876) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 46731190542357) (lf 100066497658934) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953443865) (lf 900805693824106524) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990885) (lf 9298140910026889052236) (lf 1990885) (lf 1990885)) (node (lf 3473689) (lf 108863060230186) (lf 3473689) (lf 3473689))) (node (node (lf 121506840682645) (lf 963883583041880142) (lf 121506840682645) (lf 121506840682645)) (node (lf 119310502125705) (lf 927851479636181032) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127590605) (lf 120955406614536) (lf 139104127590605) (lf 139104127590605)) (node (lf 3227987) (lf 120959835799626) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1105927) (lf 89619862126608) (lf 1105927) (lf 1105927)) (node (lf 129205167055019) (lf 85768349646872) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045589) (lf 981883680853753908) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781975) (lf 93468420816916) (lf 16577781975) (lf 16577781975))) (node (node (lf 918820095555379338) (lf 109964249595944) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 134702322573477) (lf 113255335444504) (lf 134702322573477) (lf 134702322573477)) (node (lf 1126020867820241098) (lf 119852807913536) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1007735) (lf 118758262374436) (lf 1007735) (lf 1007735))) (node (node (lf 3691192343) (lf 981891933633462330) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109979) (lf 1116978477548699676) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443547813) (lf 1117024657037197396) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 111063023042616) (lf 3326245) (lf 3326245))) (node (node (lf 1319067) (lf 981902379597906006) (lf 1319067) (lf 1319067)) (node (lf 129207314800843) (lf 113256140750888) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 8707836055084459556872) (lf 16175194343) (lf 16175194343)) (node (lf 3440993) (lf 129757136912476) (lf 3440993) (lf 3440993)))) (node (node (node (lf 22541666164743) (lf 112161125400600) (lf 22541666164743) (lf 22541666164743)) (node (lf 1360112928808026126) (lf 138546786926616) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 972895731106496662) (lf 927841584031465526) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141303956054201) (lf 129752305074196) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 13892706439) (lf 878301994572759086) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 138546787385368) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555767885) (lf 7896125307828606435400) (lf 53332555767885) (lf 53332555767885)) (node (lf 8658034801) (lf 101166210285606) (lf 8658034801) (lf 8658034801))) (node (node (lf 84626873552489231146975240) (lf 13086916672) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 5704884229) (lf 963869282075574312) (lf 5704884229) (lf 5704884229)) (node (lf 7583899689) (lf 6789068426640514777096) (lf 7583899689) (lf 7583899689)) (node (lf 3506487) (lf 8117513249515194957880) (lf 3506487) (lf 3506487))) (node (node (lf 6509830161) (lf 1117024662070427760) (lf 6509830161) (lf 6509830161)) (node (lf 12249124504285601153036) (lf 138546787385384) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7986913395) (lf 6789167508031340363788) (lf 7986913395) (lf 7986913395)) (lf 3408241)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 918813493921382416) (lf 1368103) (lf 1368103)) (node (lf 1071970524325265550) (lf 7379517383576880857140) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 66528305913909) (lf 134149814779916) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 2885804043) (lf 107212853215260) (lf 2885804043) (lf 2885804043)) (node (lf 92487031319405306755432466) (lf 1135007169977434136) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526963769417) (lf 102261024358458) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846119099) (lf 7305658340891777351716) (lf 16846119099) (lf 16846119099))) (node (node (lf 10403094675) (lf 1080962877555081268) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558569) (lf 819740899725983772) (lf 35737953558569) (lf 35737953558569)) (node (lf 138553297830044) (lf 9150666034429723279432) (lf 138553297830044) (lf 138553297830044)) (node (lf 3293449) (lf 101166478721066) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 1117002669690388552) (lf 1286173) (lf 1286173)) (node (lf 7896134315035445444742) (lf 1116994970222805032) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584194667) (lf 93467615510536) (lf 7584194667) (lf 7584194667)) (node (lf 3293509) (lf 134154915053656) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483134469) (lf 878301992559493136) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174537) (lf 7527172381168909221904) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241820755) (lf 900818887963639860) (lf 6241820755) (lf 6241820755)) (node (lf 1135041812513980596) (lf 6567779561946705330196) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5167620109) (lf 1135014318951071772) (lf 5167620109) (lf 5167620109)) (node (lf 29140480991253) (lf 963880277192015896) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765696388745191309338) (lf 1117002666804314176) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 141304224719069) (lf 8707691955289546227748) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 83418980840614172431630340) (lf 1135007172595253302) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94300641405253634983526424) (lf 918820092333621276) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1990887) (lf 963883575726997582) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 101167015591986) (lf 3391773) (lf 3391773))) (node (node (lf 8117288054694580748428) (lf 1080977173353726030) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118760746303624) (lf 109957605818408) (lf 118760746303624) (lf 118760746303624)) (node (lf 1135039063399416012) (lf 7969885227341442498568) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3424599) (lf 8707836091368343273546) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4765048839) (lf 1134996725959720976) (lf 4765048839) (lf 4765048839)) (node (lf 1053937981793255562) (lf 100059182333976) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 47834326425623) (lf 1135006070466052148) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 7748434233061047418900) (lf 2039929) (lf 2039929))) (node (node (lf 3154255887) (lf 10939433000) (lf 3154255887) (lf 3154255887)) (node (lf 134702591025301) (lf 6443139096) (lf 134702591025301) (lf 134702591025301)) (node (lf 1126020317460381850) (lf 138546787287104) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2105595) (lf 8117513238520078680100) (lf 2105595) (lf 2105595))) (node (node (lf 12282159251) (lf 1116999922454822970) (lf 12282159251) (lf 12282159251)) (node (lf 137451504287898) (lf 900815587817930792) (lf 137451504287898) (lf 137451504287898)) (node (lf 974951) (lf 1117010363385905238) (lf 974951) (lf 974951)) (node (lf 3457325) (lf 120958627840056) (lf 3457325) (lf 3457325))) (node (node (lf 1269903) (lf 1135024766928781398) (lf 1269903) (lf 1269903)) (node (lf 8634004080183119200394) (lf 6443139112) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943791) (lf 81373255860236) (lf 16040943791) (lf 16040943791)) (node (lf 3539297) (lf 8707836095766389784658) (lf 3539297) (lf 3539297)))) (node (node (node (lf 40134926016521) (lf 117658683621400) (lf 40134926016521) (lf 40134926016521)) (node (lf 11745452175) (lf 98960341893144) (lf 11745452175) (lf 11745452175)) (node (lf 1777753) (lf 1116992771199598646) (lf 1777753) (lf 1777753)) (node (lf 1121531563521802424) (lf 115458653700116) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10035172900632860393480) (lf 927848737299611694) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669479) (lf 810733698323644444) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555702301) (lf 9150503904843137646664) (lf 53332555702301) (lf 53332555702301)) (node (lf 8657969217) (lf 115459861659686) (lf 8657969217) (lf 8657969217))) (node (node (lf 84628054252200188107210760) (lf 10939531328) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 178126521434116) (lf 1116991671687872552) (lf 178126521434116) (lf 178126521434116)) (node (lf 1621361843396739112) (lf 7969660047360073564168) (lf 1621361843396739112) (lf 1621361843396739112)) (node (lf 3440955) (lf 9003002001051137835064) (lf 3440955) (lf 3440955))) (node (node (lf 303139) (lf 702640708586242064) (lf 303139) (lf 303139)) (node (lf 130306960629901) (lf 7379508373079091216430) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577896691) (lf 97865930522636) (lf 16577896691) (lf 16577896691)) (lf 3539313)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 810727102059282448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033618214931) (lf 837768492375031860) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724918087124272185396) (lf 8117477196528920117260) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 11476770955) (lf 927831143905607708) (lf 11476770955) (lf 11476770955)) (node (lf 102816485367955) (lf 1116994970222805016) (lf 102816485367955) (lf 102816485367955)) (node (lf 136903762043081) (lf 900822186498523194) (lf 136903762043081) (lf 136903762043081)) (node (lf 70926889558125) (lf 8707610890496253411364) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161207443) (lf 107214598045750) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 85767544635420) (lf 66524279136297) (lf 66524279136297)) (node (lf 1585337444088905760) (lf 981896874993287244) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 3375377) (lf 8707691958588081111082) (lf 3375377) (lf 3375377))) (node (node (lf 10478164982626875818004) (lf 112163272949836) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1646665) (lf 5637668904) (lf 1646665) (lf 1646665)) (node (lf 8389501005) (lf 7305739390291907379208) (lf 8389501005) (lf 8389501005)) (node (lf 3342663) (lf 118760544075846) (lf 3342663) (lf 3342663)))) (node (node (node (lf 303109) (lf 900827137522073616) (lf 303109) (lf 303109)) (node (lf 3825541157) (lf 79171280338960) (lf 3825541157) (lf 3825541157)) (node (lf 64327135158293) (lf 7896125296833490157620) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896983) (lf 7748371182666264117268) (lf 7986896983) (lf 7986896983))) (node (node (lf 112710479093899) (lf 100066497314856) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864357) (lf 1135017065582231576) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510733439131) (lf 981896874993221696) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975724) (lf 1343524) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 99516339626117) (lf 918836589504331834) (lf 99516339626117) (lf 99516339626117)) (node (lf 16644513974) (lf 981870486714220572) (lf 16644513974) (lf 16644513974)) (node (lf 1925315) (lf 1080981565829988436) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 120958225186866) (lf 3408159) (lf 3408159))) (node (node (lf 990879889489035404) (lf 119857706909780) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 50033081294923) (lf 927853678659469352) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211047) (lf 118756383326216) (lf 7584211047) (lf 7584211047)) (node (lf 3440987) (lf 9003074068540780544074) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13355786375) (lf 10939072536) (lf 13355786375) (lf 13355786375)) (node (lf 7315218469) (lf 112155286634520) (lf 7315218469) (lf 7315218469)) (node (lf 135804250415315) (lf 1116991671688233012) (lf 135804250415315) (lf 135804250415315)) (node (lf 8120901689) (lf 7748461254658811691028) (lf 8120901689) (lf 8120901689))) (node (node (lf 5301985295) (lf 10939531304) (lf 5301985295) (lf 5301985295)) (node (lf 1098979476296319124) (lf 117654187327512) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057755) (lf 1117012562409111616) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 9002983975657512042532) (lf 2056431) (lf 2056431))) (node (node (lf 14429905047) (lf 109964249595968) (lf 14429905047) (lf 14429905047)) (node (lf 175930450911288) (lf 95663954444328) (lf 175930450911288) (lf 175930450911288)) (node (lf 16040911047) (lf 1117024657037197408) (lf 16040911047) (lf 16040911047)) (node (lf 3457327) (lf 8707755016679445807160) (lf 3457327) (lf 3457327))) (node (node (lf 2214830105) (lf 1080983770423492698) (lf 2214830105) (lf 2214830105)) (node (lf 6241755211) (lf 117654187327528) (lf 6241755211) (lf 6241755211)) (node (lf 8855513644349823500462) (lf 6125057699778824273932) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178857) (lf 9003002018643323879512) (lf 3178857) (lf 3178857)))) (node (node (node (lf 79791760605869320014209030) (lf 13087014936) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1071952929991475342) (lf 963869282075574296) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53332287348809) (lf 9150485880549023481910) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389615731) (lf 134150351650836) (lf 8389615731) (lf 8389615731))) (node (node (lf 1224996691971768328) (lf 107214061436974) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135801968418967) (lf 918820090991149084) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725718556701) (lf 981894675970031688) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249018097) (lf 134151559610406) (lf 17249018097) (lf 17249018097))) (node (node (lf 6107144219) (lf 136352529055808) (lf 6107144219) (lf 6107144219)) (node (lf 56630687948871) (lf 918834384642424872) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742763) (lf 90169080578056) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 1654858) (lf 3350935) (lf 3350935))) (node (node (lf 1351843) (lf 900799095143333904) (lf 1351843) (lf 1351843)) (node (lf 1062970472097464460) (lf 837765193840148526) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577880275) (lf 101164465455116) (lf 16577880275) (lf 16577880275)) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 286725) (lf 286725)) (node (lf 3557105701) (lf 702640711002193936) (lf 3557105701) (lf 3557105701)) (node (lf 1504262753983479822) (lf 927837186387722286) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 9224480056519836713138) (lf 108861046964236) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 900799099506311300) (lf 107212853018652) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16107552912) (lf 918834384642424856) (lf 16107552912) (lf 16107552912)) (node (lf 66526426882073) (lf 1116992771199762486) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599019) (lf 8117540251321749930004) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805715081) (lf 98966985769012) (lf 10805715081) (lf 10805715081)) (node (lf 1107986675685179542) (lf 1134992876326158364) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 139103053766813) (lf 963880277863219272) (lf 139103053766813) (lf 139103053766813)) (node (lf 3219847) (lf 120957419880486) (lf 3219847) (lf 3219847))) (node (node (lf 14698127515) (lf 109964249694280) (lf 14698127515) (lf 14698127515)) (node (lf 113812943986823) (lf 1116992771199516712) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906726059) (lf 91268592222216) (lf 15906726059) (lf 15906726059)) (node (lf 3506497) (lf 1802332) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7158066364012550996100) (lf 13086916643) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981531652258) (lf 9150395787665754980368) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1089990970954113218) (lf 98961684168756) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104933028069) (lf 129751768203276) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624369291) (lf 981874339434151964) (lf 13624369291) (lf 13624369291)) (node (lf 8929043885775664726162) (lf 117653516058648) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 136354006221000) (lf 1080966172667281466) (lf 136354006221000) (lf 136354006221000)) (node (lf 14020102025499227553884) (lf 6789203550022498926628) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1220629) (lf 963877534855512118) (lf 1220629) (lf 1220629)) (node (lf 31339638497305) (lf 900805693018800156) (lf 31339638497305) (lf 31339638497305)) (node (lf 1594336947366314018) (lf 963882476886474828) (lf 1594336947366314018) (lf 1594336947366314018)) (node (lf 3326229) (lf 120957688315946) (lf 3326229) (lf 3326229))) (node (node (lf 121506572230805) (lf 1117004870861127756) (lf 121506572230805) (lf 121506572230805)) (node (lf 729161) (lf 136347495432232) (lf 729161) (lf 729161)) (node (lf 139104396091621) (lf 108860778528776) (lf 139104396091621) (lf 139104396091621)) (node (lf 3457359) (lf 9003002008747719229510) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11074117765) (lf 107212048072720) (lf 11074117765) (lf 11074117765)) (node (lf 3154468875) (lf 918820090991050776) (lf 3154468875) (lf 3154468875)) (node (lf 64327403610133) (lf 9298077846437966217268) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130743) (lf 91269397528596) (lf 16712130743) (lf 16712130743))) (node (node (lf 702640716170477700) (lf 10939269160) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101716973740181) (lf 1080976068271767576) (lf 101716973740181) (lf 101716973740181)) (node (lf 120410684874907) (lf 113255335444544) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056891) (lf 134151425392676) (lf 1056891) (lf 1056891))) (node (node (lf 810733704834072708) (lf 107214866645050) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1414197357163397146) (lf 981870487116922908) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 8929278100447367282850) (lf 131948912312404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 9002956961756329164850) (lf 3195173) (lf 3195173))) (node (node (lf 221199) (lf 131954482479188) (lf 221199) (lf 221199)) (node (lf 129206509478091) (lf 1117004865827602472) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449731119) (lf 8117513223126915891208) (lf 7449731119) (lf 7449731119)) (node (lf 3318163) (lf 120960775323736) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 107214866432024) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 6442778648) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 837769592691966006) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283609) (lf 115458653700116) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 11745222795) (lf 136352529055784) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258023) (lf 1135026961187029016) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605901) (lf 1135043453861691456) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067569) (lf 97867675353126) (lf 8658067569) (lf 8658067569))) (node (node (lf 48929945329673) (lf 113262784528448) (lf 48929945329673) (lf 48929945329673)) (node (lf 1663171) (lf 918833285130780712) (lf 1663171) (lf 1663171)) (node (lf 1108016365720617126) (lf 76974940848136) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424565) (lf 118759604551736) (lf 3424565) (lf 3424565))) (node (node (lf 4362346521) (lf 136352529055840) (lf 4362346521) (lf 4362346521)) (node (lf 7315628109) (lf 1135026961187029032) (lf 7315628109) (lf 7315628109)) (node (lf 17248952557) (lf 6272640659568023879692) (lf 17248952557) (lf 17248952557)) (lf 3211631)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 125355399856260) (lf 819734300642836496) (lf 125355399856260) (lf 125355399856260)) (node (lf 113813011087502) (lf 1080959575597416494) (lf 113813011087502) (lf 113813011087502)) (node (lf 68727329415253) (lf 118756651761676) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 109960827576452) (lf 837759151358033948) (lf 109960827576452) (lf 109960827576452)) (node (lf 32439284441139) (lf 100062001020952) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526426865737) (lf 9150666024534118629430) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846315707) (lf 6272640672762163413028) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570256915) (lf 963877534721294388) (lf 5570256915) (lf 5570256915)) (node (lf 31339772813353) (lf 810733700471226396) (lf 31339772813353) (lf 31339772813353)) (node (lf 138553297944732) (lf 1080973869248675912) (lf 138553297944732) (lf 138553297944732)) (node (lf 3383707) (lf 8707836071577133973542) (lf 3383707) (lf 3383707))) (node (node (lf 14698111115) (lf 109964249792584) (lf 14698111115) (lf 14698111115)) (node (lf 127008023109831) (lf 918836583665713192) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 8707610875103090622472) (lf 16846250155) (lf 16846250155)) (node (lf 3195205) (lf 134154512400466) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 89619861667856) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174565) (lf 79170474868752) (lf 31338833174565) (lf 31338833174565)) (node (lf 8929206034056095482002) (lf 7527172400960118521908) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 9002983962463372509196) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946296333) (lf 1080953531236483100) (lf 1946296333) (lf 1946296333)) (node (lf 31339638579237) (lf 138546787123224) (lf 31339638579237) (lf 31339638579237)) (node (lf 12765696388745191374922) (lf 963880277192015936) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 139105067245789) (lf 101166076067876) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 46732801155093) (lf 107214598307894) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023593) (lf 9298059818845317169180) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876163) (lf 1117004865827766348) (lf 1876163) (lf 1876163)) (node (lf 3490073) (lf 134151828045866) (lf 3490073) (lf 3490073))) (node (node (lf 121506840682637) (lf 981897981551394894) (lf 121506840682637) (lf 121506840682637)) (node (lf 14497161414) (lf 109956800512040) (lf 14497161414) (lf 14497161414)) (node (lf 9298240007368016167116) (lf 129751499767816) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3293523) (lf 129755928952906) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1006706695) (lf 107212048171024) (lf 1006706695) (lf 1006706695)) (node (lf 129204361715851) (lf 1116978477548142616) (lf 129204361715851) (lf 129204361715851)) (node (lf 7852433429) (lf 98962489638964) (lf 7852433429) (lf 7852433429)) (node (lf 16577781943) (lf 6789203541226405904404) (lf 16577781943) (lf 16577781943))) (node (node (lf 918820095354028164) (lf 112161125400616) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702322573461) (lf 1117005965339246616) (lf 134702322573461) (lf 134702322573461)) (node (lf 990912328639266970) (lf 6443139136) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1007727) (lf 120957285662756) (lf 1007727) (lf 1007727))) (node (node (lf 5838675991) (lf 102265520914490) (lf 5838675991) (lf 5838675991)) (node (lf 138001260044443) (lf 1134992876326617116) (lf 138001260044443) (lf 138001260044443)) (node (lf 134156258156708) (lf 1135039055815114836) (lf 134156258156708) (lf 134156258156708)) (node (lf 3162407) (lf 1507384) (lf 3162407) (lf 3162407))) (node (node (lf 1319063) (lf 117660831187030) (lf 1319063) (lf 1319063)) (node (lf 120410416439435) (lf 1117005965339246632) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194319) (lf 8707854069482969071624) (lf 16175194319) (lf 16175194319)) (node (lf 3473761) (lf 134155183489116) (lf 3473761) (lf 3473761)))) (node (node (node (lf 22541666164741) (lf 112163272884248) (lf 22541666164741) (lf 22541666164741)) (node (lf 1360147563759878158) (lf 95663149137944) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1108004270019068054) (lf 100061195796534) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153058410315284696) (lf 134150351650836) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 13892968591) (lf 107214061174830) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957911) (lf 1117024657037197336) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057749) (lf 8043699260418551283784) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034785) (lf 7969822193439333613606) (lf 8658034785) (lf 8658034785))) (node (node (lf 84628054144109948558278664) (lf 117660831105088) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 178126521466952) (lf 981883680853491752) (lf 178126521466952) (lf 178126521466952)) (node (lf 8120770601) (lf 81372987424776) (lf 8120770601) (lf 8120770601)) (node (lf 3277113) (lf 8707809059874974351416) (lf 3277113) (lf 3277113))) (node (node (lf 6510092321) (lf 1135039058432458864) (lf 6510092321) (lf 6510092321)) (node (lf 130306960629963) (lf 1117024657037197352) (lf 130306960629963) (lf 130306960629963)) (node (lf 7852679251) (lf 93467883945996) (lf 7852679251) (lf 7852679251)) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 79170474672144) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728595) (lf 819754094670823476) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 108861046964236) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5033517067) (lf 900809546141335580) (lf 5033517067) (lf 5033517067)) (node (lf 102816619602099) (lf 102258876825624) (lf 102816619602099) (lf 102816619602099)) (node (lf 53332287234073) (lf 1116994970222854202) (lf 53332287234073) (lf 53332287234073)) (node (lf 9298289549712696230074) (lf 91270471270436) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013707411) (lf 1135014320561684532) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 837755299040804892) (lf 35737953558553) (lf 35737953558553)) (node (lf 1585337444088905816) (lf 9298239987019668127816) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 3326217) (lf 7305739408983605051434) (lf 3326217) (lf 3326217))) (node (node (lf 51129237020685) (lf 1117002671837872200) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486430125394151096454) (lf 109955995140136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930637) (lf 97865662087176) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342661) (lf 129757136912476) (lf 3342661) (lf 3342661)))) (node (node (node (lf 106501) (lf 837759150552727568) (lf 106501) (lf 106501)) (node (lf 3825541159) (lf 900799095949033488) (lf 3825541159) (lf 3825541159)) (node (lf 51132995624981) (lf 8855337974269622157364) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 6789140490831622602772) (lf 2023543) (lf 2023543))) (node (node (lf 81000833945388945089052676) (lf 95668450738216) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64324987412517) (lf 109957605818392) (lf 64324987412517) (lf 64324987412517)) (node (lf 12765696388194831515674) (lf 1135017065582231616) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304224653533) (lf 9002839860469435924516) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 83418980840616371454885892) (lf 1135014320695902262) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 136901614297269) (lf 9150503880653881835548) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892547) (lf 113256140800078) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 108863597101106) (lf 3490077) (lf 3490077))) (node (node (lf 990879889489084564) (lf 1117005970372755534) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 118760746303624) (lf 1080973869248479272) (lf 118760746303624) (lf 118760746303624)) (node (lf 1135037413930598604) (lf 9002902895471056437256) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3490135) (lf 9002983996548232970314) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9597689991) (lf 1135014318145765392) (lf 9597689991) (lf 9597689991)) (node (lf 1053944578863022218) (lf 102258474024984) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12618104419557713788950) (lf 963869282746941492) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147449) (lf 9002812830075578630164) (lf 8121147449) (lf 8121147449))) (node (node (lf 5301739535) (lf 13086916648) (lf 5301739535) (lf 5301739535)) (node (lf 134702322458773) (lf 131948912214040) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 117654187327552) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 9002956954059747770404) (lf 2105591) (lf 2105591))) (node (node (lf 14429642899) (lf 1135009371618508858) (lf 14429642899) (lf 14429642899)) (node (lf 137451504222362) (lf 918829986595848232) (lf 137451504222362) (lf 137451504222362)) (node (lf 843847) (lf 9150666042126304673878) (lf 843847) (lf 843847)) (node (lf 3359023) (lf 129754720993336) (lf 3359023) (lf 3359023))) (node (node (lf 1237135) (lf 119857706958938) (lf 1237135) (lf 1237135)) (node (lf 8634058123378647646346) (lf 131948912214056) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911055) (lf 81373255860236) (lf 16040911055) (lf 16040911055)) (node (lf 3162467) (lf 9002984000946279481426) (lf 3162467) (lf 3162467)))) (node (node (node (lf 40134926082057) (lf 117660831105048) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040452267) (lf 900818886352863256) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348821) (lf 1135007169977516086) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058410315055288) (lf 118757188632596) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1224988445433233416) (lf 107214061338670) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135802102669463) (lf 819740897712603164) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725987057693) (lf 9298077857433082495048) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657838145) (lf 118758396592166) (lf 8657838145) (lf 8657838145))) (node (node (lf 84628054252200188107194376) (lf 13087014976) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 178126521466884) (lf 1135006070465789992) (lf 178126521466884) (lf 178126521466884)) (node (lf 1621361844067827752) (lf 9002677715489687502856) (lf 1621361844067827752) (lf 1621361844067827752)) (node (lf 3473723) (lf 1622086) (lf 3473723) (lf 3473723))) (node (node (lf 319523) (lf 79167521751056) (lf 319523) (lf 319523)) (node (lf 129757137707210) (lf 810743596075876398) (lf 129757137707210) (lf 129757137707210)) (node (lf 16846332147) (lf 101164465455116) (lf 16846332147) (lf 16846332147)) (lf 3178869)))) (node (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (node (lf 100617059360903) (lf 7527082309176361648144) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512451469814947858) (lf 837768493180338228) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 13724936101522781667380) (lf 8707773006888699510796) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 13624254603) (lf 927848736091652124) (lf 13624254603) (lf 13624254603)) (node (lf 133603213615283) (lf 109955995140120) (lf 133603213615283) (lf 133603213615283)) (node (lf 136354006221000) (lf 918836585008037946) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727329366109) (lf 6789167521225479897124) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013756563) (lf 900827140072210486) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 981870486714056732) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585337444088872992) (lf 112156629172300) (lf 1585337444088872992) (lf 1585337444088872992)) (node (lf 3408145) (lf 9002839863767970807850) (lf 3408145) (lf 3408145))) (node (node (lf 10478164982626875817996) (lf 963882483530252364) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 598087) (lf 117653516058664) (lf 598087) (lf 598087)) (node (lf 13429788193594314408012) (lf 101164197019656) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3162443) (lf 129755660517446) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9463472261) (lf 918823943845543952) (lf 9463472261) (lf 9463472261)) (node (lf 2751766537) (lf 1134986279256752144) (lf 2751766537) (lf 2751766537)) (node (lf 6241853525) (lf 8043699249423435006004) (lf 6241853525) (lf 6241853525)) (node (lf 7986667575) (lf 7969732111551181389844) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321394720901) (lf 107214597963816) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325255864341) (lf 112155823800344) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139083) (lf 112156629106752) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606975708) (lf 115459727441956) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 810733704834072708) (lf 918841538850160698) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16644513972) (lf 85768350105628) (lf 16644513972) (lf 16644513972)) (node (lf 1925283) (lf 1117010363385823316) (lf 1925283) (lf 1925283)) (node (lf 3473695) (lf 134152364916786) (lf 3473695) (lf 3473695))) (node (node (lf 270363) (lf 119859854393428) (lf 270363) (lf 270363)) (node (lf 58829979639883) (lf 112155823800360) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 120955406614536) (lf 7584211023) (lf 7584211023)) (node (lf 3473755) (lf 118761349382226) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11208351879) (lf 13086556184) (lf 11208351879) (lf 11208351879)) (node (lf 7315218445) (lf 113254932480024) (lf 7315218445) (lf 7315218445)) (node (lf 119311441748119) (lf 1135006070466150452) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950812216) (lf 9002839851673342902292) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9731956875) (lf 13087014952) (lf 9731956875) (lf 9731956875)) (node (lf 9002839869819446395028) (lf 1080981565829988376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332555816989) (lf 136347495694400) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023663) (lf 9003001990056021557284) (lf 2023663) (lf 2023663))) (node (node (lf 963870385950048390) (lf 112155286831139) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441222253865271328) (lf 819754091852234792) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 16040911015) (lf 1135043453861691488) (lf 16040911015) (lf 16040911015)) (node (lf 3506479) (lf 111063023042616) (lf 3506479) (lf 3506479))) (node (node (lf 2214830097) (lf 1117012567442522202) (lf 2214830097) (lf 2214830097)) (node (lf 7315497035) (lf 1117010363385823272) (lf 7315497035) (lf 7315497035)) (node (lf 1974385) (lf 6789140486433576091660) (lf 1974385) (lf 1974385)) (node (lf 3211625) (lf 9003074078436385194076) (lf 3211625) (lf 3211625)))) (node (node (node (lf 79791760605869320014209028) (lf 131954482479128) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 16174669969) (lf 98962489376792) (lf 16174669969) (lf 16174669969)) (node (lf 66526963769431) (lf 918834385179476022) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615707) (lf 7969939277134040809492) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956877) (lf 1080971124630487086) (lf 9731956877) (lf 9731956877)) (node (lf 135801968320663) (lf 85767544438812) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718491165) (lf 109957605916744) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304157634800) (lf 108862791794726) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 6107389979) (lf 138549404860480) (lf 6107389979) (lf 6107389979)) (node (lf 47834057990151) (lf 927841584031383592) (lf 47834057990151) (lf 47834057990151)) (node (lf 7181262891) (lf 7305649318299359805448) (lf 7181262891) (lf 7181262891)) (node (lf 3375425) (lf 118760812511306) (lf 3375425) (lf 3375425))) (node (node (lf 1368227) (lf 918813493921251344) (lf 1368227) (lf 1368227)) (node (lf 129757137707148) (lf 95663149285422) (lf 129757137707148) (lf 129757137707148)) (node (lf 16577880243) (lf 7969822179145682452492) (lf 16577880243) (lf 16577880243)) (lf 3375481))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3187075) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 10773132748219717271556) (lf 7379400270195359711248) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1504262753983447054) (lf 963865983540953134) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 2007157) (lf 111060070252556) (lf 2007157) (lf 2007157))) (node (node (lf 900799099506311300) (lf 878297595318222876) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16107552912) (lf 927841584031383576) (lf 16107552912) (lf 16107552912)) (node (lf 53332287332425) (lf 1135007169977679926) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980599003) (lf 8707836061681529323540) (lf 16980599003) (lf 16980599003))) (node (node (lf 720655664502898824) (lf 107214463828020) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1107986125593821334) (lf 783712102706954268) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139103053652125) (lf 9150548940839411433544) (lf 139103053652125) (lf 139103053652125)) (node (lf 3285391) (lf 129753513033766) (lf 3285391) (lf 3285391))) (node (node (lf 12550627475) (lf 963880284506996808) (lf 12550627475) (lf 12550627475)) (node (lf 127008023060679) (lf 1135007169977434152) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 91268592222216) (lf 16040943819) (lf 16040943819)) (node (lf 3522881) (lf 1933420) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 107212047581200) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 7379535378184181071888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981902380672499858) (lf 98962489475124) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028021) (lf 134149814779916) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13624500363) (lf 981891931620196380) (lf 13624500363) (lf 13624500363)) (node (lf 8929061900174174208146) (lf 6442975256) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16644776136) (lf 1135009369001033786) (lf 16644776136) (lf 16644776136)) (node (lf 14020088513050675347548) (lf 97867541135396) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15944596496389) (lf 981884785264377910) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524279119913) (lf 7896107269240841109532) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892581) (lf 9150548943038434689100) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 129753781469226) (lf 3375385) (lf 3375385))) (node (node (lf 121506572230797) (lf 1135019269370642508) (lf 121506572230797) (lf 121506572230797)) (node (lf 598025) (lf 138546787123240) (lf 598025) (lf 598025)) (node (lf 132507057823949) (lf 1114120) (lf 132507057823949) (lf 132507057823949)) (node (lf 3490127) (lf 115462277578826) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11074183301) (lf 963877532305375248) (lf 11074183301) (lf 11074183301)) (node (lf 7181131819) (lf 963856087935844376) (lf 7181131819) (lf 7181131819)) (node (lf 7852499029) (lf 927840484922605620) (lf 7852499029) (lf 7852499029)) (node (lf 16577880279) (lf 7748380189865518874644) (lf 16577880279) (lf 16577880279))) (node (node (lf 7526974222789667537028) (lf 13086752808) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702591025331) (lf 1117004865827602456) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407855771) (lf 1117005965339246656) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056887) (lf 108862657576996) (lf 1056887) (lf 1056887))) (node (node (lf 98966516703364) (lf 963877535123947578) (lf 98966516703364) (lf 98966516703364)) (node (lf 102816351084699) (lf 9298140883638609985564) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443613413) (lf 136347495694420) (lf 16443613413) (lf 16443613413)) (node (lf 3260709) (lf 9003001997752602951730) (lf 3260709) (lf 3260709))) (node (node (lf 188431) (lf 136352529055828) (lf 188431) (lf 188431)) (node (lf 113813212455051) (lf 1135019264605519912) (lf 113813212455051) (lf 113813212455051)) (node (lf 110620845065368920025317422) (lf 9002956938666584981512) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3375457) (lf 129756868477016) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7305658333200028598407) (lf 13086752792) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 131948911853592) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116066455) (lf 900819985864589366) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956283577) (lf 118757188632596) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13892706443) (lf 138549404860456) (lf 13892706443) (lf 13892706443)) (node (lf 11437512781245968695318) (lf 131948912312344) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 51133398229021) (lf 7600977402648716738632) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067553) (lf 97867675353126) (lf 8658067553) (lf 8658067553))) (node (node (lf 48932092846101) (lf 5637668899) (lf 48932092846101) (lf 48932092846101)) (node (lf 1728707) (lf 927840484519739432) (lf 1728707) (lf 1728707)) (node (lf 8121098313) (lf 76974940848136) (lf 8121098313) (lf 8121098313)) (node (lf 3359031) (lf 129754720993336) (lf 3359031) (lf 3359031))) (node (node (lf 6509830169) (lf 138549404860512) (lf 6509830169) (lf 6509830169)) (node (lf 6241755149) (lf 131948912312360) (lf 6241755149) (lf 6241755149)) (node (lf 140753663541484) (lf 91268860657676) (lf 140753663541484) (lf 140753663541484)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 1026919682161262724) (lf 79169132494864) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130855776895118) (lf 1135002771931168814) (lf 130855776895118) (lf 130855776895118)) (node (lf 68727597867093) (lf 120955675049996) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1138699) (lf 878304192388087836) (lf 1138699) (lf 1138699)) (node (lf 92487031319406406334308386) (lf 1080963973643681816) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48933972287513) (lf 9298239977124063477814) (lf 48933972287513) (lf 48933972287513)) (node (lf 16846250203) (lf 6789149506826970382372) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570453523) (lf 98966986031156) (lf 5570453523) (lf 5570453523)) (node (lf 31339772813337) (lf 810733701276532764) (lf 31339772813337) (lf 31339772813337)) (node (lf 1135028616763637916) (lf 1117002666804510792) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3178761) (lf 9003001991155533185062) (lf 3178761) (lf 3178761))) (node (node (lf 14698373275) (lf 1080973872671359048) (lf 14698373275) (lf 14698373275)) (node (lf 127008023044231) (lf 102261024309288) (lf 127008023044231) (lf 127008023044231)) (node (lf 15772246187) (lf 6789167505832317108232) (lf 15772246187) (lf 15772246187)) (node (lf 3227973) (lf 120960775323736) (lf 3227973) (lf 3227973)))) (node (node (node (lf 73733) (lf 107212047712272) (lf 73733) (lf 73733)) (node (lf 22542605918217) (lf 79171280175120) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973385299) (lf 900818887158333492) (lf 5973385299) (lf 5973385299)) (node (lf 9298276040563618513076) (lf 8707854071681992327180) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 42333143965709) (lf 1080971123422527516) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638579221) (lf 918844280247222296) (lf 31339638579221) (lf 31339638579221)) (node (lf 12765561280206010400794) (lf 109957605818432) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 139105067180253) (lf 7969822192339821985828) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 46732801187861) (lf 1080971125167358006) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023577) (lf 918820091528314908) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876131) (lf 1135019264605683788) (lf 1876131) (lf 1876131)) (node (lf 3522841) (lf 8707836073776157229098) (lf 3522841) (lf 3522841))) (node (node (lf 121506572181645) (lf 113260637192270) (lf 121506572181645) (lf 121506572181645)) (node (lf 118760746303624) (lf 963880277192015912) (lf 118760746303624) (lf 118760746303624)) (node (lf 1135039063399416036) (lf 134149546344456) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359063) (lf 134153975529546) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2617319431) (lf 1080971122617221136) (lf 2617319431) (lf 2617319431)) (node (lf 837765199679471754) (lf 1134992876326060056) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1761367) (lf 1080962874132299828) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 97866467393556) (lf 16577650871) (lf 16577650871))) (node (node (lf 918820095555379332) (lf 113260637044776) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101716973625493) (lf 117653516222488) (lf 101716973625493) (lf 101716973625493)) (node (lf 1126020867820241050) (lf 131948912214080) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 974959) (lf 129753378816036) (lf 974959) (lf 974959))) (node (node (lf 5838659603) (lf 107214866743354) (lf 5838659603) (lf 5838659603)) (node (lf 102816283967642) (lf 9298275991627431346204) (lf 102816283967642) (lf 102816283967642)) (node (lf 1892455) (lf 1135043453861691476) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 115461069619256) (lf 3309863) (lf 3309863))) (node (node (lf 1319055) (lf 1080981571400237142) (lf 1319055) (lf 1319055)) (node (lf 8634058124478226456770) (lf 117653516222504) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194287) (lf 9003001974662858768392) (lf 16175194287) (lf 16175194287)) (node (lf 3490145) (lf 134156257230956) (lf 3490145) (lf 3490145)))) (node (node (node (lf 22541666230281) (lf 113262784528408) (lf 22541666230281) (lf 22541666230281)) (node (lf 1360147563759845390) (lf 1116988373152940056) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1108004270018969750) (lf 100062001102902) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1153058410315284664) (lf 8117459186528457113620) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7600842263877932630150) (lf 900827139535339566) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669491) (lf 1135039055815114776) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555767837) (lf 918844281589432392) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034753) (lf 8707691956389057855526) (lf 8658034753) (lf 8658034753))) (node (node (lf 84628054252200188107210772) (lf 119857706909760) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1459212463857270788) (lf 98962489376808) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1621361844068073544) (lf 81372987424776) (lf 1621361844068073544) (lf 1621361844068073544)) (node (lf 3359035) (lf 9002956965054864048184) (lf 3359035) (lf 3359035))) (node (node (lf 10805813393) (lf 1135039060579942512) (lf 10805813393) (lf 10805813393)) (node (lf 121509793849485) (lf 1135039055815114792) (lf 121509793849485) (lf 121509793849485)) (node (lf 7852679219) (lf 7969759128750899150860) (lf 7852679219) (lf 7852679219)) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952419553314) (lf 79171279978512) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 50033618231379) (lf 9150404814656219037748) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172250681428) (lf 111060070252556) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 9597722763) (lf 900827138327379996) (lf 9597722763) (lf 9597722763)) (node (lf 100617462112403) (lf 900822184887795736) (lf 100617462112403) (lf 100617462112403)) (node (lf 66526963769369) (lf 7527172404258653405242) (lf 66526963769369) (lf 66526963769369)) (node (lf 2072701) (lf 7969741127546529169444) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 878304194132918326) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 900805692213428252) (lf 66524816023607) (lf 66524816023607)) (node (lf 1585320401323098144) (lf 927853679062138956) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3195149) (lf 101166478721066) (lf 3195149) (lf 3195149))) (node (node (lf 10477894764999764770828) (lf 927853686511222860) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8486466154191170060422) (lf 112155286831144) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389533805) (lf 97865662087176) (lf 8389533805) (lf 8389533805)) (node (lf 3162439) (lf 134155183489116) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483200005) (lf 89619861864464) (lf 2483200005) (lf 2483200005)) (node (lf 2751782921) (lf 9298059812248247402512) (lf 2751782921) (lf 2751782921)) (node (lf 7852433491) (lf 9298059832039456702516) (lf 7852433491) (lf 7852433491)) (node (lf 8121147479) (lf 90169885884436) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321394720907) (lf 107214061027368) (lf 86321394720907) (lf 86321394720907)) (node (lf 64324987412501) (lf 1080973869248479256) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439179) (lf 927853678659469376) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664527069) (lf 108862657576996) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 83418980840616371656237060) (lf 102265520652346) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416630964) (lf 9298077833243826683932) (lf 12416630964) (lf 12416630964)) (node (lf 1892515) (lf 981902372551442516) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 1458226) (lf 3522845) (lf 3522845))) (node (node (lf 990879889489084556) (lf 1135020368882270286) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14497161352) (lf 1117002666804314152) (lf 14497161352) (lf 14497161352)) (node (lf 1135039063399366860) (lf 111059801817096) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3359067) (lf 8707854105766852788298) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10134560903) (lf 89620666875928) (lf 10134560903) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 4295295000) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12618104419557713690646) (lf 981883681256456244) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8121131097) (lf 101165002326036) (lf 8121131097) (lf 8121131097))) (node (node (lf 5301723147) (lf 117660831105064) (lf 5301723147) (lf 5301723147)) (node (lf 828761849185206420) (lf 136347495596056) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332555817045) (lf 1117010363385823296) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105583) (lf 8117540260117842952228) (lf 2105583) (lf 2105583))) (node (node (lf 12282159239) (lf 1135014320964337722) (lf 12282159239) (lf 12282159239)) (node (lf 1126002723126591642) (lf 927837185984806952) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 843815) (lf 1080983764853325914) (lf 843815) (lf 843815)) (node (lf 3408175) (lf 134152767569976) (lf 3408175) (lf 3408175))) (node (node (lf 87971266216078) (lf 119859854442586) (lf 87971266216078) (lf 87971266216078)) (node (lf 8634058124478159274122) (lf 136347495596072) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 7748299120674179547148) (lf 16040911023) (lf 16040911023)) (node (lf 3309923) (lf 8707854110164899299410) (lf 3309923) (lf 3309923)))) (node (node (node (lf 79791760605864921497911300) (lf 119859854393368) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745419407) (lf 918833285130780696) (lf 11745419407) (lf 11745419407)) (node (lf 66526426882133) (lf 7527172402059630149686) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410180837560) (lf 120956211920916) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1224996691971784716) (lf 963877534318641198) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 100617327796375) (lf 85766202261532) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718556749) (lf 927851480038883400) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249050873) (lf 120957419880486) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269787) (lf 131952334995520) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 100059853537320) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 6272631650169745866760) (lf 7449976939) (lf 7449976939)) (node (lf 3506491) (lf 118760544075846) (lf 3506491) (lf 3506491))) (node (node (lf 352291) (lf 810727101253746704) (lf 352291) (lf 352291)) (node (lf 120960038027404) (lf 9150395804158429397038) (lf 120960038027404) (lf 120960038027404)) (node (lf 16443662547) (lf 7305739392490930634764) (lf 16443662547) (lf 16443662547)) (lf 3277173)))) (node (node (node (node (lf 1597579) (lf 3473791) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 810727103401459728) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470512453668838203410) (lf 9150422829054728552500) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 139104933028083) (lf 9002920912068589207564) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476787339) (lf 89620667334684) (lf 11476787339) (lf 11476787339)) (node (lf 102816619585683) (lf 112155286831128) (lf 102816619585683) (lf 102816619585683)) (node (lf 14564376776) (lf 102261024522298) (lf 14564376776) (lf 14564376776)) (node (lf 114852675792889672658419804) (lf 93469494558756) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161240211) (lf 918841538581725238) (lf 14161240211) (lf 14161240211)) (node (lf 35737953542185) (lf 85768349941788) (lf 35737953542185) (lf 35737953542185)) (node (lf 876647) (lf 1080976068271833164) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 108863060230186) (lf 3457297) (lf 3457297))) (node (node (lf 10478164980977407000588) (lf 981896882039767116) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4899528713) (lf 119852807749672) (lf 4899528713) (lf 4899528713)) (node (lf 139104396091627) (lf 7969822176946659196936) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391821) (lf 134153707094086) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000343173) (lf 918841536031588368) (lf 10000343173) (lf 10000343173)) (node (lf 3825541129) (lf 85764591550488) (lf 3825541129) (lf 3825541129)) (node (lf 51133264076821) (lf 918833286473154612) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130803) (lf 8117306064141126238228) (lf 16712130803) (lf 16712130803))) (node (node (lf 112709673787525) (lf 102265520603176) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987297813) (lf 963882476215304216) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733373595) (lf 1080976068271767616) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606910172) (lf 118758262374436) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85771907383428) (lf 927843788759089210) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 1080949679992766492) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 1135024762163740756) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 115460666966066) (lf 3490079) (lf 3490079))) (node (node (lf 270359) (lf 10939531348) (lf 270359) (lf 270359)) (node (lf 12175328513094859710474) (lf 981896874993221672) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 7584210991) (lf 129751499767816) (lf 7584210991) (lf 7584210991)) (node (lf 3490139) (lf 120960372670546) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355835527) (lf 107214061027352) (lf 13355835527) (lf 13355835527)) (node (lf 7315169293) (lf 5637472280) (lf 7315169293) (lf 7315169293)) (node (lf 135804250415303) (lf 9150666023434607001652) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554777) (lf 108861583835156) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9731956871) (lf 131952334995496) (lf 9731956871) (lf 9731956871)) (node (lf 1098977826827436180) (lf 1117010363385823256) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 51133398294605) (lf 138546787385408) (lf 51133398294605) (lf 51133398294605)) (node (lf 140754267586798) (lf 6789167522324991524902) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 48929945346069) (lf 112161125400640) (lf 48929945346069) (lf 48929945346069)) (node (lf 175930450911264) (lf 837768490630152232) (lf 175930450911264) (lf 175930450911264)) (node (lf 16577781959) (lf 5460866824533992112136) (lf 16577781959) (lf 16577781959)) (node (lf 3162419) (lf 8117477220718175928376) (lf 3162419) (lf 3162419))) (node (node (lf 4362346525) (lf 1135026965952036954) (lf 4362346525) (lf 4362346525)) (node (lf 5167996941) (lf 1135024762163740712) (lf 5167996941) (lf 5167996941)) (node (lf 7584211053) (lf 90169349013516) (lf 7584211053) (lf 7584211053)) (lf 3260777))) (node (node (node (lf 110510650499207) (lf 136352529055768) (lf 110510650499207) (lf 110510650499207)) (node (lf 1425552) (lf 1116991671687872536) (lf 1425552) (lf 1425552)) (node (lf 53332287348761) (lf 9150503894947532996662) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615675) (lf 8117513229723985657876) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956873) (lf 1116999921649516590) (lf 9731956873) (lf 9731956873)) (node (lf 828762948696850582) (lf 85768349745180) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 105181121517887267174711324) (lf 1080973869248577608) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3162371) (lf 111061815083046) (lf 3162371) (lf 3162371))) (node (node (lf 10537361555) (lf 138551552344128) (lf 10537361555) (lf 10537361555)) (node (lf 12027736550504451858438) (lf 100061195714600) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040960235) (lf 90169080578056) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 120959835799626) (lf 3408193) (lf 3408193))) (node (node (lf 1400995) (lf 79171279847440) (lf 1400995) (lf 1400995)) (node (lf 61028197556295) (lf 7527172397661583638574) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315731) (lf 8117396131735627300876) (lf 16846315731) (lf 16846315731)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p38795 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44162208437089a39f285dd1052176296418a8b78a1770cac85d51078d0e141435e5105953a319c18c8b9488530d9c2144e47886e1134723510389de435a880c1fb00824314293820ca1ff063406e81d6a1fb1bb487b84170f6e1ee440c880f0f8e1ec487e90928e6305e487b84170f6e1ee440c880f0e621ec40cd90fd837e115287dc1e121f31f4c0cd87378f121cda86bc1ed21ad43de0be868121eb105c25850f38d120d42878c48908ee2f6a877c491091211dc56d50ed8b9617242a247ff90021ffa875c1e109de1462874d0e921d6295c18b8a52a1d70cbc18e8b76a1d30cc418d832d1501439e873885d065e231a873c331065a219a872c8c721ae2372871c1df21ae2f4a870cd6d1aca06546d550df80b2437601f80829c3f0f741f48e1e9e171d7c3c54b859d1610e47ec4133807204cc392c72506e510a6301842895232e145484e499c9210e47854f8d9cda10e47c64429824210a2472c8e510fe01bc42850db8df241048618544a1b323944bd832b10fd435e37a851920960d7a257c17b082e12ba86ac3650b1e1512869c535003208a2639c04100b2020a5c2cc7306560c545c24c73974a0c646394a91952229a41898aaaa1a3045c21550cf8022006404150cda1864312865c03f027e432600a8082a18f0aa4012824903160d52862c0590451430e2b0855d0dbd0a460fc8290a1830d9c08b8428a17f1a241a94e3fa17e38ec2198e3ea17f112421c8ed2a0831be482050bd86ce10a285dca8306262a7285cc54904191c4e3f087c50e2542de01f8088a16b0c140ab8088a167034c13750b183de141c85650af8d120d52856c183036d42ae2c780a704a942a62eb85d30a89429e51980ad16453fc624c8d049c5f121423f84831a1d386e70d8ff107ba38ba7f8c3db1c3538761d383729c3738741f28e1a982f3fc485390a918220cbc60b50a9862a0c7461450a79fe229fc538831714e5429636c86d30ce908460fd82108f271f143c950a38a9618ba104c045041108460228210a1430f9c0ca902720761c963ca877b0e49373e36d86d30a92179a6e2cdc5086e373a84fc5310a661a5284ec5290a561a527fcc5631ff1426e097819aa1331b6c36c821f060e425e0ea827aa12b1b6c110827aa127122428c509181c6103a847c5bf01a609b2846c6e50cfa165427286a50bc2203440787eaa1171b9c844c1ed06bd421e2df85970bc14216374835ca1071bc428d420f83f60b541075081a0c61bdc36f507f84f6028407683d28ebf201c3af507d83f60b3c107c047041d41ee07181068e231c443c6507988ea11fc55e5077805e0dc283ac36300be03b41cc4f1183ee07e4788422783fa019413c8226a0e70bac7fc507188ea11fc56c506f87d23882836c18503020f42835c5b7004a05fc0eb50698efa1d5640c8754a0cf146c0cc90658f921cce40787328f3b1e743d050638d0a1a0c2a240cf8b0e176a065c0cb0016033a830c1fd044d417e04e83d29ff307f47fc505da0ba0f7c1ee8e24a0bb3eb41f48e169b6f36fc1ee8db6a0b71a1c28286bea0b305ec259501381da404a82bc09d07a941561f283e71c49414e78383e91bd1414671183e91f95413e0f68fdf209b146c825c7850f9f1f443e75049808a0832823c3131fbd411602190170049410e340817d06851a4634890418b921b7a81fc6930dbd40f63018121054906ee2f985450c8218c20dcc1b9039606ea81dc2b7089a042409a503986560c64634503780ee40d63a2871190121c42819c101010519de34486de8ce719dc36a8672a0631be435c502f807a0404064502d8f1e1f8e3fd87e2a05714bc29482528e0f1c1c3fb861ca053193c0ad8302a04f00e42268374a04b180434982a6a047193c0ad846ca04307840e485190e7220643e348038e5a1f4440141478d0e133a0a0c147001a0502046c09b0189022e0468009011540761b2901ca03f405c09e501d8b1e029c1e950118d220d42002c0050006404280dc09b04e2094a80cc13d0036405c08180c4a02f044c08881d6a02b1d7c40387f4a01f155c807900d8ae61d36806874ca027176420746c38bb2104a360c6c10da61b0a7f6c201059a3fb2808c5ef05211e7640c87e88f2f201c3ce47018e021e5a807c0050002155c10c500d900e1f6a3eec5730e0b1c143ee47998e0a1e62805c1fb059e0822804c1fb041108360fd820ca00f201c3a6500583f60842801c5570ae540063e6871f8fde1c7a2dbc15502b200922d9c5b70a5216ca7ffc15702a600927fec687030a133a7fdc0d301f13fe603282289fef0f0c2074ff5838a19fc1a286a50e1b1dbc40c880a8e1716fc37880d303d6146c3e387cd0e1a1c2c3db871f0fda12cc07b83e30bc13fce162811505493fc67f88ff306520c445404ff39fe231cc1878aaa9fe30c8c185832115213fbe245848908ea2b7a7f6c1150bf20a927f5c1cd03a206da7afc3e707be3d7a693cac71a5a11fc6934fe9830206141ea4f6187be0fa47b04fe79e6e3d341588f889fcb073c0e981b69fc7111c2198f6e9ba30e741d383a51b6535a66e88d689fc33d3479b82ad1d7537466e88ec5055a3cf26e8c2b105763a9a6b4ceab1e660ad47ab4d5f86420c8c43f414580860512019c42f087a39fa014cfe1006600a40168dd080673f846b480331abd3f860158031006e35827efc1ed06b9) (ReplayFast.packedGroup 6 0x481e35f92058db6179a901c12b0331480611c8ecca3ff1ee43e451fd8ef612ca8fdc35f033a1cd43c251f981aa03da8fbd1a706e547d63d787c70a3947ce05e906aa3e305fc0c08024a3df16642f051ed829605ca8f5c4b108621a7a8f4c5f72181479e0eb82f704f51cf638f873c8f3b1e7420251e58f721e8a8f1c7e90bc147860c190aea3bf44b40ba51cb8b7e034c3e387cd0eaa1c7c3f6908f239603da385c17d0d021c2a8eec6d50db21afa8edc6e9236547663d08404a09b1be482685a90d7d413626a904ca3af191c36f51d58776474e2e28404a3a31a341a991cf8bfa1b7a8e6c5c504d9472e12e85e0a39315cc3a2c7050e89471e3c287cf0a39471606980f6a3871b7413d51c189ea1b9c28d51bf82f219fc1a2503da07a0d4a8dec58504a10fae05583eaa3771ba48dcc35f236f1a948dac7f70efd46ce0f480b1232146c61218344a35f1ecc22b51ad80e203e238bc7050e2d46ae0f6904ca28b45142f051a98a3a44b40b9518f8de6463a8d3c74b0f294696800851ca3471d5438d51a18d020eec259519f86ba46768a18172a3373ffc18251998d26134a8cbc12b02dd455e0f080ad226a455c3e681c50e3e03da8cac47b06f2464e31e815108ad46461af915b01ed463e8b1918d8fe61782398c12b0c7a1cc28c5c7330e75462635291878e6e20526f6c25f1bd946160be8681068937be6f7825f1e5d460e0be84b2a3030164830517f8dce13c42cd917da1fa146a8bdc14d02e545e6374835ea2ef15241055175830a13428b9c5bd080945c62b18396a2df074c083516d82f613a48b5c67d096529fe61481ed18be1bcc53f851ca29f453c826515783c2455a828d051209945a61e380a8a2cf0f0c80951418cfe20342df82430fd21d543b7914104d93fd633f86a51fea202c3aa826ca2cb063c34984d0a1b304ac0cd4a7fa1b229fa397c16d0e5e1f028b1c1df22c31bcc1af515f8b9e179a8aec24304d9456e390878498a341342758c50a2b31bd41af5157a26a4556832819ca09b1bd4826835ea2a7038c898515182f206728a7c4ef18a1453604e80cca2971a1c268514986be1fce3c387f2a28f1bfc3c55145a27614728a1c72d0f0945060e28344a27f05ec33e90f4a27b146c89dc7cf0fe144e62e2826ea23b146487ec6a521d31fdc3e450e7818206ca86dc7930e7d43662458c50a19b1f543e350c78e121f1a850c09f014e103a849c05500ae075a843c0070e7d41fe0e487d8a0cf173420850558026020a828c4ed18a1411e2e685e6a083035407c503b8082402280dc4f50a3140663f685e08ef31de43e94ffb8242180c1534e1d83fa436a548c201218d208e02190188e63138c398470b89b21c2a410c63721f9207e0fe90cc903b0784833481b86ca41fa40cc1fd2239203e3769092901b1b948434809a0aa4142403c02f1c39200634290408ff7439c86c47efa1d22a423e8c03921411f1637a90468f7f00e481d478983fe406a10dc1e91ff508660fa821a842f07d410b420783ea08620f9c1f3040d0a4e0fc8292851f07e414747398f121ce23c3c7890f0d1de63c487788e5f1e2439741c98fa2072239ac7d10e691e9e3e887a68ef71f443df47218fa21c82396c7d10e591d2e3bd874a8e331dec38c47158ef61c523b1c77b0ec5001e3e280068f5b1f143d647ed8fde1fb23d2c7ef0f491d6e3f7875a8ea71fbc3a9476590021d923d9c8010f651fde407880c8f73203c3dc479f901e1e7a3b8c80f0ee11d4640787508fab20643ea470990321c223dbc8190f6d1ebe40c87ae8f4320643d0476f90321dba3b3c8190ecd1f9e3f387f68edb1f9c3b647c38ff61f0a2e3c8090b8d149640385248dff201c37f47a9900e1ea2368c81f0da1205e41186d08fcb206c36847d990421b423ebc81d0da11f5640b86d08b8f1f942e345258faa14923a0c7d90a491cfe3eb852483931cfc0e4473d8e7a072239cc74103911c2639c81c8800f1c2400347038e06001a37fc6ff000d44de1fe83d48067110c019511f83fe447a885c1ed221543160fe90c4a1ab07fc86a50b1818242c2868c36721a141ce2b19072841307ec104513583d6420a899c6f51fbd42560749094a0db0d94836505786ca415a812c2012049417e1b2905e9ffb14147fe500b808e402a105c1fb0415093e0ff824e84a707fc129425183fe09421ebc36507ad0f461b283d0879f0d941e74ff384023fca212c367084908a60fe8228844b07f4112422b83fa08aa12ac1ff04a90a9610082a4885b0d9c216442786ce109a111c1fd04450e5e1b183968553080415442a384020a8a153c201054d095e0ff825687330d8c1cc439586c60e521c8c36307210e4e1b1839287a70d941e943d586ca0f52215c367085544c62e68ff69fd30d947f4511586c64452869c549209142ae0ff90aa8a87150c869420f8a96083a81ec201207944be0b7912d8f961ca6400872887673fe41d942278ac6089a895c4bb03ad1cee39d81c8a25300e41b947b58fa21ed23b4c8010ed1405680a8290a24f060c0d851258c36448e1b991218f261fe2724c1090265391e7238e48a23f09cc04f8252a23b01748889060a237158433751198b3e16942a25117831a051a88ac0650ac60e62889c2010d121a0c154511181d20394012510f802214b4106510d8a6a0064830510b8dea1462884d0ed0bcd)) (q (ReplayFast.packedGroup 6 0x45c2524ca49149e292a9a8c6fb0ce919de37c8676a69f48542b852f5823642f28b7c1cb22dd0f8604883e125e9107e291841e8ec31eb43b0534d8df619b49a5c6dd0bcd4d2634384caa68f12ac68d53458b0a16c29a1c27124954d062ee85b0a67f160c1e9533d957a125c68e533b84a614c483053398b1e0f5299bc00b04a54cd6253932d0df61b7a999c509030a144a998c5090a264cbe0c284d2a65b129c321849ea6571bdc2534e51856a39421dfc0910af20efa994c25f1b7d4c9e1758228a64b155c10c53238aaa0e8c2b943bf87c60efa990c2eb05494c7e227865309454c7636c86d5263718ac35d5319814a029c1aa527b8c9e49ea98bc3910732016c1db531580360332989c0c10b654c468bc930f8e121df2986c1df23f54c2e08785f1083d4c2635b93078a8e18ca402c78710091d8e14987418ec61d02982c6ef06c14c0e25b83d0a603045c09f52ff8a524bf629c862ca5f7003400d80c8a5f3004c06452f78a5614e42da52d987e24b6297ac4ab07814bce03b87130ae14bc62aa8570a5df17dc85e52ed83e6469c1b852eb805e0dcc388807680f308fc01787950f1a1c543828079063a15ca974c5310b694b9e004820ca5cb151c31685390b594b8e29385310b614b8608a82a89007200c0b74c858626321296fc58320bd4ade2a386b70c592d7695b8b5c9c931134724462f8a7218ba96ec009002a050a8fbd1f703e5349e3a28570823f349c692811f157d349e2278d2708fa121456152d3856e4b4a8e4d1c903e51e6606d81c88e071e6438152d38bde4b4a96dc56300ca08aa96cc58320ad4b5e02d8088a5ab016c1cb52d38cae111430d52d18bee18b2967c1210c060aa2966cce1063a31c2965c54b04194b26128824f0a52002c10652c78bf20a8a962c1af02894b0e04d824ea5830e8c2aa805106fd4afe22c90c0a57b17c4087841ca577045c0a14c13982629d418a8c20a57317dc86852b7a56e0c4c18c8a72a56f294418a8b60a56b01042a59004a567016411152b18b7e1782944c48525114abe33f87d4a55b1d9c3be519183d246428e7c601239d4aae33f86a4a55339647b492a7857e3ab28e9c0db23a54a9626d867d0dce078491491c0a46b07ac06a92350a394a8e06081ef036d4a860c78693099d48ae373922aa53f037406f8024a53b456c1b0529b82f219fc1a152998c9a0c1a94bc6e709b6146a94ac4d907763eaa949c6f5252147e60f591f8a52307ac28e528f8c7a0544174528d848646fa945c4f503394a260a6863708a9462627e9188a50f13d45ec52859ffe009414b8302a50716f42f05045813607fc822528189d2138c6a4527583c205ec26e9155a2aa1462932c31d24c93fc618e814b0c720ba2717c485092234e256dce2f15d22ad42408ada9c5f38bc7f88d52a4d349a456b84871571341e93a8d06a4ff42ac0ff84d30146062412a853b004949d624a9274a4fb165c354527b82b611c28d4c1e72351293e26d8a4ea4f319f48be527783ce05ca683d2771a0e125c559527788fa11fc55c5275892611ec56f52738c6e1972932c14b24c93ede70d83df07d23eda08fc4971a4d046e08f811b03ad3ece7d983df1c5549c627884f309b22d1a577c59915dd49be93784f109ea2912937cac909e6293a936c1b7215a060412a526b892a122c680526989261224558526789e213cc2758b40a4cb1bb40f384972351498e374867d09ca46e2930c18303ad413607585cd2099497e0c18354a4bb01c48f6525b89da122c86b52598de2165c33e84db0d4946be0a8863d235e1e0260fc2530ba2307a92bc5d901da104230bd1210c2d45a60739168a44b0544912525584864612929c15d03ad49461a2924f06bd45660f682430d0205f48ac8345249f1dc43bf524d8136492e2c28252a49341a4136524783da4562922c6812305490e0c190bea4831df41b0509b82f6138c84d501989fa165437281e1238240648be51e38faa478a91fd1c12003400407b473d8e7a03da91ec03d018948ee23f814d218e147291cc5470c5d08660278218a46f01c40b9521f8cfa1a925a5d21f03352cd659a8b4b09fa34b259ac4f509e22cd291ac40524671e943e65231851a410a916c4ed03ce48b2917c15b08dd48b6245922b8a3248a687486a29feb090c7fa517d8dce45f2913c36706ca1332912c63d05cd488e1e4818d09a148860c481d6a30f461c0ce521f8e6a1dda8c4c1790cfe46240ce50198f9a1b3480c521d8086031290dc17b0961486638c8794a42f15cc90ac7050f192c4637c8b10a42706e47f281b7020e00fc03f91f0a423405c0a1520f807e424c012520d9f261134733520ba126020a8efd0e90a31317e06d82412399316e3948c298f020d8260fc58f081d2fde6d68ef9045e3b0a5b9c1e1091604ac8ef90ea9623173453fc5a90bcd28965128b73144a2c440f78a7f18be09f45fb920b215a06dc60f81810486093c7904a7f9852316c0f685dd22b21e143e78a7ea41730a462d84d52355481601f8142a29f14a429c8630a0a3152c1054b119622316c0f0914f185131466288da698c74024105800b20552dce0808da716e60824628c23d1d75310e3d987ca944b289462d81eb1852318c6288c42a09b0e142084c63851230a45128c6318b607ac37c904d0b524812631cc63185228940f4905118b548266bf82311b0d) (q (ReplayFast.packedGroup 6 0xa5485f947d83a20c1aa3dc14b05cd45460f09150a8f313442658189217951de8a1930aa8eb18dc22b54738de2147266cc4df19b151c63788514a8df0e9c6bf546d8252067a69dc47f1a7551ae01d8374a5e30144a0e92f0a8d3405c0ae5467868e075aa32c3810bb550b637a942ca8c704740eb4f619ec238041ee8df8a8c3063c0c3842aa8bf056c182545d807607ca98dc4952521461e0ef90848e6f046c21541a182f6461c90f419f833e06f40d041bf8e6e4a2a0bac6db0dae4c6a0b8c175037e05c2a2dc1c303355166a2080650bb24f5a6aacd5b15da11fc6aa54578dde467aa2ac3311551514e03082289707299c5d183151705467e0f2919ea8a33fec183544f80ae11c2a26c1e724f1512e5338bd509162f9aa24c5971985511e2cb859919e9511620b91f4a877140435c4d4ba8762bb46a5848b1ab5510e5558cdd09163342a20c06520c11c46388807ca8570184a15543f8b2e16645e3543d809e504a2b8c557040e1d342b852ad8dde0794956543ba8762b9c2448ad4a877125c2488d449b6b0e746da543980c611841cb4d13892a125c6895269a4d649a2a0fcbe7283e2e8aa1bc6e30c221972a1ac2532867002c0098088a0ff18e40a5907ea863016402b8306a85f1bb40f384970a39473600491cca85b12548d4542b85e208a2a14c1ed283d509e3b4928ea55b3fc4956835ca84b11740eb5423a25e1472a10c37908ad065e0b781c3032d507e37a91c7a38e44caa0ec71300ed506e34090cca833006c0625417823610b2a0ac2c50361504e0179412a04f436c813541380ee1c4483b54118f264df2a07c3e91bc14fe604d80c89f7718e43b393f89c633eec1ef8e30a81b0464152540b805e0e9ca04c04f040e1c3e3878076a80f00f4064540583de06c2a01cbc30b362fbaa00c039089a4ffe2f79124a7fb07bc28653fb80b60e52149c5ef02120a4a9a7d34f06e14eae08493aaa7f31ff432e53f78026094a9fac0a304a54fce097881ca3fb1ba48fe523b83ce48ea9f0c49527c113fe21984fea773135c9dc5375806a4dd293cc4db24f149f6372927ca5170784945522d8dce48b292ec1e324b9208623e8820a1df04749e4487583c221d26a9d0ef1aa540060f59000a7e3040491e51f588fa47d220fc037083d405615b9014a5031374940526b892e49aa8eac0db23a946860be91a0a27f138c89f44af89c612ba992c23726494fbe0ef9178a38307848e053ed81c6419a9f5c03b06e14fa60c18356a7cf003c00890eca42707bc90953e580b60eac85b522f8c9e48ba9f1c5f9058e18c2173c63905cd4f8603a831924ed4f7e36e86db0c0a43b29eec06307254f6e2c383d6a7b3140c21553d78ab60e529eac6dd02b211bc9e9c05f03ad2bae9e98d111a92123c57553d3a7a6340c2458abaa7a7121c24a8ad8a7a3050c0d953cf83de037c0eb4db1874e36c29e6c33504494f2e1ce8ec69ca3394415982bf1e8539467288e7a9b630e746d853c9a39e0a9a9d6c0e303ad4c2e0f2816e93e707f41b1856320c521d626e851890e721cc43a85448f87077c0f481e513e51eae23e93ac89ff0f6c255930b09fe1f0c3d553c783da07945744fef87ca0f747bf4b0996123fbc612812915453fbe097812b14e52c265208b09025a2c6a6a9cfef15d23fbc23c8d52a78b17442a2500181a6400489a51fb83c21bd48fd504f8dea413a9e1c5970dca17829e0c0a5097e0f529dfc09b04a94ef637b866ca3fb139433e921f24c6204c0de91fca77707bc060907aa77311d487b91ff0a2d4ede0f0819aa76b07ac94b53b383c206729d8c1df22a14ebe18b831515d14eb63769272a75717bc14851f58dda079c8fa9288a7530e7489451b9a3722cf2969c53104a1107e15c81f287c312ac20f83e0a02b04242f7901525a54d862a59360a74f0ec424f53a58a964e7a9d1ca6514c211d452f53a19a4e07ca9cfc04104194e7616892b4a73700f40808086a73308f40f95397802a08a2099c03906e61e2c3af810905223fc409953958f1e1f8c2ce5393858a2b82387d0070e1d47de01d91f6a68f026c12947898b0a1e223cdc7150f35315621983db268d29ee53d8c5514f929ee23e849714f540ce02c803d20654e462c883f4a71f0c849c6cc5b02dd4e2e02292caa713011c10653878036002c09f538589ea350239bc737102d485690a8370a707011c8045381821e0a4a9b2d3650f194dfe01f90c902854df61d39076840f155c0278237040d0b5616a86ba80f30e9c03c537b8c721f529bcc58504a94dde02390b8a61317e41669308a6eb0f7c1d28370a6e707b437a83612096442a9b8c0d503d646968d280f8a6df152483e536d807e4dae02c8088a6d3045415353678b0a16ba89dd13b0bc14c2e255930aa6cb1c142b753638bf2045416682a6a6c30b44105535f97360c545bf4e2f892e38ba3c8c14d03ce11fc373912f0a311c1e3838790a5d3149c974535d84ca03c413f535b814e163c1eb52498bf20a9a8e6c0130189036606b80d90dfd2b968da86a095c304540a14a499492473457084f515c9473626e84e915d53f7e06d91cc8fcf1bd47ef80db0b8a49223efc7e70fbd31562428c54a6b3045c2135357808242e29aac583079d4d4e02d8392a3732d0426d8b3a8feb1a4c0c78354800b1fd43fc875f0f2600141b951718dd219f48dc4a4f80ca) (ReplayFast.packedGroup 6 0x4512acac2431fbd564e36e855b2976341a9d7c1ed03ca2ad243cc1e510f1322e9d78c8b065e2a32ac8c1e503be290a498c76b126139fe21b8e7ea76f05ec26e93b6ab1f04fc17052698db61b5c16886bc891b49a46878ab515a6123457455838de60d82aa7d583154d1daeaa7832f0ed5563622692eaab1707940b65589822a04faac3d4e72b0a08049e25585853a539aac1c489154556063789144aaff0304283916f254555f60f686f50a3a412c923557b87e6041aabcc1651cad55de36b86dd2aeb189c3374d3d9a7a11fc56b55738aae4722338c6270ce155c61218f12aadf0ec41db943709412b3e5678ad2aadb02e405f8ffea9cf43cca7390beaad707340ea8106aad31bcc2f05567a8ca405c16f556586c60ebaa9bd53903ca077c5255465aa960aa28dfc62321511de68e08779237d322e9d78c8a9abf11cc6af4931926221fa7aec3df1eb950de2ad9464a457162412b9537013e075a7dbc60f091213b49154e1b9c360f9c7db4805900a50da987c14b261d558e7fd927aa1b313ec86c501b8dc6125c80d5495a92a46faab0c62305bd357e6af8adaa99b137ca664a0583ca076c502555f8afe16b258ec4db1639557672b8f3305663aaaaadc1ed0a3955663fb869eaaaf552c0125555824210aa0cbc1db0252065aaa9cdd112b5343e9348d0f0932124467e5551853218129c0c5ef2701528e36d86dd29454ece0bc93b2aa9f1dac18b8862aa9b2b6c7b2493192f60c5449851df89ea477aa0ac183282a0d4aaa5c11928c554de0519536aa93129c7b245db86c6176aaa3cebb1e6e0ad47c44d559c1a0f7c7be447d9aaa551c23e8ae6aa8f125c2428d5088fb11f456e554588b20ec2aa1c55b073155061c084a0aa7f17e415245db86ca176ca9ec0e3081954ee26e8cda80cf037c03352cd951e0c5c5544c8d991a4b32a9cc1ed03c2079c5204fa39b920e7c7d155378b12095aa9ac4dd09de33eaa99c3a71b7554c69178adaaa5f006c1534d078ab60e4256dcd0715b552be1ee94129abf52e4a574861aa5e357c512832f10c154be483897b0652219a58fcaa703b62c7a4e8c9d12a5e54c423e898693a327444f25531892654ba7d4cfa91f7a31547e249d193a211ec4ca552f939a12044c645db8a6a176aa96c58707a5428e2fc90a2aa57026404b81d6aa53017c1ca55278b12094aa92c4f31779548e5f4847b17b9548605181d6aa3f068c0664acf88fa2b3aa8ec295217e0744181551b882a4a82935c00900260332687d26b1a8e123c687551982b652dc18354e58b92094412980a329c9545e02180cd003604faa8ac49709223332a89c32f092e13cc9b9551189ca487a916c67f2459543e197945aa9e753cc39354958e1a4aaaa0dc48b09de5252945d41b10e9408626e817b2041419627a9065251554362c48250a8b704ac271945a9f5b0eec7d6550b80ae0572a60c491298154262cb85991889541e579812b16d1465e0ed9196aa0b188c3fec6db0dae1aec1f986bc8ed7219c18e891a8e5b0b9c3b587670f9e1cb43fe880f02de112c32e55038dba056ca80927b06c642a40fe8201060d54062e985d70dba0d9ca5b90a903fa0c1aa7fd317075953f614c94e8a9f7085494754f988421812a7bc7f50a1553d62769372a9a71b8c30794d2a9e705ec38454f18252516aa66d1a10d025332a2dc1db28b60d72401c1e50dde1b6c36b88030c0e1aeaa77c12b03ca13ec842945b8f021e14394873528b5200e0a58639100553b61908a24a9d716a41fa54e986060c040ab9060a7eb4fd41a954e78316094aa6bc6e7025213d4a6b54e3a9c60c1aa72c5c90db60d4c1aa8201053a094c00f90ec8bb714ec2ed54e383a20d5aa70c57f0b5d537e0c194dd852a0d4aa6dc1fd04020c02a6cc589268d535e0ed85190f961f24394873328b7516c0b754d58db61b5c35d54d3a55e19fca68c80b0d45533e89f867d299b1ee43f24b4ba53605e45a554cb8afe16c29e2c5d5278953260b18e38a98f1b8c307865ca25b13bc0958517225a05b2740c42f1d015316008801f0199530e80b813ea71b0c849c65225a44a1e029c6c1e5271953060968613100552fe16886baa71b04a49c654bd808604faa5dc46d08d205641ca54b986ce0d8c23454b784020d9c3018544a96b002400994b3834e0332a58c2990605489631e81510db61b743d98769244949ce24581e7025644bc87551f5891605348fa92730876508aa57c5b708dd489622a9225082a0a2c30254ab8dce52aa9d8c0b3276152b633f860f0d4552ae2788514a953085472353b3a766145a87cc48703c213bc87c548788de521c23454a7813e094aa52d0bd09a53e6e1ce8f9aa3cb46848f291d4a947134c0e88470a7c3052c9f054a183ce052ca4a549f8c2a289239dc7710e750d0633f8340a3bf477c955546d816651b2a4ec32f16c1526e37391a8a9330e747ac5497882e3f0a8bac50522e9200e401865ca1f343e428b40ef803600540775495a25e145aa49c295205152460ad8306a91f4604a2083b0815f13cc0578e22a91b054422a50fba1f6146aa45c1e703c6285a832d0650a313aa67288ed11c720adc75453b3a0ca4eca3cdc05125821e6c03b4d5b8dce13b428c4d139a26343424c8d5a991b0cbc18a8c8ca91313d49b9548782aa10aaa42c01b03024f42a41c295217d52060e1881ca8ff)))) (q (q (ReplayFast.packedGroup 6 0x13541d89543002a012c004813e80970b7c214804b1ae24824871404b873615fc1d8954300960054154852b0b620f649049412a0d708dc6ed4e99846e3a62014c281019e5704ab580f10dba038408381ef06760c1c1628028912b0d8c1d840298db61b5c35e84d500520e6c15583b108e6128422c92092bb648248a4474b8e960cea067c895019e41ac07e8103237d4c3e52d8bc5065e2e5a8dfc6dd0b9e17342e583b7291e0ec41b194d50c56189cae59049002e0804aa1845908c252d40eb83072b7a05dc3f7885b118a233c45a88bb11b6079489980db261d43960278e469cbb397421b8e5aa0d7178c0674f01a1ca23740f688c69c8b00bc9ff4db785c2562416c47fd85c21d2e17582de819f033c1db8894819f225406780bf0182516ca0590492bc214043a5828107620d8c31386230bb246fc00b80210402550c09f842b2b891d2e3fe80cfabb2578406781a703de502c3138623112a0ec43a58db70a7a55ba6dbc4a106c602dc05e81ef071203f4835474b86c6176407090a903ae005c2309542819f502ca2d95e12bb25664a6291bf0c464f1493590492b8222541cd82ab01e21b6c1d8855b2a86033c22c850b2a2e134c04c80cd004e39146bd8db727d61e543a5920903e5391672292091d2a3b3c764804f295d39169048d0d03e61d243c983731c8a10e478055e1a8b6569aaefd0a9050157762ae9060abb735c487155d9a8b65352aeac55d04f24182ae2d4b505ad56c62ab8231239156460179124a817516c0ba5087846e502a76fc44d08723dba04ac05303ea02548434d759dde096c76f4d71ab2235c421b8d74ab23113421c8dc6ab1b10e476a50e395fa438c5cd555388e21282a82c3050fdd4c560069314a8b72254ae0839b01e2434c155945aa293541471b8e9122923b12a82c1f3206e1d2402787931c8e0dcaa2dd2091b4e3aecad88ef0a293013cac64d0d845e56c2658cab5209e2a724c4d581131232ba4c5cd0d285232c24c4c6f32b224524ab4495985b20c1c19d48c9827e0b7a44ac98b1192030444a8958912f12347b248958db61b5c35d86bf0c4e1404a828db1094e541436d86d70d76189c24688952ba61fec4ca955310d2261444b945b131154162e6836327ae005cae954bb9a0a11e455a4959abaa4f5446480c11316040c07e86db0dae1b7435d86bf02ea541431385010e6e0a042eb84a72b8a52ec4ac55d5a7aa262caea55d78c4e129aaeacdb106c64f5c00b95ada37e0a029eac5d905012326ad6827d13164f5446455cb8c56572a464c6db0dae1aec0ba8623209223249048e1d8db61b748868e1c9193232446595d38db61b5c35d81752b97188c87653d5ab5a17342e586db1316040c36b86bb0d7e188cae593d51b61574646988db11c61224ae7c8d311b623148818882ab5b1b74ae589832b59570e658904f1a193c0e6dd8ecb045e3c0aa91d5230902124c5ed55b7976e43c45d655ad850209e42ec95cb13161b6c36b85b9091a570ca6a905b017a1afc0ba86232b5a083426a8dd1241256daadecd872b7957365f390d71745572e4c595c9894e189ca6a55c7847e08dc77555c3a98a56648df55bf99520cac5574d87ab7e361c6bf55bf846608e474a55bd9dd63ab41178d9cab6f2ea45da85992b79545677582371b39516e377945aa96b1b749f1833b24f6056c11383069b0f08b46c34fc5874e36724e8ceed046e367a4c9c99309261254534499394ca12645f4498f976e2ed45d98a590dda54524c5c6dd2b7e263c4c1c627277925664ac89d12152264c4c58489130525664ac9553131a26148818896931f178ca5a85ab2b6e040c06095bf2b8a36c413c83f3017e434c07e94c3091a263ca828fc521520d9cae18984ab8b17641b193d7002e541485455c39c7e08f41188d889f8b3f145d68bb309de2be24c7c8c9132615a44c755bfa96a129c31387fc92b342a444ac98b130625648818894a96b52d42f195c121a64822a5ac5e30afe16c431586d70db61af436e85e30afe16c431581030a4e5704a5a93bd0a5616442dc95b70bb24f546d895bf2b272edc5d6848917654f561c893d72b2656b425d93d4ab8309e414054b58bc615fc2d8862b0a4e434c2c8810301fa0a042ec92090db61b5c35e84730b721354a5a8db12b7956feade8ba9175a13ac5d955bd972a2ed4ab487f10f9e442c5d954b5a8724f5ca5a81d6a95331dc67494a917fd4826adc9208ab7708dc11e8e8cab7308dc11e8e94ab6f178c14055b5874e364aad9c3a71b4d358e6b1825b1ac12a1e18b8a86ab0b097c750c25d1d41379612d8de484a3162412895850a8937be12d8deeab63013c81b55af8dae1b743385037805a40dc0f94711a0ee00bc38855578402555aad6d3d72b26005421555ab8072113489255a9858e1aea6c7c6032aa90b5636d86d705a935e66c7825b1af15686028804f1df954de18b904ea37f1b6c36b86bb02ea46faa51c62b0a99509636e849f0a165684a1294a2963f54dc58f55a78db61b5c35f5233a466474aad2c4dd1a35568e0bc930cab43074424f850b097611c2635c31d18d5565ead08d2caa9f1bc4acb55398de254560f39144a887510ca8a954e963f54e458f55a19586124468e4e119c223c9c12c8ec2ab3f2cbc2458a44a257408c0ad912aab3b056c895927aab37046c2135599801e007406655978b32) (q (ReplayFast.packedGroup 6 0x1b740678959130615fc014912b0b5632c42ec85db2b0e5434a1254bf801e005c0445459a82a1cc475f542582024d5c246945a9963256489586dd019e260c01493d5067648bc56d85ab0b220c242dc942509aa32c2a12c6dd13060cec36d86d70d7a188c16394310112003c00895dea7ab016c9eb512ba99618ac36e80cf12b2260c2c880290db61b5c35e84d527aa149c18485b927f61234658cf9b19612566014935712b134ee8828443085e3a0a638cc711a89256669d95c1019e1b744c1833b05021adc07085d90bae1b744c18029020a0eb498b902302b644ac4ac82992aa9505677a82311d7d34eeae0802900fe033c36b86db0dba1af4313833b1a76056c14085d927cf550c1d65319999a2c6c26e8cca8e6f42ac1fb40cf819e575c01493570e6e0a02976cef1244b08c475d498b807e530a39bc0cf0052175c2ec93fb0db61b5c35e84d508e6164418485b90e6e141c2538335103e2c7c658922513151cde01480cf2866176499f86db0dae1af42eb93fb01c20b542bf86dd0b6214ac296852f020a5094a0a8505094e127c39b833508e25194ab381d1241e0b7a912d3cb04623bc2871c17322860d62204c55b08124fea780c0592bb9390636d86dd08e207442674e3b87b6385a715c4e709e6350270ec45d0e6e13140eb4e0b9ac6378c6f6cebd086e3b126f1c2591e41358e70584371c2522ee36d955726325192398c03b25d918666f18f8c819f00a403f86dd0c32189c19d95e9019e577230cc02926ae041407f83ab010201fc16a95c1229222ec16286190a0e5014a6581810a5a555a30cc8bb2a960b1426a839b08e6164418482ab0b722c7c6b1833b0ca6126c0ae81d70c32062cace95568c3310a426a857f0d2e51942f4852b0b620f6428086190e611fe63fc958d1c811fe621b844d1c7518664c48ded0c321fe43c9836c9bdb26246f1c437089a3992398cb1f2b861cc49b98359170248945ed4d63866a0a64a5f49899df608c476248bb8dba0b7c80b8ded2986126c19a81a524a5200e21b8ebc85ab040401440cf8c56188ca8184a080530b5406780292ad6262436e89830bc6173c2e5880311760c143f78d6303f6443cae94d63ab7a264e7b288e39326564a45dc6dd130651642ae922f2a3a53a456d950d2836216e6f18e2a90070edc16ac2d50052178cae442d58052033c2f186dd22de55ac23985cf0b962624abb8d63280a4f3ca6a95e3024a0b5416695dd2b9656f4a7488e310b6231445d87ef1005358e01480cf131255ac36d85e308e6173c36b8d630aba05d435d86bf0c4613549f38f01041a56f26b1c6dd0bc6173ca58830502ea3872574c32d15d1262601485e30db61b5cae2898906751cc65bb90e314ae2e245ce8731173d2fde6b18bf6ab8b033c01485cf0bc655acae281fd221a574aae2c3352b893c0678095cf2ba5570e57f937315ed2dfe18b8b7eab5b077c3f953af85860c1a89dc12b1cc53a66378913b28e1362e6c5823d1d3132c665895c32b5a32bc9d787f2ab5b079c89e4d3bab5a0cea2aec55d044931c66388ad515bb11d456e4c71891634ea554cc7106322aa2af5c14b029a3222aced59d12ea1fcc4f1559da6e656044bc513d8de244f42f054bf86761b746f694bf09425674aaa55e9858e37b2af3cb95176e0c5c5bc55e5972a2edc1978a58abc70d9c1b195532ac91fce3f99582abc311e45ed55d19aa6297c5eb849717a552fe19d8f1ba4f612826f6c33b29221282014c029297e41ac0678de51bda41ac78d4defa1ae2fa26f6d5d10c4e1b6c36b80290d7537966f2825b1bd937967508de09ac7358c6f28def2b75576e5ca904f176557661d18051206d574606795c12ad600a4ae2c6db0dae1b7419d86bb2b5b0b1c18355a986560c4c86b8a8c96f7296c5cb831516f554165e28b97062e2deaa62c23f046a3632a5fc1fb221e56b2a0dc6db0dae0b2c35d506b84ea0a0278dc0cf0052570478d8e019c023aca78dc6dd019e55dca624e019c02096478d4de584be3792797c6db0dae52fa6bbc6db0dae35da751c1e10256506a6f7c25d20d535de2c4950d2b52539a6b1cd771ac537961178de49bc737bc751825d1bc535de12e825f1aed38ae7978e2b04b23b624c4c6270d7500a6a8286dd005226244c180cf2b82531444b55058dba26244c19504aadf0e94a9955058052164406785b90dba55acae0833b060e0b0c90495b32b26263aa62d56b2a0952d63f99160a83f07b4a0f54af97da2e8c1978a66a91f2e840ef8afea83f078457b4989805226248dfd577094d2626ad9828101c2033c08381ef061211cc01485911311262e8df941e931307642dc898913151fce3f99568805300a41db545b9c1a3afc12c8f22a8170f7c75c5117a22e4cfa6e3c4470866371a8dfd1bf2b022bfa8dfd581231e2e826c5cd8b0462360a014c57f019e45bc014862b0c46189c35b85b1112a4a8c8df52699e3e096470251bf819e5704ab586dd050242a40fd82012ba20c1c19d95bc8053033cae0956b01e21b7401483050502099436b86dd0cde1fbc6cc90871dd11c3e027870ea2931b6c36b86bc8053033cae0956b0afe1b7401481fb2172443c2a482c324d200342d883070a021b6c36e828121521814213804b89360cea014c0cf2b8245bc23980f10db61b5c014833509360a042ec80e104ea041c1aa81ef0d7a) (ReplayFast.packedGroup 6 0x38c20855fd84e20b52afdc5810b06132aafcc5830a8957de2f186deabeb0b2457055f380824b5aaf8c5cd2bdf1bec2f355ed8df6190c33655e9802a04faaf3c0f10bba0a22af1c04100b60eac04455df8016020aae7c09d00860322ae5c4590849572669e813eab8b025c04e840eab8708ec20f55c180820222148c5f1052108662bc83c080f3155c027878b00f2401c10c4c43a8e6310c22b50a18b9a428492555b78c3e18949e255af8c8a1b7a99cc0a72671563e032958eab3b190c3375593801e00740644d7d874e35f2ac7c563072935f61ce8d7c88df192c237558da39e0a8aac3caf900de290a54bcb8b00de2a5a48ad587139227c43098914ab0f527c4e386111215527e307949e8bf717fc2fd86deaaef191c36f85ff08e13b4e21b8ed28e1b1c341a24a33955e28cc0378ba8aacf17d42f986de833b0774056819caaaf19f4270869eaaab04e409d9110a273036c89c50b38b8a0854859552d8f0a1f3c94851c78de607b48e355238c8218fc2a2525d83d20c5462d925caa331b3435051438656450aa82c585277d540e37d91190c7e187c337529d83d24a7407c514380de49dc8a19132aa03053431b86ef06c21e0439487b30ffe4c2c944843b0cb951d60a6848528e948de0f19236a9fb450cac154e58d0e1a0c36c849b277a1894a43838720c552c63789290a0af0e0492b4541865e44ca03ec6f90b9a29fc071905727da01f402d85410b9a103c37c85e70b3e3fa485b9404a8f700741ea5057820201f62a080e30b9a103c9f681ef020e4eec03e85cd28f501f62af94b11fd2415c0eb807d1ff952c637c85830bcd15062e686f90a82179aa3dc6f910021b7c3439056a8bf187c9de45418df217342d2859f0b524fb41c18381209a0d8c071840f0a82151483181ef0dbe3fa42fd864903ae3ff40ae801b07a915062e693ed0b52038c207859f070200741ea8ffd0a82008485e4263840a098aa28c6f90bcd01f62328063072d01ee321846e800301f4000807aa89f04ec06181b8a883160c1eb54258722341ca0dc55f0dbd4f9e2b38b70a7b707f413d5399a15609ea8e1d1c3060d017e02f8392a61f07a41af52fd8a8e4bf42d752518bee1092240c637090250828e9c5bd026146fe29385310b5d4636043805500b610428bac25504f5453602d8086a257077405681a0a14716042d747a78db61b4c2f3475d82b648bc81182d528a11d5e12186f30b7e1d5c13681c1038a49423abc7570eaa1dc43be8345037a458209bcfdf23a61e9c3ae41318de646341ad4003826e000c098506ba6665014289502d86560c4c546482189ae2082502c1e314093cbe16590a29d3b1924a584cc1863a51ea63fc02d2731263e34391748ec7193ca2f42d58ac651020bac1f90ec5033e02d944e805300a40ba82d5131e033ca1983fd07f2140463d93da819f00a40ba943305aa033c74e95af131e31eca96905d1aa6225a63dc5d90b9a0a02634d50518f631a46604c7b86260cb463f4c69863631a2633d5e718f60c6c1968c66931f3a740678175005204042f1828120d657044c74dfdaa4656da4c7c5d90bae4fecabb93570b2216e436e8dfd0fde517c56d8f9b1176263a6fed3571bf93bbe75782311dd937f6abb848d1bf931ee63d831319653a760ba80cf237d35de35b82e0917708ec11a8e9684a30cac1968ad682eb00a4067957702ea1fbc6bb807f0dba0944a0d95d50601094606780292aee05d43f787fb117635dc03f86dd29460944a2f90292046056caee82992a01094636e94db075a528c2ad93170bb253f49e241759aee00a404081751aee033c16a8deb005222ec03f82ab2baa3bbc1d694a306c6156c74e81ff04ea0942777c39b1d663bbc1188730917735dc01480cf2aee01fc36e95d511761fbc3fd94db06020a64a0d94a31e5e43b41404f61a0ba354e9878f611aa633027b0c32d06622a7a775ceeb04623ab245dcd770052020445d817582ea083274ecdfb1c83097478b4deb9ece0fa46fd48bb805201fc08081052baa03fc6bb80cf2aee020436e8e410c4637ac1fe83f90a0e1284a61836528be22ec16b4deb9c8235dc01494a30202033c1cd8deb225538066f28e009bd73a747b085cf29ca17746f54e9d8b9a0d94a96801d2b9537ae34b8e01205a1e3c3f1859d0af637ac12f8e9ca05b0dc49f580351bb939066bb94d49c3b1674816836c9aef178c01493570afe033cabb807f1aee18ac31186b70b623874ae0810101fe041414085d70bb245342ec8029010201fc06783ad07ee0d8c45d90a905ae00744c593db030a4a8a70ec029019e55dc31586230756128408080ff020a0a041fb85d906ca38748548e41003a4f6a6bbc02926ae15fc04080cf0db61b5c6bb82d90d7a0b8408a93e70b62141cac753e7819e0b8416c81150052020403f86db0dba149c295852d2b820a041d685d91522517c98b514d8dba176c9f34f2f8dba1fbc3fd94db06020a648544dfd9d5e37f412c8f189c5f37ec78b82591d5935de0149357019e1b6c36b86dd01fe0414ae0906b05b21af417084a11316517c28391e128ca14aca654d5386562b1a69ec00d002a0222567cd53159e34f46a34acf9c5e2b3a067d14d019e173c6bb8f2f196200a28a6c5e3019d0fbe1f7914c819f00a40678f2f020244ae8358958996304044accde51f0d176ea8c9022819f))) (q (ReplayFast.packedGroup 6 0xfdc8d1527986c60d942dc85bd082626a28d1c99b09b202c47114fbb83da49e270dc28d042206144de8183128a25ac1b2915911ea09f41fb852d0a760d9470d899a851b08440c289bd03a627044b5828d108a03044cd84d91f090a3637a80ab051a46427cac5cd08153dfe8fc91a31fbd0a361b1836501a60354146421184222702485d0bf0d120b3435e42118422242c43881e71f2a5bac7bf8945290642fc491896b2dce5ba437a8fbaadd31a24296853b0d821af437c89c50b62588c85888449f77181c31389c71f765ba27bfc96b244e26f443896eb2dde3dfc26c899b254621148a188d49eff1bd491389bd0d0205f4108890b10e25bac7ca81e72dde3dfc28c87c70fa61edc384878723065bb4014930f10895bae24b847f2dd6271c32189b8addf0d8c1b3814b029a1b0ab76c36306ca034420989a901aa0eec42280c113355bae239847f297226e27cacf9512d55ba614582951982248a7cad227137a272426d8f95244e26f426d867d1efe07b400f801106ca03249c891ba9f2b27247bf852d0a7603044cd85b50b363e52b73c32b11a95b9614a96249eff270491389bd06ca5b944e484db1c1e3dfc1ef83f713355b960db89c112d61bd40f788450422242c0dc88711fd6489c4de836306ce5b9498787850f9e5b9c4e386f70d7a1b6423889b908fe4a42b73c7850f9e1bd424b9290adcb0d941b3862705a6271c24b832f26e63d3c2558f4a8d87248c93d89b8851b26a436188f48423008c00882ab2dce2704155852d051a272491389bd09b60844760820511a90a361559227137a14fc01196e512460a949218945051a21c4187896b138244cc9279042adcb0aacb7256e7828606e2b72c96b06c60d9c93d89b9004600444388143036a23540a681ef108a2704b71c47f228539867308e690956399288dc6450602446ca74417f82fe04e40da56e18bfe1092b6fc49b2bd95b762ca913cad8f5b1c5e056db89f62ccab6cc331065a2ab2b6bc1b903215b5619a9492ada7151c2d856d18d0e10aab67c6df098659aab66c6b50d5e1b7ab65c3ed081d5b263148672ad8f2beca448bc6ad8b0a5419e56c38abe193c96a4e1b8b62386ab60c17909e602cc8aa56bf89b213cc2758b3aa2fb13d40f0917cad7b1bdc24f8674ad77157c32192d4ad7313c42758bd8ad6f17349ea56b586420c3c5bb56b38afe160436f56b1892e052c18e9276ad5f13b45e356ad86522d822edc3870c9e176ab55cbd117922ef494a8bd2ad431224b5056a985a60cf2b53c6d30c095a967c283e71c115a8e37b8674ad43297c24b8bd6ad3f18a42a6462f8a5218bab4ec1850d295a6ea488121204535462458d50ad330554b4156978bee10aab4ac6dd0dae19d2b49c61f0c4a151276dc6591db55a469068e6d88861104736568f81ca02940eb568d9782296c24b8bc4ad17190c3278338ad1316341a956878abe190c1cc5123a2461872b42c645060d5a0e321846ca5bf0fc496f56818cae3ad2b3fc6fb2bda411c1cc567d8b9a550ab3dc0e32c0159e623f851cacef078426e851aaceb38246f18eba80071c9400154918c9e524290bc3a7242e4df2b39c3812bfd59c616882cb2051589eb139114acdf194c2b7566d8b1612f41ea458f814e163c129566b8bf610aa79ece6d05663cf2b34c44d1f2d546ea8d8454a2b7456c07a41a189d20682ab1d5632051599e29485390c65599637a9638acc714e421547bda39e0aa23d2c0b3261910161dd868102fa4684b2887bd03821e94202566184ee4182233c4670731597e2a385850286006c089811504aa0d4c85f868d0c6555a62cc9568acbb07bc0da40fb991a2bb207ac0f5038203eab2dc14b0e7159660e88352acaf1ba40bd84e92619595626c83bb2ca1594e3248305060e0a6419e56518a3647fc259564f8a4e14cc31953f7844a088c29893f6ac9b081475d564b830a263c282905b036a06dcae7c3f12b9d592630386bcac8f141c360424f849e027e04f9520ac8b125428e51cb8de2472ca5856438972109272ecedf1cb952a6a548ba8ac83363c93d563f858a0cf2b1ec96112be0092436c86d10d60092b1dc417251158e60b88c5b83ca316ab1bcfef1f0d58d61ec962920b90a460878290ac67160c1ea5469a8d2075ab18c53d0a5e16d27aecf5d1bf5486690c80b4ac5f0fdca2083fcac5b52e423681d7022e4a7ab15c3e91d9d5156196945499c32bb41958ce0a3fb0eec8fe4af186562bc2b14c53b0a5a16b29edc1ff27b5589e8118ff8a8c7054ca3196258c8a0c0aaefc29705fd3f4e8f881b09d0f405c9024e819d023a1c21c8fd29d03110c74049ff83ca07a44ff552d892e1bb4a965519965e348c27a8d1c9e8b004caef4e558dd2165ca8c81309ca73d1472a84371ca53d1622684391e89588ea58904b2b05588627090f6a437138c90d46c78d8e1b1420b845509621ec63dc87b0a9e753cc0b7561f8bae1b7a8aac1e122a906260c68188ac3b1be434386beac3740a46c79022a60b1a8c8da9304ac33151c2d65617870657e2b0ac7ff298d584e0c7869306a558461d884a6ac1f07340d8438d8baa0e3420855f986ca151cafc418983120092b06c1ef20f546de8db835ca8f751ec2a2560b8816103436e81d508e158260e984d2ac0f1a1c269560581820fda8ccc18f2331580e345868f0a8958062e6840eabff) (q (ReplayFast.packedGroup 6 0x304218c59b12c10da64b58975073e224c3f896e712e2136c7ed86e7211a0da43ec87d50f9e1dec405851b0a2a1a7c0de843109610da64ba839f11261fc4b73897109b61fac4bc86e7211a18d48638fad12f614543e387c90f6e1fdc34f86070c2a0da4483895b22365b7c4b647f18fe23f6c3f5897912ea1b9c1cf8893211a0d8c1b384d50a0625c44b5912d2dee1a7c4bd86070c2a241c89f87cb0f8e1ca43db87d5223625b493d96df123644ac433511b8df602bc31e9621123624e419a8295223544fe26a908d12ea1b9c896869f12d6110428a512d92d613547ed89750dce4234409880b0f9e1f5428a86351f5b11cc23a94b912d91fc64ba89610fd625e41cf88930fe25b9c4b883652dda4a544b247f18d2e1fc425485088fe31fc44b84e6f8b6a41723f8c0af11da0e7c449836506ce4cbc36d8363081625942e29199127202bc4ba896109e21b9c7fa88ec8fd725d434b80af11da0d8c1b283670bba44b426a8e6f2a7a25943f589612c523eb44b89199228224e23f5c975225a135405788ed0b7e1b9c1cf8893211a140c4b8896b0bc244f474c87f10fd606f43bd87f723d544b62ee8975073e224c34b96e712e2136c73783651f965814b144e6f815e23b42df970b1071205e1b283f4873f423405788ed073e25ec86386e31fb6205c3f287712519205e9a0908d06ce0d9449c919912e205ec1cf897b0dc6431c7ed88171cde1ce487c896d299e25aa87cc36306ce49ec48d814b10cd42361b283670cfe4e6a7edc0af11da0d8c1b285b90b8a102c4b24e6f815e23b41b1836501a6036c8468838873f25d427a81e10dce0d941b3896b073e466449c81791cde25b423a85190f921ccc7ed4e6f86ce0d948cc893902f2190ca5c8867093604ac87c895a873f25ac4ba84f503c2064c34b802300220d8c1b389710a1a44fc4b6927b0c86246ca5c8867027e052c239849b025639bc4ad839f225944fe27a81e10dce11d489f91ff0a315bb61b183651f294236a9e8964815f42344bf80af12f214b429d85af0b2e3e1a9a0c1db10cd02be13e80aea11b02bcb8a908d12e24d242809340a11b5bb4846889312ea13740f08fa312ca02bcb8893412e2b09f44bc5341adda14b429d9340ae2316442d489790b7a44f2b76c0af06c609f4b8889792dda231ab89c49f265a11c2846c0af04fa02bcb89897f12f23e8c4b2852d0a7616bc1b28367211a46644b8971512c2165c1b28faca11b25fc4bc86e50b7a24e4b8b8961278642343f589710fee5b9c26a8846ae2f14ec29685af2e2b0d9406083f8ae2702bc1b2898f12e23e8c4b2827d12f25c4c1fd89610b323eb2b89c52d0a760d942d880c10a0e0fdab88c36502020fe482e896087f70d94060850707f55c3e00f80c8ae1b0bcc114570b83d644f2b84c5b120b95c1e23f91a8ae0b21dc8cc8864a317462c901570386c60d9c0a5814d2e0324b493d89ccadff2674b2d927b123d58d61b29634adfb16442f048478b2e4aaa419c83324f6211ab7dd42f104d5bd6b7a89e50de227aab7ac6eb0dda278ab78c88b24f6228a9a4c36506ce4d229f0c5bd2b014a5e03790e0a1b3436427d84f51381436645084ed115502be05785cf2de13f6e86c8866815f02bc4ba4e078936031e32194b8815f02bc26a88391fb625840f58e0712fe1b9c28d87c90fee0d9c1b280c712e2466449c859b255544ae4ad93e1118d431e1b183670c7218dc48d927b12d9381e1b38365018e25c48cc8939015e135441c81eb1f4625947ed89612de2035437c8ffd0d0e224c36f896b02f2381c4bd86ed09125b02703d5af0c86246c4b6847502a2431c28b40c79f4625947ed8961077620e400f801106ca03240588e06815f3e8c4b28fdb1072258400f801106ca4a544b896e71126031c0574fdbade225d41b296f510720fd40f583670b2216a44bf86e71fb61f243fb912b11265b9c4b884db0cfa1a7c7df843712d544ae27a912a9fb7470494b8fdaadf35b9c4b856f59f46259441c96f112ea07ac06a84d52dea16a44bf86e70a361f3438f8899107144ae0f586e70a361f24399836506ce0674895917d02ee25c433c84d2adef140c4b8896b0c1e555ab7acfa312ca20e44ba81eb01aa5bd4283850312fe25c494b87cd0e3e226644c80f8adeb007c0088365018a0fe2b79c46b12d95bc6463897906c6433cb76c56b0762256ab2fc5032dcd53ae2ca85e09f4717647d1539b927219f4903d19912e13f6e4b896e711253e8e1b1836501da104a485c1d1039a06d244cc83910ce01bc46343699c362264a75836912160e6c00c801106c6127c0448fa286d3242c1b4836306ce3f6c32184711fd60d8c1cd92071b614a4e1b183650b9a104a903c01927353f6e48594eb073614fc29683670c5a129c7e8cfd1086e3f6a485c487091e21ea1b4d2070b5253ac1cd890b25260da44d0490b8df2007c00881830d12478435e924b0b9e4cd4b74890b2cbd4a4eb738369133e24f44b0929322b220fc13e88f0add30d9c7e884391d09481e37c9206a9d75b9c1b296e913ae137c27089a129d627a2b74d6e706ca13ac27684d7133e53ac4ef52938dea412e949904b261d226670d88ab06ca5ba427584ed113253ac45956e98046004409f83671cee10e47df56e7830a489a8d1c4f709be277a70dc8a1051b27041468211030a26f470d884506ca) (ReplayFast.packedGroup 6 0x458c45847a38a0e1e8a472c9e5138e1fac4ee84d709625bd40638514902f10c44da47a393ca1fac25889eb018e007c40b94b10f46214240bc8170f9a1fb42c884b113d623b4b7a85e08fd71facb2f88b08fd7279441c89f106ce0d948cc895309625bd406388e489632794063836506ce12c48cc883912a627c437387eb0a0622c4472c1e102f2477c832887f8b2223923f5c9e5096220e44f886e706ce0d948cc8953018e5b9c45881e12722477a258c1370fd627c425889e5138e277426b80c706ca4e4443f47eb8fd612c64ee84b10a0e22c44f281e1138e135c063851702f627940f089c709ae1f24399918b0b520d940cc88e581560fe2258c9dd0a7e14b431689f10a1a12c44f889e5138e135c063836501820fe42c8813710ff1b9c88590e9243d18361b3844d1f8512c61b3867d13ca271c26b80c710a24ed43e587c70e521edc8f584b1038621fc4638fc3138e183430a84a706ce0e6cad58e7290ff279442881eb018e049443f88e502d947ae4f293b50f921fdc33e86e7138e135c1b291eb035e0fe42c884370d3d47ae4e38439138e472e21b8e7aa31704ac43f4fd78b2246ea2cac53f0a5a18b44d289eb138e0d9c4f8962909ee16547eb84371fb9461e13e88fea27f04a49db50db826e24c48274481a752155486d42e7909a12643b38709227e0b9c0be828b2486253a201c7c70f421f2c3d9848106f2071c20151418dda21d289fc8ab109a05ec24c8708810b02142294fad86c60d9c31b8faca25b07ac8e5512b864644ca4cac36506ce1f54957867d1329446e0448db0a1f3053498550c78a7e14b429d853506c60d9c31b863910e649ec43150b3864a0cc4512504b8dce412a846c32d29113f6e1b183670c6e18e4b8040f38e3603ca7dac32f230d126606a80d309313ece1b283672e0924861b18367124249ec4d5483386c60d9c41946c786c60d9c0a6814b0d8d1eae37680c706c60d9c32e87ab1f5b18e43634f7f86c60d9c475927b11ed3dbe1b1836711ae49ec45e4f1d86c60d9c31b86392de125fe063910f08a6007c4bf4e898a8204da742c9cb24f624a273ed5590f911e8e21887a29ce30d8c0808db09c5b1bd437489e89b8711042178f6e937316e4205499593ae46644a749618b7a16fc24cc9b11f4623ea063cdc3137211cc06384991c5a25844c68497132938b61b183ad10d136ce13e884c893311cc0638db3092a12644f24db388e6031c43d849310fd26e64e689b90a7e14b429d85351b65386645585071341380e7d188f49b87370c4e096eb10e1370e23a847910f536ce24588729a773ad478e82591c05265e374835a930b02b4986497fa7e2216a255c4ab08925ba24b6c2d3028512ae1b283671ce239f474284ab086625b24bdc645060125e60c1834e92eb0fcc06645adadda16b24b8c39b08a60064008808892db26f49a496e721b227224b5c01107b25c3a483c365120d256e4ad8fb292cb050c463496186c60eb24adc3dd07d2386249cc8d706f22342229c3631ba2114a2a1c29506020bfc36c965888a724e4ab284530a862584465823d047e08dc776895b1d2d2586ab288cb1b1208c411a8d8112b6367a229d56511962584229823b221e3602229c3631b6655941b3927b130e370c22989391b3e0cd409b886928ae26524b0d56506c60d9c93d8987127225844b28335026e21a44ca81e52a0226124b2d5651eca258611f88ca92b714b483e82d1118e261249cc95b12723afa4add5651212081446549398a5a004480249079c5a0f7c7da48f18b7e16f44788fa3132d23b62df85bd136a3e8c47f46718dee19c2463c367220a224e74484391fa9219e36c86ba8d8f24d493d89d286d3007c29d825323c10a1e26c91e4826f25d4143836912fe02bc47680230032007c00883650862259409b80db2c7a231c483891b11260784b8886c707f225b405590f912d6462c433491b9072007c28387a3818258ba363c9070f461f1c363490786d225fc00c80110046007c1438431026e58f441c897112ea135426e962f0182224a363c97510ce11fc0a680190022008c00f8287086204dcb1e88c706d225fc41c89710a321b1c4b547a380320044011801f050e10c409b963d118e02bc476896501b61e8c38448c786d225fc41c8971050e05dc0bd88930a0e4a8a41cc501269110c61b183652a7904de4ba836912fe02bc476836712ca036c09b89711ffa4d2444c889309aa05dc0f084310a2e1f1c38490f912da1e8e0a6886688630da44bf889903a225ac4ba836306ce11cc23a96f2826f25944ba836912fe02bc47684d9077647548f287a30f4224e43dc87c70862224c8f08241026d10c682c86c52ced0a1e057828706d225fc0118019003e00441b284312c7a16a41fc883906d225fc00c80110046007c218963d120e25d4283889303ba13544b580af11da034c05596ed12ca231c07b871b0e3e1d543e690b30a2e203c48d8fad0c8a25ea483c36912fe00640088023003e10c4b1e87eb8b52205a218c7eb086122661b283672c0d1fae3f589748fe311cc69d47eb907207ac05788ed06ca0d9c05891c51efe1c6c12187a112724754903439f83d603da1b4c36912ea0e7c44984d509b65be2218d6ed12c90da64ba86e706d220e40f5851b0f9a1c7c05788ed01a622621b4c7eb06d216441b283f908611fae1b4839f1126))))) (q (q (q (ReplayFast.packedGroup 6 0x31c28a87cb0fa61ffc3768f1d02ee031c42c81e70d860cc40e3865d2846181c21d860c8d870d8c1b3923b2cb65bc22cac36306ce48ecb7f44b183ca560a202c36906c60d9c36143e386d20f8c20289bd13ae1bb406383650962267c2d496ed135a165442483f907f60fd405588a709aa05e48aa4595818e4a443e387d30eaa1e1c98780af2b2a23e2258c4eb235604da202c3e30962101409b86d1018e442c3e387b70e724684b7685948e731b441b480c706c60d9c4cd8821133a49ec39c891e8da3135c26c899a8b2b0da406389a910421e8a202c4b107c626842ca83690dde270426f96ed1362468420287c10b8a1e1c47d930f1b6516564d089c109be02bc47d96ed23ca26c2258c3e306d212c42d483d902fa0d941fa83f909aa386405581370dde4c32258c5a906d2031c1b284b10b2a22848a084dd0f921ccc1fc80ab22a116562d483650b2912c62d483650962165628383f48963135c1b488210dda5bb434080c706c60d9c2588f1d113a228c93d888b0e7202bc44385c50faa1f1c40781e710b112c606388b087c70da41b1836506ce5bd41f184b1138a278c4ed882109ae273c93d892f0b2a1b4405788fd0b8a582c4d946d1818e1ce22cac36306ce20844e7927b125e18e434084d7018e0d9494587d5115e1f1c40781eb2c16246c42744b187c65bd406384b1137a275c2ca89ad1f4610c447c912d109116562ca87550b7a1b44063955b0fa61e1c84446d1815e23e406d915c8b2b16f406387c70fd243aca5888a710925bf41fd44b1adea0da41b183670d0212c47ed89c112c21f543ec86d10fd21dec3ad8595102e24b493d89cd082e207240bd6f512c20da47ed87d50fd21c9c4e080c7102e21ec18e814b232d207690d881787b238644d8836507ea16449414655882e52322cacfa3086223ec4268243211d12c6b7a8369018e12c42ca84310caa16f42df89a911e6208426b80af0f47248439cc31726e51956b7a836906c60d9c32a87390d8718dc31c86c28e73031c94588a10a0e0a3232ad6f50d020da4063882109ae14543e387d50c7215a47b745958d020da44228821106618e42ca87d50f8e5bea2cac5bd0b7e21047d18830896305f43408369018e07aca5887c7096218dc9dc8594896312c41b445958faa16f42df8e03135112c606394b10f8e12c42ca86390faa16f42df89ab1f4623da2cac0c729621f1c0f5870b0faa1954b11912d015e3dfa258c0c729621f4c3e381eb06c60d9c258870b0faa18d423881490e72034c06a85948e1716f42df859592423e8c7bf44b1818e52c43e381eb0c721f542de85bf096202bc18b962289630d8c1b283672c1623ca1f1d6f506d20d8c1b3881707c6266c4d089a311e2267c41f882109ae1a0489a881d13390f8e1b4836306ca0d9c2ca84b107c627144f189db1042582c4e743e38b2a12c47d196f506d21e8c340870b1fb6270447d8961109a1b443f284df01a61c7c3f687b90bc2460c1f180f703c621ea385c6811f465bd41b480c706c60d9426c85150f9e1c2c4dc87d88e1718dc31c8f7f0e1620ca3d1c9bd13ae23e442484eb0b7e07ac80083e922791656b7a80c70b2a02bc42885bd080a26f44eb884909d607ac91a83dd22791656b7a80c70b2a10144de89d713b62124275851503da48d43e6913d0e3e1e8a458d103026d21464f189db050e23f240bc4310962214440b88b10b7a171447e48b1adea031c20289bd13ae276c27594710f9a1fb48f7487f86c60d9c31b86391d092146b7a8369018e0d8c1b3899b1342268c478899f1042135c340899d103a51c240bd6f506d20d8c1b380af102e266c4d089a311e2267c41081ed09ae1a044ce880f103b49ec3e3937b123d205e057843109625bd40638595080a275c4ed81ed2a9d101640b84d90809205e1b48fdb299a27022cac6cd0b7a278c4ed81ed02fa5952258d6f506d2031c4d489b1136626b441084d70d02248428a86390f9e1f642df88f32a6e02ba1b4c369102e254a1b4c87f09620d941b3919906d214242ca436986ce0d948cc89dd018e279425889a510fe27ac4e384eb28e21f1c3d088ed103a0da44da83bb22e60704aa743699f460da240bc0c713ca12c44d2887f13d6271c27594710f8e1edc40e885106ca22c44f8898f13ba468440b48b1818e279425889a510fe27ac4e384eb28e21f343f688ed2dea53aa43fc81d13ca271c25889a509d6031c1b2836710fe27748cc8ffd12a627c437394ab0f921fdc955881d06ce21fc4ee8ffd13e212c42cd89a490ff279425889a506c621449f689b5138e13ac063813722161f1c3d091d5230d207642884b1134a27941b1836511ca142c4ee881d27da4a544da481d916223944ee817b10fe27944e384b1134a13acb7a918b103923961b283672332254c43f89e5116207844e384b1134a13ac06393b290ff22c425880b31349214642889e5096226944e384eb018e07ac28b87cd0e3e02c48e288ff1f4647e44da47eb86ca0d9c269933309951e8e1f191f8896327944e38365096227acb7a87eb13ba135c47287cd0fda1e8c47f906510a2400443f92b0a0cb1e8c47f88e50f9a1fb43e387550fd6277425889eb11da5bd44f280c7086226d42f08fdf0b22165c12e89f124ea0fec45847a391ca12c4b7a89eb11da1f343f685e1096227ac47287d30f0e02bc2cb89f10f46) (ReplayFast.packedGroup 6 0x19f4256810d0dc610143ea85c30b822094108822b0c12149439f878b0f5a0db4201841c845714fc296862d04550ffe4e080c706d227241b38365012a25148cc89bd09b610ec37187c70cfa10143ea85c30b8214fc296862d06c60ffc7cf83690422209430485250f160db42b688d48d3f1824813451586c60d9c93d8935018e27a4440881d03ce1b1c18e912e88771bb428a421184220d947bd43e386ca0d9c21b8fa684570d947d74211842208ac26a83e3269210ea115c211012a0da4063836506ce1a7c8cc894f0dda14543e4873304563ff444c888f02ee07841ef920310c908ae1b4809506ce0d9434f9199129e1bb4063821107b21fac4ab86790c1e08aa34fc69f012a5bb439c886f07763eca39cc3690d3e5bb43cc86ed018e14543e587ff04221ce43d283bb288a24823d2c36904220d8c1b3892924f6272c42781368f33275c1dd89b08e730da418e86390422031c376851529421f2c3ff844d0cb91a7e34f83d90a5a14ec1b297088d3f031c4b5810108a60d8cb08443b87b210ec27b8841116516b67af8dfe8afb0d8c1b3894724f6245a2acc6d90d790f8e27584df13ad08461b481370dde0d9c1b28095128a46644de80c706d622840c1821109aa270446a832d26e50dae0bd84e70f490d7606a91da812b025439c83690f321b8c06389c109e2166c09b92ab21d2442a115c4f107ba39f4a5540958e721e6429f852d07c618b419f83690046006400f853b0a6a0d8c1b283670c1e13dc1ae82a90ab202bc12b822b012a0da43cc873906ba0cfc011853f0552183c1ec852d07c618b4289836b0af915664188fdb0b590dae1ec852d06ca0dac2ac9049035e0b7a2d6c6e3018e20c4a56892d10220c5cb0a457d8e720f8c3cc83690c1e14fc296862d0b59156670f8e3086d714b429d85b4812b3ee47ec8fa51e8e3cc478785f1021e0dac2ac857d012916b61ec852d0a760d94737802306ce4b147c6435d8e721e6427b83690c1e14fc29683e30c5a008c008836706ba16b4b73813f170916b61b1836724f61ce43cc83690c1e0f6429f852d07c618b428984a1018e241c0d788c686bb0b8c39c879906d2183c29f852d07c618b41ae863710fe0d947d783d90a5a14ec1dd83dd124216b47e7435d8e721e6427b83690c1e0f6429f852d07c618b429d836506ba3ee41ee85b51fb90d761b1836724f61e641b4860f0e720f6429f852d07c618b4288835d2c6a06bc7c6435d89ee1b8c33f96ed0d3e26b43dd87d50b8a23e4057827d109207a41ae832d11b11eee371883e8d3f13dc30786e30d3e26ac8d087b7107d1a7e27b867f06ca0d9c20b96211f621edc1ee880b0d3d0d7630786e3018e0d74982878109c21ffc43f94c68e731eec39c83690f3222ac450860f21b21b8c33f87d71f6e1a8c386c1bd0e191f5e39c83690f3222ac4508831015e090c44347bb8f321eecb7388131382275c27087d690271eec39c8e1b06d21e6429f852d07c618b430784ed1f2d1eee3dd879906d2266c30789a10046006400f8011245a21b23ddc4d506d21e64371867f018e140c3dd8813080a270441089229027135428183690f321f5c26a867f0c1e1b8c06386a3102e204a418c67f03da3eda3ebc79906d2183c3dd867f0a7e14b41f1862d06c63f6c4eb892d02fa20c48b587d713c65bb44d894d307fe3e7a41fc80b29591f5e7ed86e3018e25843eb87ff298e0c7443d48318c1e1b8c33f87b729a120863e089a9102e1e143ec85c5106223d23ddc3690f321b8c33f80c70f7610144e087c11352205c3ec85c511ea435c05748178f9e14523e0c0c71f4610c4b7688f5108a2714a5885bf21991eee1b1836724f60da43cc86e30cfe14fc29683e30c5a0d9430787bb139a3f6c4eb9621082e1dec7d88fa10fb20ffc4b089b12dda278a3ddc79906d2183c1b1836724f60b8c371867f0f76272c0be8fb70d4607b440580af0ede46c47bf47bb8f320da441086370c1e1b8c33f8fb70d4607ac0f6880b109202bc957843111f217144d647998e720f8c1b4836306ce272445987c124f6274c3cc89a713d22084b2f89de8f330f8c1b183670f8249ec4e9873911660da44e488410f32277c87b84170f761ecc94488808f330f8c4e48739116621043cc83691f5a031c41f89e9136e1bb428a87c70fa61f543c385c51202205c057484f83da1bb419791f490831354b7391a28f830f8c49a873911661e641b48fad018e1f04b7389e909aa1bb441f89b70a2a1f1c3e987d50f0e17144188900907f0f8c39c88b306ca0d9c99786db06c6102a3e0c3e313d20f8c4ef89350e7222cc3cc83691f5a272437684d7103a1f1c3e987d50f821e1c418c0af062e44ca3e0c7c11201207640781e711011e661b283670cf21a0499789de8e7304dc1b483e30e7227a40f080c70dda27243cc85190fa61e1c40bd133065a23a23e0c5c50b7e26dcb7689ee8f3313bc4f447398326436439c88710e7210141b486e30cfe05e43cc88f5015e3ed44c2877d108a1f54070927904fa27123ccd6ef03b605e494687770e6a1e640ce87a3935210c4422473986d2064c29f852d07c618b4011801106ce183c09f8f8c887710ec27e84f9139110ee4d384fb13350f8e1b483e3107222640bb934909aa10ec06381370dde4c3486b80b3134110ee1f1934909aa22641b38ffd06d222ac45088850dda)) (q (ReplayFast.packedGroup 6 0x5d404280c706ca007c13e8895221a01a4069814903a204047ae840510f626840f2817307f216a43948e2d185110160ba80c706ca4dcc26a922707ee1b444cf401f86c60d9c93d801100320224887836327da05d400f853b04fa094c88695bd119624e46be8e711e2a09646fb440380e2366a1ffc17528590f8e1bc8d9a877b35e46d143698c7a195210dc01900220d8c88d414f907607a406386f50a3a053c3e689810e3e3e8c10d88ee862f0d8c86783b086231adc2da4175826e05d4063957d10f50b9e1b18db082eb0c24042813706560c840ba88d511ba22e4322822b24b623a2146ce07010908ae37b95748423135486b4175862a0cac45e414f81aa4692086c17b2621034e3228304812b1b9c28c408586d2021404a832f02e902561b38365012a46640698085029e079c1b486ed018e008c0088363021a04fc4508f1d0622203c3e587290ed21ffc32e9105094249ec4458ff12d6208dc442410d81a60434108822b1336141c70d422b812a0434921828b0d120d9c1b29199010a053c0f38369018e08ac17394df051a24a43c284d70f9e203a173c0c70a7e008c296801106c60d9c3188143054a3c6c463428d829e021474483688457079c376863902961cb204ac0d3010a053c0f383690dda04341088095018e0d8c1b38945127a223c11588390a0e252c26b880f0f961ca43ff87fb02de049425584a1089e242c2be84710c721b5436c96490cb9034e1b4814f0dda02140868211012a031c0698945127a43ac41c87cb12961ecc1159273063a58ec2be422b810a02540a5814d0af9034e1b3836523320da404280d3065e08ac1b48085065e053c06389bd09ba4dca069c36706ca46641b4814f0dda021406380af02ea08ac4de96ef11ea408406980db0f4508ae1b4814f0dda0214063836316e601a4b08845282eb02bc042809506d20c2418e8331065222f488683bc829f04dc0ba884d093202140f1810d0422268441c89d7012a253c344970306d23f6c4e080c70dde0cbca608911029e22aca6f892d05ce49020bac10d0422268441c89d7010a02544a789c106d2031c85888ab026e1bbca874085810a05d4115810d06d20d8c1b283b110ba15a443e85a902020fe2115c09510ca21ec086822b003e14ec8f08253015e1a24063828d21b64dcca6f8860851b04340ba822b0a0e0a3404a84d71f6508ae0868175107208ac18889bd114213744e043118622135c27788a6862322ac27189d6845704340ba883906d208ac188887b018e1bb440790eb03d620aa188c369018e26f44509141138108ae43883110456025420b8fb286231f2c3ff836910f61bb4063853f004614b429d853500220d8c1b3831084571f2c3ff8369018e14fc011852d0a7614d4008836306ce08ac43d86ed062321cc863813f24f60c44498865c862321c4303833b06ce24c472e422b889e128406383671f79021610880230032007c008886d010a04341888317132216a4115431786d215a44654311894e031c4b8422b803e14ec11585cf094e094c4bf422ba8a20432042c085021a05d4218891a82eb08440118019003e00444364085818e006400884a70109053e09594f2821b053c4f48175021a0da4307853f0a5a18b43b5833b1ed105d61b1836724f604341b4860f029e14fc296862d012a0d944a789cd2332525c4eb414f821a0da406386ed029e05d4276843b0f921fdc18b822b015e031c1b4810d02ea13b421d87cb0ffe0254a63832f062219f47d9431186d2031c0ba810d09da10ec376814f245108ae0638369021a05d4276843b0f921fdc3e587ff029e1bb41158317298d08ae1158311029e14fc296862d012a0c2488683bd046a3c221dec8c10a8622e218bc6cb0d4508ae0638369021a05d4276843b0f961ffc04a822b122e18e4a63831b118108ae0638369021a05d4276843b0f961ffc3e786ed04560d941b39199077a18e4a638317063602bc1f187d90cfa23621f1c5c5116d0ef61b383652332031c1b4810d02ea13b421d87c90fee053c37689290cfa1a8a188c0c706d204340ba84ed08761f4c3c387c70eaa1f2c3ff814f0456025429f802306ca0d9c155912b015e0ef4152831111d6245c8cc8929254a222c62f8978862318e418894c6877b0aac1b1836724f6043429f852d0c5a031c0118011094225920bac14f06d2031c086836706ca02544ab919913be135c21d87cb0ffe1eac29f852d0c5a0d8c0ba893524f6525c4e94175863623a20a7c3690456043404a80c706ca0d9c30786130c1624544ab8fad2332277c26b843b0f961ecc1f183bd029e24d432a89d3086e043429f852d0c5a0da43068514829f0d9c1b289572332277c063836324f60a544e984171f32115479f837b029e05d2115c10d0a7e14b4316809506d2031c1b2836704560ffc7e18fc9086610e47e691cb08061b8c20289411362466421d89ad0a1a1f240d787f707f21644aab440586c60d941b3960b0941100e1b1836506ce255c4db91992c16277c20b89d287ff04341b480c70c1e26dc4f48fa308625bb44808855225a27ba115c10d0a7e14b43168211012a0da41b28367127a269c4d091990c1e13b42848fcc821b02541b4836506ce10144a289c923321b8c4de867d021a26a43e089c0821b0ffc063836913920d9c1b28095128a46644de89c109b610ec3e387b722d6) (q (ReplayFast.packedGroup 6 0x2534340861313ce21e48dd46138a2a03849ed85b90052243c18f81308c1f07b489e460da3562782305c51501c24f6c2dc860d0c16183c0ef861313c2276492391710f0a27b439a80291226426c4e146138a2a03849ed85b9231d183e8d588a88c1b25dc448896f12e613740f0913c8c1307ec0fe860d0156040406086091b16182e30789d50c1622a2307c60f114a135c44f460f89ba13bc4dd46098a2a03849ed84d50a1a00a4307860913c222b44ec817b23f5182637991ab13aa1824454460f92ee22444b7897312d224140bd86f127e518360fd81ff1bc9182e27189be8c1305ec98645c3840207f40ff81d103a6470a2e0c01703f607f40078083241116560fd852f0a7a07fc2d889588afb03b42ec93da8a7f1ec487b453bac62256229ac0ad1c1114b60fe85350462379a28ac27f03f607f42968ebb1de2040428a8da68a6b07f40ff825904623b82296c1fb03fe59d228fc1ed2969145611788b4895b13cc8d544ab8dca165c35044998dca211a0a7c18f029d114e2e9827a88a3121c8e3443b86ca19cc322833688631aa436286a6880f076c94d84f50eee2d2c3e7816701290de61bc87a10f5e101c3679420883b00448b780bd23e1105e0be8681068a09843a98774880b116452740058bde001430d440380221bec88443ff88fe43e21fdc27105010f8e32f86650dbd0dfe28f939486cf344459584e91a150d8e36e86d70cd90c5e320856485d344143f8889285cf30cc8278c20851b1bd494e426d89ea413a10dc2371c8d065e27184fb09de35620bace091f0a065473141719a463474a448cb8829f08040ff869306ad04de27a86a4818f134c26686870a2502be5e98afd173652245ec4085894e48ba011d16f03610066238849e802304dc1f18023002200640ba80851222065c0578335026e24b40f294fd029d02be0cb8085015e0a344e689c1003225840088911004617740ba80c70a5a14ec1b183670436189c2d789e90dca165c7b68f5b08a210e44ca872702e1086e0cb89c1004600640ba80c706ce3b7c09b86f32c71070e0f294fd2615065e1bf80af84362632043ceaf1ee201ae12d8f1880230044011c87b018e05d4a148136802300640ba80c705d202bc01181e728e61f2c3e387c90f9a1f4c39487550e661fb43788011038e070c0a5814d0e163dfc896880d04da4514aa788330d8e09742c88595032e0fec3614011818e05d48d4910d00d214b400882ab200a0d8c17383b12b72232a011c0870556008c008814300d50ba600c8175018e1bcca1481e52e064e3c09689c0810f00640ba80c708a601a404381370de6100c8cf4087818e14b400882ab200a21741028eca80d727040968175010a0d9c7398e590cd2472a00fc22924110066202806b003e021c00c8137051a0d8c18b93ed04fa0ffc49688fb042a0ba21ffc175018e07b489987810e521da41ff892522f6218a1ffc1750a7e14b429d8535029e21cca7d885e829f05d406391ec8033021c00c8405003e04dc10d814e85d305d404280c706c60d9c4d891390eb21ca43b4928f139a190c238887b029207940b9414f86c6247441d93ed04fa260447780db0b8a085413787550efa1f144c64087810e264400f892f00d621f40a5813707fe278a043c01f125e10140358175018e0a344e7887d13c618f40a892770e4e1ca43b38781010e0ba200cc0f1219e0062043c21511fa1f140574019912a01ac00c813701e2053c4c6401980220064078808705cd1016035801f11c222f4202882f082e232c42e8175018e052c91b81e30e561c7c07c904101a24a4c4684417803e01ac47088bd062e10160ba80c706c64fb413e88d1116e036c202828d11ae217446e814d0c7a49dc0f388d50e4e1ca43d787090f9619540bb8d5b11b22264474440586c60064008911b11950f8e0ba80c7285101ae034889500d50dfe034889480d70f8c00c801f0a6a08a41b184051322232c434891d04fa01ac477821506fe08f48878e9286ff007c48e899104fa23bc1b193ed130208540ba80850ca615542b787db22721c043ac942706fd101603482e687c7107442e841710d10d9637d866c803f021400f8011066a04dc1b1836724f605d4063801907c602242298669080a07941b289cf11c226440a6807521c50d96008801901120d8c1b28db112110d9609b836306ca4fb413e84311b6207940ba88cb11de26041ac877d0eaa08dc89c443183ca05d406382e7130e05348714365826e07942968011200a05d4063836306ca1e04394841d02e605c40a689871afa0afc6da441d883a20ec03788ca86cb04dc0f28364883b01d4038882e880b004400c83e301120d8c6d8886887c7021400f8137066a0d8c1b3927b02ea031c1f1887110f653d49b9888109aa135c9a4887687c70d8c1f183b0880705d406394292e050f8e0f28175018e01a41b287810e5205c40b9814d2dde04b4486436582ea0d6200fc36306ce49ec0ba80c7026e007c43e89cf029a27144f186f526e649cc26a84d7115e5b9c4ed401f803e02141f180d3221a3e8c867836306ce49ec18b8365080a100c03a841780e6209a202c40510d10f8e867836306ce49ec0ba853f0a5a14ec29a81d525260c5c1b2840510e6209c437886900e60f8a202c40300ea01bc41d440382ea36721b2d0cf02ea0d8c42e882f119624e4201401f826e) (ReplayFast.packedGroup 6 0x5b2a119c1e72c8901e611980788da30cd4b7244678abe119a362c5ff2c851b0e0f689fe8d53054caef46a78c7e517a352c01104ca03e488846a383c243ea32ec6e723bd195619094f08c270e8c3cd460d8dd252b2305c32f28ad14ee2fb92f48a5b13e471544b3847a5762172c1db2035098e18a92ac833f1b64183414f81f20b9410081ff029e43cc0cf8017001e098c45f419f8d86067c25980c103fe053c0fd85a912b112ce10081ff029e43cc2598951127614bc29e85b10b321a8a259c20103fe053c879893b033e007429e807d129a0f4c49b898f129213648d5426fa48e41a413743ef83c2420a160c4dd20b1067e0cf80f9003a003c12182c104b20fbc0628e0887df08040ff814f21e60fbc29688be87df040410081ff029e43cc0fd81fd241222fa160c1fb1d75067e0ff8f20829f03e40ff8267029e0b040cf894d09da250a0cfc14f058203e413281fb03fe067c1f784b31bca166c49d80c104fd12ce25996311f0d12ce0a783ef126e067c1608f850a0625344a481ed22e10fbe07c82e583fe099e1218f20833f053c16080f903f600740ff800f033e22444468243037e379406281010c16184c44141bf8cfe1ba4955870d2375067e0df814f058203e40ff819f126e090c0bc928d1e4a1ddc3ba876f0e6a1d6c405819d093220dc4bb83ef04cd067e0a782c101f24fbc3c2877d0efe1cd43aa876f0ea24a3417284b304ba067c4a689430886435a259c0f905824fbc3be877f0ede4a343fb8431029e25344a1844121ad0fbe0fd81ff001e038cb3d913107de14ea172c1bf029e03e4297853d03fe3c947ef893f05ca3c9c13085af2c62454c30642e5829e0b040fd801d03fe003c2cb8de512a203141f7967a837f0b040a781bf01f22244452888d0cfa090c92a817d0eae1ddc3ba876f115a1dec3ad877d09663f7c36883b92cf6226a0dfc14f058203e40fd81ff037e25bc4a486e904865254ad1825f1d3d06fe0a782c101f219f40bd81bf126e090c94687770eea1dbc39a877b0eb6202c0ce84b3093220dc1dc89772cf6099e7ef8962837f05ec16081fb03fe1ba40ef82e52619053e160820103f607fc0a7834f0cba060c0df8267124e22240ef84e92cae0b96ac2917084cf08040ff834f0306053c16082e50caa13d413342e5840207fc1a7818305ca02ac07c81bf05821ba40bb83510cf207ec0fe930d0d4a220c10a86a88d4b46ec0f2885685cb06fc16086e9040207fc1a783510cf2060c0a781fb1bca0b948dd86a503be205444187870626265a172c6e90d8a1dfc3fb82e50cab229426d88a885cb1a9409b826789d227520dfc1ff0cba24640fd81fd0d4e06fc32a80f9042a23120dfc20103fe0d3c0c1959901562244160814f12de13a432e891902ee0d4433c80f903fa0fcc79d8f251dee25cc17282670dce06fa353c0f903f607f446282150a5a3a42160c0f903f607fc47382c1042a24cc32e895504861a9a160c8e70e02214c0fd81fd03fe3a4477082590582379a380d35d01f11b46374930f27de20a2363c48b26e51b161af924710f11b0e07c826505011aa6770825b1d211a9e1188e9e8d4703e40fd81fd03fe256477c8ec31e4e04041218dad045e22fa32ec20103fa07fc1a8834f0db251f232acee11d22096c77c42638106098a309c1fb03fa07fcadd460d911a02b441a460b81f207fc1218d908b8322ec777451584663a5a131c1fb03fa4822098d491094103e609880f90a2a098c416827d01c24f6c46288df0b721b5c36d81ed235652d426a85910b2e1afc473426384c603e446242638a2a03e409895e704c50a36078828884c7098c06a88df0dea07ec0ff91ab232246cc05588cd12b216a447384ed11a5098e2be88ce8263236c07cc5150afa08040fe81ff0262173c13d81d50b8203e44d7897303d2098c38f878306b20c2418982ff1255098e0fd81fd2b72410207cc5c10a2a04c413181fd03fe173c13d80d10dea09f407c81fb03fe2564055919084c7145409881fd04fa07fc2e7827b01a2170407c81eb0afa07ec4b18959015647e438f87cd03fe09f40fd89592b26173c2f385950dc2098c4be40f983d607ec0fe95b90c1603e4184871f051a1f3430685a912fa1b9c131c2630a3518360fd81fd12be564c0588de9046237822e0c5150262173c13e884b106e170442991ab28a216a441e84eb1085170613e8837235613b442145958df229fa098c13103f607f42e0920902021652305c1fb03fa182677585e1846a08ec74a45c381aa4a72098c1310b81098e2768968826314bc29e81310b5e098c0fd81fd03fe3794160c1012411098e0fd81fd03fe3b0c77c822f1b5a040470841318b86145407093db0db61b5c0fd80290a021afc2c885e10d7a181c098964d120904c628a80e127b61b7410081fd04c604c4184831f06260c0448141318a2a03849ed85b90261098e0fd89e1115a244c9238205063e1e043bf8ec10eca1d44160819504c51786280851501c24f6c01480c103de061432a45c38a2a03849ed86db0b7207ec297853d03fe182430580c103de184c306893712ee25bc4b986f10bc225643f485af0ede00a42838905246219542e189188c1b145407093db0db618243058613018200742be860d09aa58ba32ac021001e4f42309c20103fe4fa2306c51501c24f6c2dc86090c1a183c304860d13aa)))) (q (q (ReplayFast.packedGroup 6 0x265e75884491c69265684e86de913f227c65749918cc619ac36f498da68e14a4824498788be19424c2c31d154d250e0b48942930300a4a70497f8ec612924b0c9610cb2196c7c9497d806a4d3a4bcc3a51f0500ce0198f8f0892399a1cec39d1ee925de2db93dc92e700bc97849718b6a1a0c2a2496f99fa54d4592496d8df61c1c4b5c80d0cdd25a605980b1140d2596207958f1b61258e09c87ba92c33d5c32b8f5092bf10dc77949379b0a3b9472189371df5255eb5996cd0b6925561d88461076d254e80e905c92a324d44a7c6d90455026604c80c4890311342f78480929b374c7098df12756113478583729297004ca9349498a924d9a4a3c5612e19251648c85ae9287058c73349419b3255e47a8493fa39e0be4b598544927b0264a5940c788ba031a49dc459018f031c285463b9cd2398431d8d2892733d4c72e9518926f00bc39249358c4e24c637b86ba925f061c0eb492d8452204c3b581d69257074c494c1cf0369249e47d82de924b1b64369866e924706b40d381d6924319dc81f8508923f23e471c474b8e960cf2188c547062124762539690857f0afc7c4491b9f0a0f6c7bd4919901a1e6248bc6b12acd24562308392922750ac830926124d52446027855725e5243e15c91f6921b54ac0644909a6a219cc2a3880c920f204c0eb4905820603f40eb412383a607540914903903223ba480c5b708e123fe00a842c91fb206426548d791ae2bca47dc11902b923e615c82bd1da103ee64692cd01f523de6638315190123d67658fc9056a3d02479c47b08fe296215fc2bf1cc523c68e782a491df162c1eb48ed898e1b7a391c34d04a90f8626483d6826b206426840318216065401883e10e4604d2475c53300b2015c00a8337253256bc849834b054d23a60c483c90151235e5a88b6716ea235c5b748e789ea136c59448e5831623860c3802491bf30846188bf31832456461948dd814a0f5246dc3a51f3523669e7926a91af48cc8e048d582a6048a469c47f2a9d234624a94288a831504a1748cf8fea363a209d5ff23190f2e1e5868f2c12104a466c3870759232e2988527079216c4974868710b1231e352827a918b018402e81d69183074c8368fe90ba210423dfc2b727551c9622687250f7d22fe0d181d6917b00fc80f48b9917210cc2238e82917339fc74548b781da419a45ad44719e2166c68a48b383ae204c80f48b18a8e4c1cb3385f30bea21642d748af8c86126c33a48ad8bf6505a455caa708ea2a92454d3a311522f4c23f8bce9153122caf048a797562ea45a98bb317160a1c5d8487790760e523efc1fd0d561ac42d190c30a89186e30d87df0ae518ee93888768833106431d8454914b00f408088a3a0aa0322450d4bb08ea122c559489f995a11fc54e489d99fa33e423f8ab09137006c12a4899801241823d4c2b71c910f863cb87a907c1225615c888a91270c3c63742ad855a222a448c891064a0c7c54e489194b20c845ca488f807e04f2446cd11111a2aea001c0390005223623f84951a11222ea2e91a728d522261968c84910f01e49be488589ae13842718b4d0b522d22441c00b0036050a440c0db0b8a09ba39dc0db0e7646c243fcbc709b62efa43ed079157e122c68c487990f213b426b8d2a90f711fca9c487790ee2cdc26d8b3090f3348c26d8d1a90ef137427a8d2a90e721cc27795a490e72cc426b8b2e90e314e429585b090df002497c486d891243aa434c42b0bee1a0c35e48659fae179a079c1e301e5218e278904e90c31364841485f9dc2379c12c8e908c7b18f4a46485d890e123c56148598bca57da42bc5a10b4e151242ac0290c4e1bdc34386b910a71b7c428c5a30b562032427c03d24151c1e31486210a89124624896a117ae122c534449194ca2fa42488bd286eb111c1f2869d0e0e0dd2426c7f50551212e056923e90930e5c6d8484789e246aa422c2bf1c99210e343943a908352441cc419d8e66067241bc503030a20da41fd3070cd920f628180bb07920fda41dc06327a51c6e0c78693254210a41a946c989e2420a0cfd4df052a1dac0cf43bb81aa07a405891b3077603dc36491d90e3520e60c1965c906f07bc8734835a1ae2e72419c5bd0b3252d22a0c7d30f0e1502418c0eb004920be05e9404905b0b54809958e90571a1c35d48298132547a1bcc6dd0dae19ba079c0d5029a01c41bc80f2904f04b41908479029a51dc1ac48258172041a410c4f12db9156e2ad941a8a7f14fc1b4480586462014842401180225a4a40ec01128f520660089602831300440c4481780223f4a40ac01123e5204e00891f090230044a72480f8022540a406c0112a451ffe00895548ff700448cd47f1802256da3f5c0112ba51fa6008956c8fb700449e247d780224f7a3e0c01124251eee008929e8f63004494247af802241123d6c01121511eae008920e8f4b004440c47a3802244623d0c01121d91e6e0088a908f33004484041bb802206ea3bac01120c51dae0088ffe8b6f00442db4025802200922a2c0110a8910c68da84308ecf29ec5124765829a1bd4b8340218bfe12e4216400f8042003c0a1475b878642423accddb1d360974746475783ca438a39cd5ed06751cb66ba8e8e8e57524419d436f806a0dba393c64309364d42386c20103fa5a12385c4a1076919760f0865c8e1300fc4b6470181c6) (q (ReplayFast.packedGroup 6 0x1b5437c86fb021a0404308889903ee082480582d11bab0b0c240cf211cc63e2478884811e6d07de2ee827d27da1be437d810d02021b546d888990c2207dc0788b7392223aea0fbce710412402c16882c31b2235b46d781f71b2918466d8889901e2369c5b98610992f08dc4b94b73876201447a690490a9608246338b730592247411f92ea92bb2dcc4f482f72b8e386a308cdb101e225743088eac97ef1fa46a9495d9222096c6c848999b6226344ae8eb70482369411e889892bb25744c68eba92bb03c46d38911805a3a4a44cc3b1077d216e016878e877f2eac5a98b9517660efc5dc47978f2e1f8e795825b1d8d1e5e1d18e708f1f08dc4884719a6d642d234fce0904be3aea086cf8704fa4fb436986f90df60e74086821884df0c24633830506060d5c79782c91b4a3de472f865902c62ae210cd16f043209ba308c23f12e50d5e10590090a4e2262137c3b107f241746798bff195233bc67a8ba919ce036c2e283c104820974121826f192e084c10a835717ee31dc14a8f2f185a1844713410d84fa1bec369810d1c2a1a7c2c786a39c0a097478f469f87f241746a98e05273e14a481d825d1e923c7c161859da7ea4b22086c5dd04fa1be437d839d1c4a1b8408641f783ee12062bd84808af3163c6f244a98942216a200c5270a6618b21e0cbff195233d41dfcfdf20d2422a086c10d0433163c729410d81fe041407883f920ba02449d2903b273e149c29491811a56043470b8e271bd215e40fa82351bf6402c1618dd5090237ca086c3f920ba394c9d280f104a6023c05181d702923dec01a855506e21e2c3ca878d0f1e1e5c38c87050fc602d42b78193163e064c2bc83bf0432167420084a902f60434274850f12ba32f47e6869f0d4502466f08ec9006a0dc42bc80910f161e543c787970e321f8c1e080b50b3a12a40c984e90a1e3b32712c0f11d1e389401d8f9d1d2636fa712ce8f020a03fc10189591c4a3e742c7905d0aaa25f411d82311c5a3c1c02c822326760bc4a904e93847a4bc225fc3d7097e0ff2747c25f1c113a36052818907ad3a2e1f291aa845f08bca1e4e8986620cac5904e8588c61282741c76b067539fe198832b19653876223869d1c3939ce756825b1e2d39c66c9825b1afd39be10a8c7699d733bc675847f155d162e2c586949cc356fc5d44e159d8e097c70a4e539c12393612e8f209c933c5c6fd825d1ecd39062a289ad239e53a271ecc3f26e6308a5ddc64f09411f9e5cb8bc117761f9c5aa4e358b1a1b7a718ca5f14ae29948818a3e9c433b2c7e3825f1c412ba65748aa6892f289453b8497187d38b67568dfb04be3d9a65acb9528522eca657ce2d153a32bca4d8cb49c5b1d5ca148ab49c5730cc86b8c209c5332ac70fd57d19f9386e5ca957d176504661a381189c33028c0124e119766296423f8bae9c0f2facabe8ba69c072f04abe8b969bff0d244c84915907624540eb4df7924a5674a12497f867a25fa6ebc64f02b6375a6edcf2304ba38326ecd06d2809375e18282c3292136d61c883930a4e4b9a6d9ce411ea9368e5288a57064629a26cdcb7514d60ca45f84d7d847e36026bcc15b28ce40a26bacb9517522ecc57c84f3209d356eade90c3044934ae52d8bc1178a15045cb4d1b82b6193c14a83069a2b559c8e782de9a27167c2d2877516613446321815c99db33b45ff8cef1952456464b4d0b9a3a413c65c491f995250a467748f9923e23e415d8e7a9a1326b418148f394ca23cc5304cad892e3132646c9ad060d0b960518254826f296457c8bb717720b9437690e9026d1cee5e58b8f15fe05e439d8b5a9053010c41449d782c639e2348c6df0d22275a3b0d3810ec24af2642c80d0cd9205606080b72c62205258ec4f516393206b5985ae95db02dc40a44939a262bb455b849315cd04660eb811911e131beb59869488cf119c23183ac8c5f151c31785ae98bf54ac0664c318b56168c4d6453daace48e2297c53d0a5e16ba4cec013133930a641d83989833156c1cb86470f452fce2fd90bc979f0f1c2074b8588be12825b9d0490a4e53a25a5c83b072d2d264628222836707bc0d94b31935a1b7a594c3350e0e19ba577ca5b15f604a45b24abf90fa3472548ceb51d4a0adc71a4a7f817a24b2506ca0d076129ee1b196950e0e0cda51ec7070cd928361db849b2a8527fe3228335045527c637b95ae93db27b44fa49ef8b9e099407c86fb101a1b7a3bccafb0ef22e324f6c315141927ae18a8b8693d311cca9849e7960a2e9c5358bf117d6544c5e349e5a18608a24f1c6df218626b411449e185e61b7a4efcccb1972136466648b9889222e24eec8b9089a2e12449cc2711262a9a4edce3f11720acc72949d98b02275e346854493ab04b445c49d3a3ae192c2a249cf894e567424f48ab91562a8c664847f199927365048a2d1476522451e49cb870e1592455c8ab091611e466a49c9808a4fe24c2cc6f130a33724e3c5cf04ca03e42d28918938b079c4fc49c380220de24e0c55b20e926fe32c8fce937b2064a7c49bb893e1bdcace49b98872113471449b78bf64bd24dacdd9086e375a4d9c59b15dd26c6224844d1ee526be2ad8394935b19343248544935720644d4c18909a1269e22f9114934b162c36f49a38cc2199c36f49a18e0e16041f1499f8b0a15124cec01b02b9266e71e84491dad) (ReplayFast.packedGroup 6 0x3b94a008efa90b736bc6b694011b291f86ad98da70aea50443f0480182e209f400b86fb0bce536412dc25b1f0d1f8e41d8a0d10ed0d9e1b388e72a6a2cb2396caf917662e5488180ae8a6f135c5a3401782e20f0413e809105aa005c19d833d0a6e07ec82480450f2e375c29380631d060e64035d67d2b89005e00b839b02e204041e0827d01220b542ee80f100d607ec82480450a4e0ef438bc7ef0e2d0ef63b183050ff6018c04e8357acf60e62035c01707360d5c0b8810104fa024416a85dd01e256f403583bd0fde1d8cae8872d09423b6442d8f0c8e5b12846e543bd877a3acc42d872c80d705c4080827d01220b54ade83c100d6053c3f78763060a2fdc031859b2cfa179c37c8ba717e20cbc535406b86ae39ca00bc171078209f404882d500d6018c29b8209002e1e5e9d7833a802f05c40358009002e004c08083c104fa024416a85dd01e21fec3f78fc50e2f36644ae8ee88a6f3e1c1ab825b9d76096c790406b82e2040c07e827d01220b5403581fb0412412402285270a960e541cb967b1bae027419d85b7004a241480b811d05b501ae0b8810302020f0413e809105aa01ac19d833d0a6e54ac482810d060e594c0a78297058e107401280bf0a9a1e842f386e1241256cc4718b8b17662ea4b608af88a6f01ac19d835702b6129456d80879e463afc12d8f9080d705c408083c104fa024416a95bd11c601ac18287ef1f8a32d2035c171020209f404882d52b7a1c5c82388e32cf6027437c83570782021c1cb84a50a6e3f1c03587ef0ff62fdc3f480bd0b36279a043c35704fa024416a876308c21fbc043406b80d63aba38bc27d01220b541ab83930ec61fbc35dcf131d56096c7aa435782e2040c08083c104fa024416a85dd01e2263435d839b0e2e018c1ab833b0fde3aac774885b1b311c5e35d817104fa4d1c29880fd0136307c08181010782024416a839912aa1c5c1ab833a8e2f09f40b892c30202026c35d93470a6203f460f809107322554482834702061ebc1cd898d05aa03c43b187ef2aba3aac7748d0d1b311aee0b8827d268e0f0429880fd0136307c081809105aa0e54031835706761a8e3f78f4c82e305c47c346119d863be46868dac82e305c472943c18daa4d2a131c305060e0b0c19e41718c220f04048827d0b1e59ec13183b70d461aec1cc849b02e11aee004801320560832351c5270a624cdc1064579a2de15e40834171878209f42c7905d07f2354c3088263076e11cc63192c922de024416a8dd708be116419d91990d46094ca53800b020e083496581ef1b9e24ec9c3903102e11a8e2948539100208343168509008e06cc0b8ce5d02e22cba131c3c104fa163c82e83f92cf6318c120861101220b546da8dd704c61bec3d385e7129626ba131cd53067654543f34215842a098a308c09100b61a8c1e0939f0a4e4e9402092d7075659fc3088acf1bb51a8e1e0939f0a4e024402d93a500824b5c1d5967f0c2240ec13e82d51bae0cec3f78e488c234e7c294852720764e94048805b01fe041413e82d50b1e094cb3d83f920ba028c9fd839903ae0eac6eb96df08ca0cec3f78f651b8612a699e8d208783379425483c10b9a024413e952700264f5c50684a904fa0f04048950d2ad61b7416a810d067616763f78e2c89530f042e685cb0b9209f404882d5020a03fcb5b805b0756550c6f281ff0482163ca9383f920ba028c0eb815b14f631a419d8eeb0fcd0f066f283c10bce1bec36a827d0122163cb3d858f048255ac16a83f920ba12a418492090fcd15e641d911f0a620e62254d5bd060a31a43f343c19bca024402d81050bce1bec36986d504fa0b54120858f2cf60fe482e8d530fce3bac19d835703a2056c176839906a64b4a1abc24f021b0c14b62830681233e1c7ba85dd04fa04342f3809102020d5c824854b041236c4a6c80f11b4e25cc11f8f4d201637521abc10d0bce09f404894d90fc617740488101021a179c13e94d90f2e03c43084219807612a2048cf87012204342f385cb0b924fb413e85dd1b620ec42bc83c10d4636c41d88579029e1b6c36e859d0aba0d5c5948029043116761e080f10b3a359c64b8de88b3b03c412e8d93005e3b8c11b92f0878309042c78c6307f2417401483c08af337941d88db10b1e549c1fc905d00262ea4aee9208816b1c5c05a409181223e1a137c03b0aae12a2063c02906790246729827d021a179c2e48091018e09bc07f81050b961b749f681ff0482163ca9383f920ba028c1e081d7075a126c4ce8b2920761a7a063c39b286a394a048c27d27da04342f386db04de1724048903b018e0b0c2ce8e52818f0e7407f81051ca640ec9d28f010db609042c7952725920fe482e80130146354c0eb83c1075a16742a182c911f6449c063845d12710f0667783c119cd02462ee827d04de0e747128579281e03c41fc809084df09f408685e70b9200a42e5826f2076256436d81ff00221aea254c231269d09be014903b1e020cf4747940f04de163c70087ef0ec62b3c254426f87f2354c716410d821a3e1a0fbcbab16a62e544408bb2821b043408086fb0df21b549f6827d0bba36c40fb8899041241241d8854b1b4a09bc80582c31ef2397c79a87a902ca0cec7bb8085810a12924aec02f0f1d09be1d88f5904de2574633489991321f8a308cb731ce107de2ee827d27da))) (q (ReplayFast.packedGroup 6 0x5c210ac01704fa249ca19924b1a7a4bdc9748e872cf64fec10a801725d2249c97b94331a7a09f49258e872cf64fec8c0810110be01f42f1814f195e0b8416b8707109a160428883e31ce532be00b92e90bc6053c65787070b02268a657c309002e4ba449392f7286634f413e924b1d0e59ec9fd91810202217c03e80ff020a01a42f182df109a0aa42888e7308e626441a581d702920e746574e7391b639ca743c14f2bf258cc42682de924f005c97480ff020a17942f1814f00fe02044938b291aee4ba497b814f0bca2ca42f18dd9147a0b7a6ecc5e505da0bbc14a81d72d6621640c48694924f005c2f285e3124e0cec6bbc2e1147b151c6314927810201fc00b92e901fe04142f285e3029e119cb3d892711ba26864d082e0924f4ba42f285e3029e237433186691322249cb5982df03ae16d40c4834b2139249e334849b124d23761d696872d6628f2233d2f725d2053c2c195f92dbe0b7c47d81d7019f062446e407d88ce01f400b85a50b3e033c07f8101020a17942f1827d1aee3a1c6ec4e3d9eba28326ecc0cf002e09f42f185e5020a040407f84670b3e169403e8d77067a053ca0281b91bb207440c190ef09aa1adc35796cd1ad234244e987ef1eba2b3c71e4d779d3e50cc925933f23c2263c6bb803f26d6022424684a700b6236ca0a88a69aef06e435b8d772d9a0b7c177833a9d3f053c03f80810f82205c40985050d5e04e49aa8025015246f4b6681d72906274c0ae44679d62119c0678101020a34f47529433067a005c13e92e9230217942f181d1030643bc0c282ff2c6659ec9fd8e9e9d63119c07f8101020a053c03f80811d0e205a475c01b267d119e13e8017019e04042339433249623ac01f808900b6021474fc7ef0676526474948eb802e09f408084672866492c69e92f725d2033c0829405224e061447596332cf64fec042c0851d1f27a4a2d48eb86760aa416b4467829e040413e801725d2460497b80cf01fe04142f285e300fe02043e08817102604e495b802508ce075c475854305b246f417d80a92d66216425e869491d70404082807f029e020440b801725ee178c2f280ff019e1f044098139256e119c0eb815b25d20bd442c84a111d539be118880091d70eb42849317097a59ea233c33b05b20aa4a3481d72ce6119c49040cf8202041400b85e50bc6053c737859f0b4a20340678e8f1d360cdc689895711d642dc0dc4e9bad4619bc35583e29d1f053cb6687c0819f005c2f28105020239bc2cf85e3029e1694406898313fe189c8838e8f1a7a127c06785331231033e738842b019e42da747c0170bca189c88389ff029e16942cf880d130608ac08081050bc609f403f80810f820eac24d8223102e1abc9ac8317058a18143d14e6f9cde005c97b8101020a17942f18d3d1d1e3a6c32295af2d663a7c0c18ea5a40a06c274fd3c90d2a50c40c290b703613a6e747801725d239bc97b85e50bc6053c19b8e9b0a8e57e42da967b0b024fec74983e311b53a6e33796bb073a3a4a747c01725d217940a78b29002e4ba473792f70bc6053c74795f90e0e59ec2c093fb07c6268c46d8e93a1763d32747c27d002e4ba48c081011cde50cc925885f1a7a4bdc07f81050bca178c738803f0112016c02b909324c206940c287bd2cd60b6473988db0cc6033c24f4e73ad4a2832738c2df224e0aa2737c01701fe0404082814f00fe020440b88131d0e4ba42f2814f1cde2ca632296b3165139be737872728d139be16996df28d1397e67e84f51649392657c8a5917722d8ca6b8bb29c872e9c18c8c749b43368411e8eb09c7f0e0c9f64dfb9c4e2e9a3f1cdfb0fc5389e373911c9c4b4a04a448d429c2f1bec0a78c84968f13b45a341b3818245bc0d94e15a42a15ba644c14f116225aa3f1ca8d0fc63222702d03f0a1937ee0a587569be75acc3834ddd94ca2e8418a8b809b5f02bc6d790e51ae130a68b7907b1851376e1188ee304b237a20dfc243037d375668e8cb910fa4dca6e7c1852139372e84992529b8732e4abe8d1c9b5f02bc6b890371c7d2c1627784ed160934a66948885032e2d12694cd49192e3502439c53f1a5234742718b328a7f5afc43944e78a7e36542738bc08a7f36b45c08bd317c22f6c29f8b8e9b5b4dcc5cb8b99252a2e7a6cacd9515f613ac57e4d9589de54926c9cdfd1a4736c470d44e797c2139c57f4c9789b613a44428b3c98ef11cc1da89e88fd31fa4ab54c69a142492c009839898c7559c31649938676264a62fc9550941307e1c384a097ef13f457f4b6d96e620eca34428796ca2d7c5b38b6f16a20a1c5b64b73905245ba53dc3c72cf528365d48e6f17fd26369a7897d007637724b9d36506d90c9e8598877063e0c9c555487790ee289209bc13717652576052894b933a075a49dc64b0ac924de32589ca91cf21dca4e8da290ef0cc41968a729003502c6f047e3829a1d5a10ac10104fa0cec3f78f5d29322ffc63b8cf3155e2ea410a8ca88fc35b1c5cb41719a4602bc65c8b2f1a42423468e40918a1a58ba00bc5dd01e209f404882d5078205c40808103002e194c37d90470bce172c4008209008a4b2c3f1866f20160b0c3f095b31b5a257477c47e183a208241558045259656cc43b8193018241b40d387e11133216c11b89368fc33fbc3f04877ab660aac0228c5f07b21f8442d82371c86) (q (ReplayFast.packedGroup 6 0x139e5c58b9516a62ec48ac8bb280cf01f403382872b663a4a033c01725d20cec184827d044a0a1c2f1851109ce264423980fd020601f400b814f093e019c90495b30e59019e2c085b5016e02f440a85b70992019a273c511002e053c2f292e906760cdc2fe95ed0cda1b6407e8103002e09f492692e9044a4bdc143807d09ce243c5b990c116da545c1aa93ed1b6206bc2679209114d243e16f86a388520ba2288c0170676053c2f292e9066e17f4288847300fa09f411282870c7656cc70d463b80fa4822288c01700fa0cdc19d827d25d2089414385108bfb19846f94511802e45bc2f2827d2bda19b436c8511058a0d4c8de945b241222a2288c2df08520ba4273d5b324122eb224bc5a50b3e1794406896b0d562162143c497050e01f400b827d029e0edc1d882d52b7a139c3f78c1f0b4a167c2f285e3029e24743ba87a30dbe17f4ab391d729ce35a46348b5f2ae22d42273c5a50b3e1794407896b0d56156a24bc287092e1a8a264c06311b249ac9308dce892f01f400b83b1076e0a1c13e92e9044a56f497b85e50bc61c9c6348497020603f45b684c9260e24942738355030e23c41a844e7ab1a35a45288b6916c22dd492d8b6e8993053c4d04497ab7a30a40f785131e9a37746ca84679e4a383c12c8ec0850f01f400b85e50bc609f40a7830906760cdc143859f0b4a189c48e880d190a5b7c71f867710b25b34239868726aa1a1c1d882d508ce040c07e8b6d05be444c0bf931488cf053c3e0920909cd0a1e19b833b00fa005c13e814f25d20a1c2c287072dbe31a41d8428784fa0cdc19d801725d24f34329839b00fa17942f183b70762126c3348287020603f45b682df08ce59ec1cc8015107649ac0c187bc88cf4bdc97492df013a4134743800d08cd0a1e155885f24123aec01d9572842b1fbc7ae82188323151c31640cf8b0a50d203ec07d01fe041400b85e50bc609f40a78215092e033ca198d3d09920cf4288859f0b4a344c4d6853310b219dc355868703220a9c1ea81d7205235a4b3d93dd050e21dca4c88de8a230854264833d002e09f406794332496041403e80ff092e22f408092e925ee48e48c0876325aa4fb41ce933f0a2113260678d3d2866125c03e80ff020a005c2f285e3029e1914ad796b30992344c33b86ab0d0e064433783d503ae59ec0ad93dd05e20c5a264c497002e179432296b30ca609f4067943324960854082807d01fe22f408085dd25d216d48c085470cde19b41848473099259ec9fd839d1c92217c11889891cde38dc226855712e5033e24b8101002e178c13e814f019e167c2d289ad0cee46f4b3a40cf892e085431d833d04fa005c97491810ec601fc067967b0732239e25083ac91af1a4ca524511867a3d346a988011bb6378c6cd8dd31c26527c48740cf84fa005c31d92f7042a48e419e808100fe125c07f8105029e160c06781d702a6235c1d593ed0a220a9c6b48a2511ce3d3246bc497002e09f42c782150c760cf497491810ec604044c5463b842a041403e80ff092e22f400b85e50bc6053c32295af0c76344c40896cd0d561a1c71f866f26aa22b418488cb923621cc4ee8dd48c7701f424b80170bca178cad786452d66020403f8215020a03fc45e810104fa053c97492f70b6a46042a3843b0cde0eac18493ed0a2618ec323818d0152090448d92ed0fcd06360c6818b0d29191e3b5802503ae0474183463ba5ee0ee42c7933f0a22217c00d82a71d76394411888d6892f085419b84970d45132607f8105267e58cc9f692d52872117c0eb84c910b1125e10a8337002e17942f1814f092e167c2d2880d1d35125e13e92b30202005c24b94332496217c10a8337029e4ba497b863b2cf64fec1ce90bb1c7918ee2f2933f2bf24fb4b5d866e892f085419b84970d45086642f855704323aaa24bc49707564fb4239808100fe09f49598215066e01f407f8105002e17942f1814f0e4e0c5c40792f7260e144c492864728f222b42898141066e246c439863b15de24e4ad48b088c8f160c4a54497842a0cdc07f8101020a005c2f285e304fa25743f786470b1e492c8de80a30232474485f92391ad23d947ae84968c8f005c080807d042a0cdc4ae87ef020a020407f901f28b634ec2d285e50bc6053c46587750f461b7c3238ace9a774bdc91c8d3b0cae28949538e5692bb085419b8017029e4d4433989090c7e167c9834215842a257400b859f0b4a053c4d685e304fa19dc8de8caf820259d24c5cacf28b5257613e92b3002e08542d2859f00fa04142f285e3123a2574a198d3d13160cec65784a52bae24ec9f282e0995f1fbc19d8f511dd6238a4c5c14f0c4e3214406896b132219dc343911303221eac16f495d802e085448e85a50b3e17942f1827d029e01fc111898b11960eac49d84a092974cfc067894a91970cec3f78e3f04fa01fc111839b0a9e03fc0808105002e177446588cd1eba047c7768f5d023e086475748cba67e4d544ae864b1195262e3138c85124f0eac18b491d8b4a167c2f285e3029e24643ba87a306761b7c2fe85f305b1085603e80ff020a262c10a45118b1e1fd49aa4215802e4ba42f285e3029e08545948d77002e053c2f292e9042a2ca42f18a3d0612005c0a785e525d2040403e82151652249c69e943301fe041416f82ed05de0a540eb885903221304b52848d123a) (ReplayFast.packedGroup 6 0x1842d485a10bba0f642d3839b00fa21640a7807f0102191c10a81d702b6052453d808f0cf201a42f285e304fa02a41f683c90f82119c4568a49163e0d041d6856508e6151472086910bea1804184875700a61cec58e8ba680a7217c0fa82311312377c75b8ebd1d4e111c1b6803500a6043c8a3434182b60eaca2d8243115108560e8818d0c020c1a0dac5dd002e01841ec85a10b4e0e6c03e80ff020a17942f1827d029e21640da821507ee13241a093ed075a0c5c481849b003614460528dca86830e6c00b814f04fa178c2f280610b4e041407f85dd07b2168403e81b5099208541fb8243068113263f7833b1c5d0d061d580170bca178c0a7866d0682559cb0b4215802e053c13e85e30bca01842d3810501fe17741ec85a1073601f40da8859010201fc2d483ed0e02090c10a834109360eac18b88190a1a205c20ec81328d10d0600b814f04fa178c2f280610b4e041407f81b500fe1684a2d8909066e23744e588a8842b0cec10a4243a44a217a0dad24b237a006c0c586911396372a042c85f04623ae46ef8557046a4dd4755878d06761c14b37407d829e20344d687ef06763ba4755855704622632033c14f083a06d2030c06700fa005c2f1827d029e01842cf85a5135a19dc42c96cd0d0e56cc04292d9077a018403380170b3e053c2d289ad10b21a1c04292d90bc65b3413e867700fa0ec416a824284cf02dc05e86468487246c9048b55172e2e345df91591781021600b807d04fa01842f1859f00ce053c2d289ad0cee56ccb6688590d0e0214b528cec810b005c03e956b04fa01842f1859f00ce053c2d289ad0cee5b342f28d13076238fc16a9209060a0c24b528b55171a090c3f3406180ce01f400b827d0b224ba413380850682493408195b300c256f43b18bb9172a2d4c5d486e909924fb496f8bab123617148fe84d517623fd43fa8b8a8993005c5a58397072249acb3d818525b1018600b827d05aa41849f6806111b249ac96f81a7030a060c1dec91b19d90d061a0801700fa55ac8b7808504ce4ba4033827d2b662ee45ca8ba9077a41849e78af9016638221ded5b32ad61d8c0698305175e2edc31a8a5903ca0cbc24295011d5620148fb4341802e01f4042826725d209f4ade82d520c24fb46d8801324964cfc71795bf100208e4135cde31ac90216133806700fa005c13e859106120214055924d2b6609ac9048bb9172a2d4c5d486e906b61dfc3a887f704c2090c5c587f52a222ec2135c0fd0206005c97b92e90bca09f4179942b20c2244c42c96b3120a5a749354085810a005c03e956b04ce019c2f285e304fa1644ad98a5917722e545a98ba903ca1ba41af92630efa2ec43aa876f077a216481f83410cf22e2c10982432362071413543bd80fa021413380670c8a193c6c980670c9e191400b808504ce4ba413e8bbb18d237f4a2d4341860e40fc1458b8b04860d02042c01700fa55ac8b7830904ce4ba403385e504fa56cc90482f305aa41849f68013279e4cfc92580852d6616d42a392e9029e2ca43368473077a33bc6548cf529122c8a1dec91b100213541028e2a84cf005c0a785e500ce4ba497b807d076e099c28883b104fa0b543b18c690992178c1de8815016e02f431d86d90ff5205600b92f7247209f497482d500ce1d8c634807d2b7a17942f1859124d64c541cc967b25b21fd49e48d69144a2d445b28b5f15e62dd4371824309fa525231dc14f016e02f492f876b05fe43bc48243bd802e053c2f2806725d24bdc03e83b704ce14441d8827d05aa13240c882e105b22dcc021890505f60ef2288c64516524c1c33744c98ec655ac06984a0850f0cbc6f742678a220cf431d826701fa040c13e807d002e0ec416a92e900ce17942f1814f10b25acc2da84c9050e010c16286472922131eae28398850f019c13380fd020601f400b83b110b21794b5985b50992151c1558287061209f416a83b708e60e6c97b814f01e20b7c17682951bb2241434a80bd0982131c6d7463b8a220cf4133801725ee019c17a82ef120a20a40c882de8a230a1c13380fd02060c2413e807d002e0ec416a83b708e60e6c97480670bca178c0a780f10cc62644594849b0cd25acc2da84c9073259ecae292d92cda130c323903f001a02f402193c9015e276c6d7428780fa0ec413e82d50c75099e13e807d07620b549048017029e179403e806704fa0ec416a8267067a55ac8b78309076e11cc2c88bbb060e216414b82c50cf20124a0287bb020e07643f089e7050e389c8dd8ba0850f13c45fb4267aad60c241db847307620e6c97480f10cc62ca424d8669060e10a461481ef0a2638c40a080af13aa36ba033c267002e019c2cf828700fa179413e814f0a22493408195b3092e2054ade8d5b04462d2435586890d0e0054414911305ae35a446f4815a1762de45ca8b5314b22edc0f286ef06c21e043b48cc10516539cab88b8a8a23099c033828700fa005c2f2827d029e125c3f78fc5102a56f46ad82231ff21b6400480131abe144240acba91eba163c71742678676005c033859f029e16944068337130611cc31383090bca09f42888267279a088c861801500c22364889872d90520b7a133c01700fa09f403385e30b3e053c2d2833b101a19dc8de95b3050e18ec5c5826716a5144600b807d00ce178cad985a5050e17944ab96a5123d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1524013800b0bc607ec2ee89190c82153c71f8957016a018699f891a80971774010801721a64d5c85c802704fa0ec416a806107b2012c2a780b50abe0e6cab580f1027e0c1438b413f802e008485c802726ae09f41d882d500c20f642ee90d30a92082c025854f016a157cab58796816b0e6c3298e14810b194c15582c30cd2216c3c78efb12be25ca025c01700c2168413e802126ae0ec416a83b70bca152410590b9008e00242f181fb0a8a559c8e782db010a0e646eb804a810b008400b90b9008e179486993570bc607ec2a480610b421514ab3820b239e0b6c18483b7076245bca02827d05aa11cc1cd82ab0b22177407191310e02550458f86531322086442d86791dee08dc0fa406184fa008400b935707620b542a4820b2172002497485b500c2160c6eb835680c3008400b935707620edc2f290b90012152497492f70b6a160cb59967b2d0e261a010c01701e209f403083d90b52008404283f101820fcc080967b2b6602d41098da71d7608f40fb40b5a412033c117408584fa005c0428061016a0fdc2c785a9004256cc8b792a308ce033c90482d52ad6169c2d083d90bca178c0a785dd027e26b442c8225093e55dc93d88570986363c1a7909e844b005c03085a70b42053c2ee827d0bc617941ec8021010a45bcab595b3016a0fdc951858f0b52119c0679209027e26b416a8e8f1c2e19d4ab38335260d04fe16a858f0446089485d8009002a153c2b08e2f027e5b3c19d84710ca6127c0198972819f2ee45d984f515f102d600b80852b6645bc01080610b4e16842d483d90bca178c13e814f0bba03c426a8701019e02d4121924b237a529c0098107044607bc4d68e04848756cc75d826b122249a205ad5b3241202d412083be819f16a40a7859105aa48245ca8b5317562ee437485c51fea2e2c8e888570ab619e443281ed176502160308017010a0e7401085a70b520f642f285e304fa17740678ebb016a00ec9f5918125661e342a78705269e15bc11d86531c5e318c175936d05be0cf2067c0cf002d02d61ce885f04de3aea042c27d05aa016c082801700c216a42ee808507ee163c42f8467042a090c91280b4848709f416a8061002e0fdc2c7885f0aae016c07f8105004216841ec85e50bba454c1e489af07c224540448979004e090c9a74215829e06dc0dc803f1025021613e82d500b603fc0828017004201842d485e50bc61c049fd9353135e02140ad949103ae0d2c260909e810b018400b85a90b42008408280ff07da178c380805b0bca26bc13e9435042a0b541ec85dd010a13042864085a7f6153c0a781d7122a02a44bb897928b6009c042934e842b4fec299814f0a061a540c192610152501401f8976804303c403083d90736005c01083f3020209f41d882d5045e482407e8103017e02e406085a70b4216a40a785dd016a08544d6864710b20e2c40c4215802e09f403085a90b4e00841f880c1017e0fcc080810301fa08541d883b70b42053c264836f094113261c3838913550dbe2f2849b191225ac4b6853b07160db60c484cc842b03c41ec839b07620b541179209076e0cec1cd8214845f3bdc760822f1b550d06760823d1b550a3e12c8d908433086469493191c4a2d0464b8b3a843322140cb8b471a5100c621a8030816b34a405a810fa50e2bf205ac88509da2f92010c39b002e01842d385a107b217942f1827d029e1774010956b07620b5405a89ad060e473c42b854f24124d3c4be802f1ac902d613e801700420ec416a839b00c2169c2d085a90bca043c1fb858f016a053c3e0920908ce0edc1cd83d9042a217c9048f4d19120aac39888871af5085623983090cd20cdc05782ab088e07663988ec4821f005c2f280210762043c2ad86790bc6157c13e82d51396153c29983b708e60e6c03085a907b216442ee9209042a427c0ec87ef067626320ecc0170b22178c2f285a90cf2085438084d522de07d428681d9280a15e41a78ff32612249210ac4d50a0607d4a0f948e83eb063443290d717d506366fd8ba0821f09f400b802107620b541db916f073601842d385a10b5217942f1814f0a8a47448de80b50c7e126c42c8c2910324ff205ac06107b217743f7833b0431008600b80610b4216a42f2827d020a03fc03f80810042460411190c31c7e043c05a83f6821f14cc0a7858f021e06341e481d7213e0bdc1a7410f8ed60f840eb40b5802e09f401082d5075a11cc8c085330bca430c03f8223010203fc082806900c2169c2d085a907b2053c08781d702920bc417b80b503ea18b46b482d914a228943058b6083eb0e6c64482ab036b1cc475d40b5802e17942f1802104fa46042b0814f01fe020403f822300c20fb408285a90b42430c08781d700fa46f481f876b011e0bdc178854f0a66169c1ec85dd016a18b46b482d910ee3d3205ac39b01e2194c2868193036a377c2b78035016906d69b293ea821f14cc0c684c1004a061c84f407d83a202a43b54053806a48641b74021810201fc07f81050736005c03085a70b4216a41ec85e50bc609f40a785dd00fa21640da8647003608540eb815b00a6163c8de83f70d1a0d243488021060215941d581f5021e0cf4ae882ab28b1043e2d4810e83eb0c048de833f05c6043c19e82ab1d764fac3c5875f04623b9477985f1051d043e19a883e80a7005c0da80ff020a) (ReplayFast.packedGroup 6 0x2af24c0d0df1301275661d814d14ed271e6118c3b187e1d9453b42198df61914ad78335043210ea4c0cf45007e020c3fd963f28611f7e2d587de90db1a0cb684817829e205a23bc1e508ed20964ea958e89fb13cc27e45c58daa1712392c59f138d1a3600b89808ba300e439240dd81ba209214ec68d05390f2e2e883ca8ddb1bb44364857829e215a59bc5a50b3e053c2a24b29802e09fa23bc4772a01183e2de860e8bb7176c917475d8c9e1d722b8c2370ae11f060a787c08f63536c3d847eb829e1faa591c14f0ac644544ea842110ad2c7680982d495df06b40d3884e95d31e842b24ae586763d140a7804118e63a0c1314ab989fa2ab627b8b4c951b201427e8b3c95130a6416b4a31866228c24a9c3d912a522268378fc686372224636831b19a12a1621784431cb523e647c92a894fb3e242268e62897f12fc1fc47798ef22f024bcd03912f129ee1928c2694932924190831f14c9292653e832b16dd28361958a749397337c65e84f7199926ae4e589aa93d734240fe82fe93cf3eac1ef8e228fc3354c3f049db97ae2e6c1978a5e93ab0eacb1349d3865a0cac56649cb95d20cac1988cdc93572e845f4832f14c926864488b628c07180ca308ffa8ff7536c3fd4993865233424c6c32306422b5a4c2cc8b1309224e449898d14fa0c2c546498d862a0c8460a498b97ae2dfc5cd4987978250a45cb4983819e576a14ec29d06a11de63bc8bc692fb4d7c52f4979953e0c4c542497790ba2af24afc32b06262a223ddc14f0f75257637d866e9297390c556493993d629aa48ecddd120d13f627c84fd1a91245690f8ca29227077c46e4911984e29f462e81e511b9241e5f58a6517a62e84a778afe91bf34bc59994ef1a39237637491b689673afc6d484b31eed229e3748ae521092266415850a910f2a9c2418cd4910b292c2418b4291030d2416f4877900a4dca413c4ed19851f9e27887e6902b028c12b4805a4ce2012407c11b2cd52016a8c84ed09de2cda3f3c6e721fa52aa3d1c6e71cfa146a3cbc4f109d6334a3c7c3a71b791d5e32196a28eab169437c87a30eea475a39dc7a10dbd1c5e6de81631ced18ee2648fea8c17274c36f45f18df21afa2f4c0472be917160fe86d9135a207a2bcc80d190a1aac36f456f814a0f4229dc009118a24f436044e78bee0b7a264c0b7017a00921d0c185074113060ac8aec89030b541d840b5816a25421f0c1ef01fe01fc0408906877f04e409d8024877b016418b43a18dbe060c637438b86964f221b7c1ef0182041a119c6f504650d5e7c383e91c1109f6135823b047e35ea135ceab047a3662121c23f047308d46c2422f821a1a52116c4811ee908961d08da48447216410cd6b30a8e1aac2da41f783a223eca3482de837f3abc11e8d9e827f00fcae44137847208b46c440b5901e190411540858b92172c383837880971be44c186a70bce19043d1402183ca209a00bc017010a167c025802126ae15240fd95b3026e26b405a880d18ce3d3205ac01700421524042859f03f604dc4d680b5067504de00b802126ae56cc2a490d322de42e4005827d2496021485785a9009617942f1885912ae1a1cb1983bc816b008400b854904160b4416193572b66434c8b790b9001609f49258085215e16a42cf804b0bca0aac02380090bc607ec32989ff190a088c4c8868709ce02d467640858096005c01090d326ae55ac2f2827d0a92082c85c8047001207ecad9808520c2088c29881371a120b2c4b584a712c207da09bc085002e008485c800904fa088c025854904160cd4253827d002e008485c8009010a088c2a4820b066a0b442f290d326ae4184861867905aa56cc023916f280a012c2c8969118ee04dc67e8cab164a34048468d02810b005c01093572b66012c2a4820b2172009c2ee80f1010a06fc10c84a31bae1fbc09f42198042005c85c935721a655ac0df80852b66012c02381f712c23cbc17f87ef2a2a264a0fbcbb719662ae4195894083eb39fc54e832d157106fe042801700424d5c02590d322de42e4005827d2496152410582c305a20d3c0df84a3002e00842a4820b1bae0cea0dfc01700424d5cad990b9008e434c8b79405009609f42c896911a0633f46558c01164a326427a81be810b005c01093572b66012c869956b2172009c2ee80f1010a034c85d813f9dd21e3c6cc4085802e04fc2d083d90ca600849ab95b30bca152410582ab2172011c01385e303f6177407882c305a2216c64281f50bd217ec04285571df6391cac841f5802e00842a485e503f604fc2d0820b05a2321485c800b04fa492c9ab90d322de0b0c1a7880d10b20f64ad9804b008e009c2f185dd01e2215c34a854f062e454c04284591b6904fe00b802126ae56cc02590d322de42e4005827d249617942a4820b001a07ec97492f70b6a2ca42c0858306aa59ec1548e930ca6005c01093572b6642e402390d322de5014025827d0a92082c155830905a204fc6738bff195228344408cee827f35d405ac85b113208dc0598de6809709f4010801726ae0ec416a839b21a645bc2f290b9008e009c00585e30a921774a02804b0b5202d42a78e3f0abe156c99f89570d0e246c4398ef71b5608dc9a740b5816a012c01080170bca152410590b9008e178c0fd87a31a26559c8e7833b05b502d600b804b0b52167c01090b90bca)) (q (ReplayFast.packedGroup 6 0x153416f829921a924be14c9560904b1ac43558b308c8f1764aa1422f8dfa5aca08fc22f06760eac02d82810512099408080ff020a020407c811f104a2c8c1fc864704f6029c855876b125d191e13280f90dba176c323815b2d1d2c8e140826501f20a2419e833b1a5646fc5919017058a0094a4894ff078e404a695c26501f230c40148c1528fe1cdc13d4b238502099407c8289067a0cec591827b0dba53842ed86470a565a6c0ad902321fe10aa591d36705da151c16f4825823e08bc140826501f20a24040810501fe040419e833b00b6251c17882eb0ac6075c1f08189298612e41fc83fd014a009408d8825078a1434a5195610a8912e617587fd0a8e11f4ab087de88fb1bf4640411f964612e4117828104ca03e41448081020a03fc08083ab00b63884695847d023e16647c34d2b86765244176967496834ce48094b23897208bc140828906760bac1388101075637f46d145db98f6550a25cc22f0502099407c82890102041407f833d06760eac02d85b3005212e413d93450a4e18ac17682df2922405ca7f8b4100490bb6176954b1c32075a25cc33b045e0a0414480ff020a0cf413280f90102016c1788bf707c2530a117c22f00b6005c041803d067a0cec25c83f907821e9c2ed8b23052a59640864b23a15625622edc05b002e020c01e87a707f209fc86e8b471e8a0cf419d83ab0ffa09c41758351164637a225cc22f002e09fc2e7859500b6437419e83ab0bca169c2d08d1510ae23342b18de3067a0c2416f85db0d463812117c05b002e020c01e833d05560cec1d5839b04fe173c11784b90bce1be469582c71bfa37ec2898acf10125162695c01704fe173c25c85e70df208bc02d8083007a437419e833b0ffa144c4048d2a8973005c13f85cf00b6437419e833b1b9e0eac19d833d002e3d1402d90dd010600f411784b90bca09fc2e7830900d21ff416f82ef052a1a8cb59937916762b3c40d8d548973179400b827f0b9e053c466864f0eaa144c42c822311021ff423388051bf24bb45e9422f80b6005c041803d21ba3d1419e833b07560c2403481b9045e0f0425c8dfb1b5e0b1c6ed4daf85be1a8c6d78b3a9bf709fc02d8083007a09c46d1cda31b5f2b3c44444b9802e0cec1c0902309724c0c82e8d2ba5da34aa25ccdfb04fd08be02d8017010600f486e81b904fe173c19e833b075608bc25c8daf067a0c2416f86a3159e3816a0a8a3a8973005c13f85cf00b6437419e833b1b5e1ff2117c01704fe173c2f28d15029e23340ad90230c9e1d5442c96b3044612e43fe822e9bfb52446fdc27112b10f9e1f38e3a9bf310f49064df3a6f209ea6f7d6130a1937a656790ab28b5378e2f285a718c52c8e1d588cd0702408ca4885f708562c8c42b84b707f12c8e1fe8b232c5d376e1838dd983a2583a6e7c5e50a8e34541118c630c9a2cda6dad013222936be2f28d15256d3696b1992e9202653fa6d1c11f28b5366e9bc91c29b272cdc2f34ceb99d6247a451c03d1145364632286469b0b198c3238336925f24bc0124d77aa9600926bacb4b0b65357e81183ab24f5356e00b8c150b65277601e81a30352482a459c1fd05e222ca45cc8b913b916b6322866c8617294c1858a5687b73d7c2d683db1bf1354619296b498e3151cb5986ab0b5d2b7656e8c7094432f642458a6a93ef288c4fb847f144130d610f8316934b269461a4cf98b0e0f3a476cb6128522dba3b2ccf9156233f43b28caa901f23b44074d3b865629e261aca770656308a5b1d54b2a7d15b6512856d16c615a461a456d8ada4f9a540c325063e0c345404d298b721fca684d62b1bc133d637b866e99e7004428649a5864a0c7c54f45878b0e2692677c50d07f90f5eb3183d6989f5a5cb41442388465a0a204c6670cd2191420489a32ace5b3c8118a4f25aa0c1c29392490d1218ca506cc4d26e630924d0cc4d189e471c6124891934222445068c2099db4d4c96a85d521210c9e1938da319cf339c19794ec99cf5ab45d24ce193e20cda66fccc326cd33763568b8c99ab56bc4f24cc38d4e1eb42bc4cc18dba4244b434cb38c4a1e62654c40d0816495c0e781d52455328e2c685891345325e32296b2991716cc37b8b4b0cd92b9e573858e99131bdc4b54c6f8dee1af2634c32b06262a4a633d25712a530a61e983d10a722132613c0292abd0f7e6f483df1dfd305601496cc97ff14140dc4bf78b66251c5a587fc927324e44a54be5897610aa5dbc4bd07f12ace32287b095172a2c4be4977a95e515467044759c2222ac1958ab5156211d4559485d90ba25dc24a8d1c95e32bc46724a8b915622a4816832b062611d45454ae7a4ae4072440c58d1102095256ecbb715ba2b9a5dbc4791aa12ebe0c188149723444c49a4b8d8db21b4c3364b7d88663f525bdca5d16fa0c545cc4a3b973650a45e9497d92fa257c6368319154525e64bc8b7a877b053c04183bd0a8915e637b8578945b28b49b98a3a9717199c2fe4b7f8a5616ba3e8ce671e723e4c3e88f8e8cbb2c045f78be70cba2e425b9c7db08212db65d48cf30ad233c25afc4c309720fda5aad5c1094a193ca184b5383ea57925a8c29506a61b640864b4b8a8e1ac4b5985b09693087c2a24b47801a43225a1cf931cce112c7c745db829e0cec4d6808b15ca26043fe85db159d2d060539012967732e468e8d190eca) (q (ReplayFast.packedGroup 6 0x1841f3833b0c9e1c3442c805313023d143bc43e780c2014cb6f828887bf28ac65e9371196d0ef601e9033114648f4352827b033e2bbc85583f487434de4b3a436587ce279a030c0610066239a030c0530066018438686fb06ca09fc22185cf0e4a0c5c86f82de86cb1c3437d8061077a0cd432982ab00a62d1c7a2803307360c2413f844311464ba497b826524ae173c99f83ad218a42f4239866305be432c34f83a1099a0d940348f8510f22b0c3f18cbc86cb20041ef95b10462403a030c33500a62d1c0308b9122261c342cf85a513de09fa030c03300a60cd41de82c50e1a10a428486fb1e8a22e41b2827f0886495c0304509968e3d1499985130a122bbc0d881cf20ce1a2c80e8c288d174cbc8cc868b05511c262d48288877b1e6c384833500a62d1c7a280330e1a1bec13f844324ae173c2d385a10f7a473c38d83bd007a58ba3cdc709058a014c7a28033075a19ac331828908860fcc42c8779910259d2384c70900a63d1401982df21ba1c3486589dd209a053c1d683fd2c5e0fdc33188590b4e1c6c855827f212a2062384c0530e111c3602982888e130b7c865869f807e06ac0d2920a8cdb327c9228d408adf190c01486f710221b7a047c26501f240742b7808f03ae26741e9452d8a5a2cf22b7c1890add191e24d922e8a2301fc00b864f02b6357ca4886fd03ae575440743e18efe1fdc3be876f07c2144465291851aad14462cb849912290f8665391851ab10bb608081f680a7040402981f78d3e3e1a047c531218a114a029c053010201fc08280ff0202005c019814f102e1f041f08813202e0094047828104ea09240fb833b067a0bd46ad8c15107a4d9c37e899483ef405c1d6849b240a0cd4a34408f810201fc0a7810501fe04040298817202e00943e0881307c200cc05483ed075a4814047833b05ea356a047c49b03ed014e040807f020a03fc00b80330612053c65783fb0b0a0a0492b827500a60eb418b849b0cc626444a2852b25ea023c80e85b32d9a1a243439379270e232a047c0ff020a014c00b82810cc60fec0a7859102020c2428885ab066e05046c282ed04923aa453e808e80a7053c19d833d05da014c46445fd802e16ca2c3cc350f3114460a7833500a607dca85802507ee43fc60a850c83ef053c19a80530a22009208fc12f025a2912025d67d0bcd00ce019811f03ee199c025844384fe457c14444038bfa2afa0ecc403051100ce08f81f70756016c07f81050102110c19b803302b6408c38681d7023606246274033820a03fc08081f700b60764019454d8b0e20741c18cf883b3020440b90170e1100ce2218337023e020408280ff020207dc025805b08ca00cc32393db0cce19841788563222a075c8098189014a161c6799136806707dc08f805b08ca191c4d180ff27b6110c08288bd066e0204080804b07560c240ec827b1b220e0c120801b014e0924051895307f21534019886d0cd9153666e854c8cdb4bb43bc4033899a21cc0198dd4888703fc00b81f7023e0cd47fc814f08860e1c3838ca308a60a02221c101010207dc169805b020a205c0a7811f066a3fe4310862700965a7c15580ff07560e6c184806925ea1194323827b1346328c2a2838312a615341fe8443167515362868bb720d5119600b828083ef012c08f83ab269a07dc144435b9436288c4fb937283ef07dc19b805b02020414040814f06b60f840a98143102d0d6e1d5811f06c607dc19b814f00964d341408081020a03fc080805b00d222f41ad83fb12b10d6e18481d904f636441c3838305da029c4a98ea907f2271a0fbc3ab023e012c9a68289023e0cd47fc83ab06c6012c9a6810101fe0414040828104f60eac1b193db066a2e342a6805b061224d40298025049a029c051880d07f241746e581d7070e11942a28605058a205c17495191a15014e80b954b05bd012e08f83ab029e012c00b8053066e19140fb86670a8e325c1a8c281198632020fbc11f00a60cdc322804b0102041407f8017029e16441d5805b06120d8c5c693bd050246fc0ec82f105d60fec45983e106a23aa4b48808e83b3364413d80a705da404c420408f984a306c6298c4d161a19fc27a891280a7047c025801700a618a433086670c4e3202029c11f066a012c04083ab07360c241b18ff901fe005c0a7828104f6161466f805b01fe04147fc8363002e0a0413d858503ee0f641208b8d020203c40a785910a561af416f9017004a029c12480a3198251a4b16866d08ca1b8493f808f05be0aac9c381930432014c22081d880a7014c1ad41d99312076235ed54b0f3507de5c680170b66322c37b86bd0c863304b4393c103ee4eb23a9ca1d184629dc61d8c3f2dc62d922fec87d1a4a11e45614365947231f45de8abd1972347455f814b228508666aa94588097016c86e8b47029e047c1d5839b06120a2437d85e304323fe419b82ab1a2a17f485e804b0cc2088c5c583d90a9e0d94221d459088610bc73243658ca60f642ee839b12e5012e5a383ab1e8a09fc14486fb0bc6345485e814f00963fe41b282df171a243c32082a91382215c13d8da5068e133c26a8752919b35248388d3e8ea737549768bd91736211c5e945fd8df623342fe95ec84331bec3228335043256bc1b285a90bea4c1a20bc47f1a6d0d6e13087530f060d6c6658417192119ee33d91249647) (ReplayFast.packedGroup 6 0x4e749ab8309066a0d8c1168101033d08b69ab903b00822e3449a910106c601849cf852903f608b404594332b8203fc082805b00ae09ec84988db082601ec63384bf19d508b65c6836300c208b407f810500fe09ec40b83e70a260d4c12a82812156028c268435386a6092447043e787f20ff46f790aa845b0d8c0cfd5ef0511023e0cf810501fe023c19d803320760b0c9cf852b273a4d5c5aa822d0d8212840ad8d5f03ae046c5f242ed87f651fa116c1050459067e047803326ae0a241e08ae4811f00ccaf1939f0a5614a4020903b20164e749ab83090cd60cd40cf84430202018492b8473011e50cc1e9905d073a247a047c10501fe0404034807f0936205c04792f520ba2cec45c889920d5067e019866b26ae110c080866b0066578c030939f0a524d5c2219257020a067ca1995c1097e424a0cfc03326ae0fe4020866b0886041407f80612bc6495c81d833505864e7c294900b273a07ec03f849b1d1a372c00d82ed132209d40cf438b9cc63e2480a8f3686a3065c27685368503205c677850f101221cc7c2427f973615a4667422d81fe1444250419f845a3e1a086c38b19f90186232827e80a7191425b40338066014c19d833d00c2129c045848d020252fc710801707ae516a030c053067a0cec019808b002e0a0408280ff1a7a0c2403084a7091a067c20483510c9e056c917846d03ae043480984c5125e10aa1a8c06907ce0d42204c08b020a34f4a1994bf0f5604fc0d286c087cf00a4b618ced149e51fc9cc435191b648343b2419f8066022c19e80290676005c14080ff2866067c3fe82df04f60a549bc419f867a0cec0458017050203fca1994bf033d0186029833d067600cc0458017020a03fc03096c309720d441f3815b08da075c37e880e87cf016c044803f0972022c00b828101fe33b4527827b21560a5416f43518066018402d8089007e12e4029833b067a022c00b828101fe128c2308351021a404c1c687fd164609ea086c4b92d86022c00b828101fe50cc9fd958f0a6204348ba435180b6022401f84b92d86022c00b828101fe50cc3fe810d1be501860198053067a0cec1848069094e123491788db0eca243c9b68060833f00fc162936d027e3a0c0cf8d9a80a700cc0458017050203fc0808d3d286652fc03480530cce0d4419b920507ce12e44d195670812149c298821f0c6609ec34482548813016c1cb93fb02b6102480943e78cd2199c1f386610612495c91788db25de1d94740843b0c3e189425bc7ad0b0d10ee45a82ed134609d46f243e78a8e325c66188b086a300cc04580530cd2199c3308017020252fc314835103ed0bb61fe83f9097a23ba029c2ed08760cdc32280331a7a481404580170502041407f81012866014c1f384b7097227c4b66827b0d0e1a2417896d703ad12e663d93d4896f1bdc32293bd093e056c93d81d70c06203c13c830687cf4de413a835b8d1227c2029c0330116005c1ef85b3237e34f421d9205066e0a0408280ff0612014c02d839727f6056c2ec91670e02075c2159683117211cc1ad8ea91341014e019808b002e0f7c2d98d3d08764814080943300a659d41fd83e726f1014e19b8d3d240a022c08081b927b249ec24f82e900a50bb601982ed011510ee019808b020207dc019808b002e0a0421d83350116041407f8d3d286652fc01484b705be1eac9b6813f04f6060c9bc44b78dee444c3de881f0dbe09ec32183471b9510ee019808b002e0a0408281011a7a50cca5f85b308760b7c01f87ab027e00940c281a500b6495cb17443b8066022c00b83df0b660f6419a91bf218a0aac1408105020234f4a1982c51ce20aa41f393fb2026459c1f68d8f11724bb44458eba87cf16cc140830924ae024434987f504ea264446d80612d222bac72f83bc87bf14e45bf43bd99fa413c655438ba6e632aa1adc66b07162642030d4151969014e184806911b61d92019c03300a60d6c030833b067a0b1c1de83ad002e09fc1e09431010600f46fe84a0877b014c019835b002e09fc03096a9067a0cec2e785470bca559c6e785cf029e168442b89ad043e15921adc35b0676014c19e83bd0512053c17683d78a8e16149b3868d10490ef6144810112b2014c1ad96a9067a0cec144807f01fe151c140868d04f60bcc25c8bf686b7014c019806085673cdc1598e6286a35acc1a840618cd20eb2029c05300c20cf41ad870d0df6110a1adc03300c20cf419b86470c8a014c7a2814f0e1a10ec2f1885908e60d6c13f9257186a4cfc2d3890286b70cf419b835b0bc61bec322803d2066228c041831710ae473ca18435ba6fe0cf419b864510b219e42f186fb168e3d14184827f186a1c941ad92f7217a0f5c1de836509aa248450693791c150f5e85e8ea9054e409449081b911950d6e2c883f710ae13548e78ea906b624449b981eb1c4e30aa1dec9d50ea50afe15f8eba80c3014c5a38f45029e00cc03083e70676357c284828904fe173c1de827f24ae3d141eb83d920ba4c0c40443d784fe495c5a38f4507be0f5c25b83fd15ce25621efc33b245e110c37c86e104fe495c3d3864f130211cc184806907f20f7c36183610efe1fdc30681b910ee1a2e46f8ac28c1b1354289937329be34746978c9d0c1a34b2284c3e70676014c030864f13022d1c7a2870d0bc6216413f88810a1200f481988c68a13)))) (q (q (ReplayFast.packedGroup 6 0x88c32f8078919722f4a8a886d0c52053c04286fb0ca61e6c7b283e30cbe1604111896d07b2153c46548df8b1e0fda465d2171b39208e2ee8fc5104523267748d991d56180c1d395b08e9f1d3c57d80ad142522f6436814f010a57ba459c9ed141d0f767bd83dd1f0d22864ce952a913f254c6a9489d941e50a450b48999c6a4efa436c86d094e01e203ec1d500f921b643683b709421d8c3f74897a1a656f2443d541267d21de48b86ab0ab62cda436c39b0bba208e0308265104521068fb8eac8d231594348483d91f6519a411cd990ae23ba240fce5d103b2f645cd8bd320962852407c5e7076220ecb3e437f86e20dfc9a74443802e110a3facb9b26e62f4a3f1c59b0cfe1f9a3e0c731299235ea3cdc47300f112a644f8887092a11ec55244898952565c2458489158d1e4e4bd831884a3276c1288aa3066233423bcc5fb08491d4e3a9832b14611d4e4fc832d14011bf64e98aa08a6f0b6497082e0898f010c17044bd80ca1fea25cc8a111390f2e4428b2a86330c641858b5c875f3fe410f815b098e1daa1c8c94b18d224e2059c391016602c45044391965e02b451c428dab1e0e42126d6b30c9e0e620dfc3f30195059e7258dd304ba39aa0a8c21d00c104de126827a80f312e425e816702a201e433996952d92189c310852f237e4d9cafc813721720b2c10780091ea2143cab78da90ea608a411f83af14b104de0a882ab02ce12f403c84b90ce6189c09b96c926ce516a09bc5b307b2434c1f981bf076e54cc5d98bb9175a13b43988ed680f3059c03c826b0796059c0a8807904d612e4b649049010d01e625c8653097a059c0a886730c4e0a3409b80791f8d04de0b384bd0972194c0a886730c4e0a34b6490492a6604dc6d4428d8dfa367c7b88eed0aae0d4c1ec9216826f14dc09b82ab051a0f641a982891e1a3b640788d0c851b04dc15587311d2e0a34a1e4765935a0c123a9cf51128636a21c8c76307224f742af83048e9f02cc0588a028e8b0994030470d840e421c3a780b1282101e61e5870d1dea36a413283a700f2163c4ad471b84d60f2a386d5331dea36a42b882070e9e1e4c2cc907680f301e483b46fd93a208d411f8d888c1b176407644bd82ce12e49a88645076e3d94a9990ba879738347c8825d1e4506fe1e581be81db03b413d44b9876e059c7b2953316a511d64fa8a19065e283a1d2c27b00c1059e0b384bc84d709c4030416784d6059c9a886430c8a2a2a135c16704d619cc965820f001a4d441d2864325de0edc542889c84d7059c9a8864304d622a2218ce1111e612542418bda82cf183425c81510862059cb3883a5076e11d20b3c167097225f424383b7217510c613e84308ccf09c49fb4647801257a2319c9ad0601143e030828901c209ea25cc60d0a1e059c0a883b7091a3f1455b86070c4e2aec25c8a9c8c1b19cc25e4603805e00e46b54587958a165c564455d8816404c2ae4113a97a4e1c0898111120a487229bc9350db219c2287c50f128114560f781068a23512465f43afa0520eba287c50f02ce122c24a81510556083c1648f571b3225847228f3282cf059c25e450f84d610c225ec3b7091905a605f804882cf059c1db83a51569059e218867304fa083c4a0816902ce35b21d7c28900c2119407083af04f601941cc44b7963a4452218c49102a212dc287944b0ce6181c31388a91442165c25e8a5f14ae13b4218908a897b122c0b48167097a25f2287c4b702a229940b481670ce622a46ee84bdadaa40a49b18d6c896f054433986070c4e512c25b8a21097212f452b44b7a89629945f58ba103ca12dcac1450981fa208a268c5750e8a31fa262c3771885092e1258060897b122c5cd448f87be4c1a235c27b05050c2e6a8830a88d309d4a93431995020c64539831314e10c661958319182110ee5248a7b154d04de09b843a88cb1f6c848430f8f5a018203dcff928a601ea0a8c3b702a10c36609830f061a0c94541415182a20c9c0a8889686d3408c7fc846908d61584a29415186d20544140905108ca06fc65a446586d211b41b48465040a123a25cd133096f46d472a4465850241440a88eac882b190c9a8436982a20e947b2415185020da40a843cb847635f21b4d05104f9054644884c508ca12dc262814f08ca0a04b4a90a5097a29944fa815114ce1bec9a895672b5e19043218a5314c20da46c98a6a86d327d40f586e70a3a1f2c3d9919306ee37420a8c1eb214a5a5430394b10f961f243e687b30fee1fb425c8a6b2d4618944f886350c86203452f8a5314c2465431e815118860da452e841506ee0f2c53144b989724f0a25ed0a52d2a181ca458321174213446a884bd0df656ba262c01708ca13145b78a5116e2079ca3987d30f0e5a54852850916ea27c45ae4509a1162d82262c46505021314532957d14ad131685296950c0e0c845d084c509a327c46a844c58642005c0f384bd97462e9ca3985970f9256043fb84b98d9a12aa25bca0b14a201c46dd448f986629d42458c2e88cb1194236ca591766122c5d6446588ca29942438a5e88cb123c24a8bd2861f29641878b78887714546c0441381c2529a204c11d06a90f9e37d82888717552c1534353a87e500a140c673091a08b61938f64833f1f6c205408f833e0cec171808f006640ec161900b273a0e2c7c1419f811e00cc81d82c32016) (q (ReplayFast.packedGroup 6 0x2cee59d8c3909da311259dc4eb09e2314a595c14d228528c6518850c964f20344ae4b239ada08f471b48e18476238258ecf5d04762002582d2010476360a091c27b0246231a4b9c0a116e500c67c78f8b1c1a3df40188e6691f74b94b0c86650cbe5aca270c97311f631742708c5695af13642788d4291b3236443748f795ae23da542c23515092ace00b8c268907175c61a4477a166339a211c335156503ce24180f2826f0cbc23b40e581ca04da0aac1550845267e0ff899e94ff07bc53f47e1ad1a1f82143c32b050d277e36a8c18925b07f4496426783de099a4b2c39b12c9250e37c8d1280cf07bc03348d383ce234a49fc201127d2156280885491af063c46b43e587ca387205ac14f016924564a189de86a346e41a8891484b30964709497392e6313226ecbe309ba2fa2577c469113528ae2ec8a4914552bae8b2868724464de209ac1350a564302572ccc5199e4f8466642599e5209647624ae191f22b846b44ad7865e31aa524c38514912afe72e82351c8d1c362b183b0836f204c0db458f9c1e36ac3868ef6881310241fb41458c420512204d0ab014e163c9509441004a0e1492b42a3854a10241514abb9cae3d4c0ca8df4956f40a4250469f8d3e25544d0498b80fa0c0a443d387110d2626479898b131103b699c80ec956b1614a7391bc954b4bec06591e10551226e44d86de953b2d043064a8d8016492a3fcc7f9047a35c2545cd8f084a10aca488277023525b61389674823b0a94151811d215d21ce439896d189928265048a78950b196480140eda6aa58cc2ec80ec9047208c7b440ed81da004c1144a83a0ae1282477c6d511dd2a067a68f8905763aea240c4812b7929ee1d683b700b64372539cdc71b8911e68788bdd08f229a2521c181015111ee17796b2881f497ca7b440d881e10342ea8396879711ec1e58b2708fe290a538cff92411195e7c186571f1115767fc855c81d7404c16a80ea826b4d640c2813494b34c84299932694a727644c84a4981ce1042523c4371f0128c60c488bc945700940738bce944733fc2b48d0094430e9c6b74929882223044944a1d960a043a50dcf09046e370250bce631f120adc79b4a0f97e22fa427a8b02941332b4512441d82761072501c2c52c25095e9308256902b06dc856881494033aa461749f79b6a0ec24fac825067527b6357842e93cf13e42758b2a93bb305435a88ee92d325a4681454197d62e9c5f8854114d52506214843d05bd14fe4d086468a5b3a0c646833a881714fc4a0852c81d7103420580eb2bb904d686093590a6604d24edcc25285231324eac459222906c60e981cf03612216a268aa31f762b42418c88302861dac08a830688f7221424a847b148d039e073883093a70e9c6e042a1854243ca4e8c2bf26d2551a4e4c41101ce58ca4e3c6d70ac9156636a85589383445c9aa48eb884a42f44759478937316fc2de8b568c2f185c1b949b584ee0bc44d0c1ab034a075a395c2c50e55254e7fc82271661252e4a9894a9287250c27584d719750d2e0eb834b071526563b5830693031ba492e48f391e626024c5c23d1b8d26266e2823d130113a66818b2509d233ea21ec5fb218110be21e842e93033b4c76e497398a6136c625496d9896136461c443d888e10f45be48fb89ae13b462c487391f630f426b8c3e821f043c5e9452d8a7e14b4439496989b633ea4adcab1175a01bc51a4953887a111c7c944418676408c567442f9fa211042178fd892973e3c2208f96928b59a4734494399b232f24a0c87309be13e45a249399f7e10dc7e6482789d6209a497c1e727c124865c08a6517ce2e840a581c2899b0614266413182620cea48acb4d09c22d12488ca8d2a31240e5de8bd32d721fd247dc4eb09be315a479c44708663b52477c6d90dba182a473d2571ff21832467c8cf259d23867608e37032a377a273cd8f09ce10aa465c3d92c66142c1b246fd93a6331c19886fc919306a4486472381461c8a44dc58d0692226c3de48bd9032134a459c6a500c122866558ce9146a340c1ae8cf690db2f04b578bbc909726e44da431b8636262a411c4371ec513ee27d8afe901f07ac42547c1900a5b6c697479b972a2ee45d9904b14211d4e97784d28ceb4b3c3498d8e8c430034a0c45cbaa5648722e4c969214d0c8e56b8aa3064629e2263c2990c6511d67e084391cf102163a984748097021443686fb098e25ec069864502a619bc92485f9074a4c1c43684c70df6021406981cd02ae07443b188230096203c6d88890898f208c0428318874b19dc0a785c90b96270a111c6fb029e187c31287a10bcd0216111886d0ca60aac4bd86fb0c8a19bc16582cd13fe034c0e682952b7a053c04281d103aa0e9446486750ec6127c1cd86292b5e1e6c03091e71c6216343e0896d07b24ba4af743a5836222641d24243810a179a111c223048622f20cfc40f033e03ac1cb4243802e21b437d814f010a5674492866f0c7e190442b8243104619cc03089cf10da1bec33786410c7e215c4bc8017029e567404283b112fa41d413d858512da1524ade82d9116610a40588d628487032c97d824324be14dc3de804505b603240d488a08487272426393f8844722f443686fb044621b437d8017029e021405a8621117a232c1218857062e156c33c83910b22181c4be8ddd116613b40f587a28447) (ReplayFast.packedGroup 6 0x35ea4dec0c1004707bc011415d80c605724dac59919c526ce00d829b26f1093e6ec824f12ab37649304587802e26cc00b8586921b190c9de49038942551425348ff88ba4bd2475c8ff073115cea0e85728f771eec4d048dda94e5a2412743978ab60e5a465cef1046e369a26ec4dd16051d66700823504761d62464d64120511b0e57c8bab176a2e543618ba8910f07f40328024910b3d9c42fc23f1b7d209e2a49344900315242d847e1960a36823ebc27913c10a76808829c8f4b2ad49b34797949e09ec3068d068f231b643698c708e9b2f2c8e98be68d1f4a8485582550d1e132a14ec29d0a891c2608380e100c10ace1598eba844b0ea411246c5aa762c82361c1df106508c636182308c2b1b0c30a81e3145d1a5681f82ef2c2518563618231154d1816298821f2532095484b45759ca63e1a2b8c0cb035a24322a6c8eb138109364e587971972209c4e5423183d627120c6cb3b141905c60658043119100860b880210cd20edc9ab80328043023c0b880210dee06348bb865306120e6c1db83b108e6126c331824d14760a2438485dd0b4a21642f189570d0e5b84118874c849b45dc14485a510b227cc9044231a2ee2164341868913a10086047818d02e2194c1cd83b7076211cc24d866b0a9a15d414485e3087a0c24030881d04ca0a242ee91770042093453985710d2a3bc2010c12509aa1fd41188f890c2a2e9c535802117bd15d60c6854d02e20edc335849b08e60ec414485e3087a018419b91770c0a26242ba92090d2b41ccaa34605828226d4904454d831a05c41db866b0cc6126c23983b1061215348bb8605103a22e42148ea911d9181626a8a7d0fe915368bb828910b2178c2a69209096e41cc7548575131217ec26184248aeb312453c8a1f189a2cac612454d89aa1b143fc8309057e2832126c74d16d108c65ba8a5116de1e445b5418d851205c404783b1076e126c335839b031a09342ba83351ff2198c1558653029e17742d485a5046231bc8a486830d0e1dd421e854d070648243a696aa846316942d485dd02e20cd41d88ff9076e19ac331847305560c241cd814f0c0a178c42c87990cee1a0c343854f05be0aa42a6898711364bec11846058b52362c2f188590cee1a0c34382df0552102c97d81b88aeb05c4047814f0a9241f486990b918de45240dc800b001a1a1c3ba8bf311960e0cb178694849b0a240b88335011e0edc1d8849b0cd60e6c0c6824d08e60aac32985dd0bc615d4302843d103a1d3647984d114e518162f18941117220722bac171011e0edc1cd83b1093619ac19a8ff9031a4824126c289217200342a4907d21a606e41bb8473011e0c240a7860517e622e45a2824d139a43840378ad915465224569418d831a1abc144859f0b4a27bc030418d866a19ac3318653051213547fc8473011e1644184814f0bba15d43eb806110b21fd413286790d8a1e943a684d5163e241c9b9818c8faf023c538474d8ffe06940d5883b083915d62ee84d51ff211cc04782ab0612053c2a4907d058642e4302800d004e01845f982650fae1fd46b88e47040e1d342ba47d78436286c9ff8ab88f8b02b434546178bda185a0b8c2890bc617940b887c510ee023c1d847c582e2179451e417182e21a7e04783b682e3023c0b84231900200ec9d088010462217a0b8c3b10bc605c40a7833b183e250a34ac8b903722cbc55e8a39252e2ef2345cd65046e379a302d0b905860024543447b87e659d214cc0ad129905c60478170849b2c4c58d8b39167a46bc3e24171867a0edc1d8814f067605c4126900b058a04ec09882f105aa01943ff881303ae06a44b6424d8d3e05c419d83b70762053c250864f070e0e0422c824d0b4e0a6442b90730c0a1f5c36981b921a63452126c33b0c9e4bdc0dc824d25be0b7c26682950bca216423d869482e31a7c19d8309029e1a2c80582c5270e48749c383b707621284327838702e2169c442885682e30edc1d884a108b211cc443836502e226243f0468b876e0ec434588dd05330cec2508131070e0a6442b48dd829e0cec34585a70b4226b434f83b1076e41cc2b187fd10ae42e4869800b094222161c089bd2c5d1a2e34f83b7061211cc3458f848e9f16d42c088588e571d3c704469f89aa0cec1db847307620c242c8814f0d3e16842d389ad0e561284281838712aa116442b96530532181416a8679136a29f444286c326e623746a4488599a633344428cca8e57053c34f85a707da0fcc1db83b112061cac162804914621282395c69f029e0edc39583b09207053c34f83b707620b0c39547a59ae215c4723472b8676169c2d089ad026212842868563137a215a34fc33b076e0ec418492e90a26093434f87fd076e11cc9048a7d12051a7e09c813b09421cac3d2869e849b1524869907d0b6a06c42c196010bca09325bcc621297928c61c3838908b228c25a7cd49190e49946a7421b843635c2550c67f1c4d2a1e3eb84592cf9093697490b90a92002412685b494931934b0f4a418012005452447c38f86290250eca87154113ee50e84fb17d52cd659a8b4f1a612d76008880d2c3d2d5e322898a938f1b544e34b5586da1a525a2c309059e2d1255ccee7046e365a345c911100a272c55c868a969f2cd45a784f31ab92d364b08a8114492d1645c80ae96832b5c43c4b3b9676313462e84f7187d))) (q (ReplayFast.packedGroup 6 0x4040728095013e18cc31582d8813f0414040830900a61fbc19386a900fe009404f82fb0202029c0149091012a1d8c00b8251217a08ac56782190dbe08341eb8e208433014c193802901020c243f786a900fe009405390910202005c10c83d7113d08ae02984a0843327b444f420d86121fbc19386a90ec642f412880a70942227c35a842e812b4d5c44f40538612041407f807f002e053c03080950dee014c4578319045600a431f82191266143caa5883d05510256241808100fe03fc0828101029e02541f080610812114c18492cb26ae0834339852b08e60eac24d92f518ce138405383f91419138618480250846405c55f897c890702541f085e088a70c2481d860888130f8404a814f00c20c2408080ff002e143c22985d706f24e9438388b10eb10f8603f8101002e0fec1f09101045246fc4ac43e1802e0fec1f093a5195d0f86184801707f6018410f83e10812020403f810501fe518c08085750612040408293570f751026040814f00fe041407f830928c600940808017207625642d983df11d20e2c5ab95f907da13ec27043e18102053c03f810501fe0c24a31802500c2005c1fd95d50316479c1a74219829e0c2437b805319aa253c18c4095812a08649ab801707f604042ba4219802e0fec6574095829e0184040807f0612040408280ff002e0254a31897b1b221d8c029821907c214ac1ef939f03ed0866030807f0202005c1cd83ab0bb619cc2878b51274a029c92482ab115208621f0c309029e018404a80530ec6020403f810501fe3644a3186450202005c92b8483124a0de433790bd1152143c5a886e1014e49fc1f08c6707f2380a1f0c2410202020400b85910b66102426a83e114ce295c532860f14b90f8631481e521ae0f841af462997462e844978b988907053c030808100fe041407f80951b22120c35e830912f64e942a386290716092465846bd8a8a1eb407240538c8a33d4b51861f0c4a0eac0294095829e0184184810501fe01fc0408319012a08ac49986d90c7e1af204ac97d002e2e0c6ee80610722165c276809514ae183c86b8b7b102f415c4544095863225f46ee839109da005c5c1814f0b2e0404082806903ce122c40b8b7702960254550812502562e248938af69267041407f807f0102005c01486270ade143c3978025202e0b6a40bc48b0202041407f807f062a440c57a925b126615bc20e8816941b3e047c484371b85249e36d892721491eee16c82e11b6e0bdc3dd8214913f0fe444f499d85d23402397c99d013d0bbe36a82ef11e1138e0a681db09c62834095872e8aff0fcc188c6b706224bdc974857f16d64ada5bec2e105b2010c0d7958896d7151c4b883e29243248446d49c993924d524b8c58112e12d4600d800b0492231a5a5c2c304112d162269128967708f4ae18163206a0002317c547214653844d1862e8a130aac75481458a120512589c64519e9072e00581cb249506ee36f83e3229e06ea4c9c76305aa558a4c6c4732c362b3a191c323162626344c94b13944a0cbc612481783de020403f8816873f0cf458940f781ee0e7c30a49299252417a433c6d510cd2ce619e948306752cbe045804a96570c9c590c48d2a912c4e1938acf09423d92582d58f00952b860388a1295731a2435f48ff91fe075a2c4c2550a6216243cc46b9924a1ae2260c14f09823faa553c6dd22922d2cad34a938cb65a02543d0bd085d29ce19e8a718b5a0cda4b4c3bd12d233f2024c13b009128f635b8a3c94a701048a64a2d9e963d3c62a8f52926707bc5498c870916079c00b8c8f0de224cc034808100fe03fc40981d702922e1c5498c75072246743e34a0d82f643d24f7c1fd1965277e2e794e0934b56bc6884921a7f655ba3e3c32b06c1179e33785e70c7e190442b46678cce1f1a480c5832da522b695d902306725a640a147b7835e044a3c9c85d19d11d864d28b9714b60c845b246918f260c9a0b6d6cd07ed02560f3816d0e521f2c28c80950de22fba333c7b7248913ee1558ae0869b190c480413d8086030409e42b79bba2482087c4fb021d0a4e045807884c717ec305842c84370adc14941cb8612053c2a4858526de45dc85c935705a20b0c005800d26f20cfc13180170b9e00840e586530df60cd4642880d14a627bc33386770d220d3488f85b50b1e075c1ec854f0a6611cc00682ab03e2513c26a93d9093e113c42589d304361fd4516807315721d846dc421b8436485c6b8484b821a086c3cd458f88c205720e5c5490b0a4dbc869935722ee0b4416190b900164de413180170042173cb098009029e179488f8271141a163c2d48677217e1a2447789df039622b46d885c910961a2c5d6458fa6de45dc86990b900164de4138858f141b37640c18b510675163e85c800b26f2098c13890d326ae45dc16180170042584c506956f06ce0994286858e94632cc419d4263851245dc85c800b26f20b0c2a49367217e074c0e881cb0d124d1416893572af609c42ac8c6f04c60cea517c5070371286e22c893a941b0cec6eb84a493c30cec6ff82a8936b3594147c28f1af51c4e1d38a728a2314442cd89b480ef01dc389932293a31e04682942718f1273636a96a69397030408949c5874e365a498c14f277a2e34428893088cb16c42c1846489c3138423349c193821cc4748804f1af52706ad994130e62) (q (ReplayFast.packedGroup 6 0x62e61b8c211866211c616418983122fac2728bc08313136443f41878ad62e6a0bec01702ee55f44d5874c82ef005c3148a5682933d3432c8f88823703f408187af00a60ec4414883a81cb005c23240db85e60cea063c0c70a1d02a620e94c280a7023c029409fa0260182029c0531e9902565678f64810313ac74c407f8476342203ec5bf0b2e3fd2029c0a900a6039403e8e89010203fc0828251298644ea03ec0530fde025400b83fb01ca027c37e80a9066201f4040807f01fe0414080814f1026075c0ad8cd7002e25dc4d581e708fe394c9f0409f81ca02a4198807d010201fc07f81050202014c04a809f2baa053c00b8977082259cc07583772bfa158c66b814d01b6204c49691691356354c0f3847f11a61b3c62140db87720cc400b89771d1226ac0ed86f108fe5b046a98ff70d8a336c3338518815301f40728053002e25dc2b48aaa814b4d5cb3a407d81ca020403f80ff020a04040298095029e005c4bb87ef065a0cac03e8a4d1026075c3b5826b01520ee40528ae311d20f346a986fd0b7a20ccab481c10f39029602987ef029e020408280ff00fe0394196832b0612005c4bb8327012a027c08d8adf13564f1c9dc825080fb039419680530656020403f80ff020a0c243f7801712ee0c9c0a78095013e1bcc8b187850efa1dec03e80250ed61ec491086350c9a2b8c8c086810faa16f4566901307720b044d5407d802e014c4bb808100fe03fc0828101012a027c8b187850ef61df40ef817901ca0cb419583090fde0c9c0a7811b15be1bcc19f807d15c643fc0a481c9014a09c4afe80a7195229bc06d86fc814b23a46a984ad135501f63b787ef0d02410c8c2828b0482029403e83b9095e0942052c7ef0612075c18180a50c6a03ac3ea85bd0df9046e327902902b61ec414581d721fe05dc4098ae302fa2932072c08100fe03fc0828053012a027c0a78327002e25dc3f7830901ca295c08d8a610c9e40a40ad87b10516075c87f81771026298c51f817d8d02458c92783428237005c029897701ca29a452b808100fe03fc0828101012a027c0a787ef089e18dc0308271043e046c012876b125a488451f8a6322c61e143e795d1228226aa08dca57023628fc4d595d1042206da08dc01b14d21bac52b81df22c61df408d8a5d20260f345158a6306d6354a08dca5714d21bac2de88330faa354c34088e914c5039602980e503ce26aa072c095002e0fec029897701ca2e9437588c3010201fc07f81050202027c0a7832705561fbc171811b02921dac0ad807d173a0ee42428637030e354c47483c7173e2e640be86810b7a1f943ec87710f721ed41a28343096a51d420c824705220dec3a0418780a603945d287ef0236056c5ce8485012a005c1fd814f0102040403e83b90ed601fc07f8105013e25dc2cc8187173e0f343144187974a1bac0be868113561364b28411b80a6053c03f8081020a03fc0eb8189064e1fbc1848e9d00c2046c5458d5e8237020403f80ff020a014c04a809f01ca053c0eb8189173e1a044098af700d22e74ae884e304a10396040807f01fe04140298095013e053c00b89770fde0c2419786f301ca05dc0e8818910262f8c581868122c61e043be87b30ede0d0c145902906062f7431a864d029a1f548c085bd179a495c1bb95d108ad0396197808101fe04140808053012a053c00b89770fde0c240eb876b05fa0bdc0ad80e507f616644c58bc5079257445f189ab04a2135c14340e580a6020403f80950fde041407f81d702b60bdc17e814f0ed6005c197810106120fec4c580e52ba20a1a072c01712ee040408284d5042a26ac26e820d079a2f3204fc0e5013e2e4c5c4832f14a9027e0a78327002e1fbc14a88e5013d03960a783270fde039414a818b004a405c08d818711a9062e19387ef052a005c0c5809f87f60d3a04ac053029e0c9c3f7830900fe02043548025037a027c04a80e581ca0cac1988c9481cb2a6c1968a94812b027c029801712ee15a404f809500a62bc4029867f01ca08646a989ab278e45fa10cc09f01ca014c030801712ee165c04083090fde0c9c354814f14561bf44d5820d8b7a147a072c01700a625dc0308597013e0c243f78763064e1aa40a780811556335c0728a2b0dfa16f443d89aa81cb014c18487ef0ec6335c5558d53135611fc3f1409f80a61fbc193808106121aa403f814f004a06f404a839b013e2fc40728b92837b083403040e594d22e940f283090fde1d8c5ee814d002e25dc3728327055601a433f835f0f021df43bf87290f661fdc255849901ca06f4372861b0b76154c95741bd97ba29a40a685ed0bd6574422a40e588f2112cac5409f81020c2402987ef064e1aa403f814f004a025404f8ba706121fbc3b18b9d0c6e0c9c00b897700c2165c0de820d01ca2e22106cb5104920a5436e86db29c506f600b85b90b7a143c5cc80a72121039633f86eb255e202c32c86a0813f005c02989770dd6020418487ef064e1aa403f814f004a02543b1832f14d6298431b80610b2e027c2878b51014e2954848867f14ba16f48f1409f8dba16e4180828b052a295433f92af0fca1df43b89179037a0d0a04ac053064e005c014809503fe143a04ac053064e1fbc18480950a7214ac263409580a60c9c01480170a1e018402983270052020418487ef0d5201fc01280a72122) (ReplayFast.packedGroup 6 0x4ec4d080570111043601884370a92028e029808f286634f408282e1027e4de2018c0df07b20244078810d055600c42a4956f07f648244e04031821a161406f8091086e07fc9b3868d023224c401886af0d6a28c2018d36701be10dc2ac81cb01464a8c06f9367086e15640e580a715d6024449881190172043400d818f05564e1c27384410061072e048843726ce037c4988119021a4de4176833a831f072c85c4119812201e2086c10d01220cdc03c410d81be07fc08685ab18621fa4030858503fe09d41388765060e0cf437b89f10d124de400d93c8821b037c048858512920edcab7911f06de0184138920908a5037e06f808f012210dc06f8673268a152408c810d068e056616c8b4c8233014ca199378821b024421b80df0ce64d142a4805303fe0414a198d3d0f560b8459540df812201e42c2911f01be041c0f7916f01224d14ab78549076e10dc03083fb04ea0434855909124121b0a086c3090b661a2459c86f7191629cc32190bf18de0b1435184d50972043206fd3450a9216cc04884372a0a01e408c833d01be2ce208cd3450a92024403c83090b665414344956f076e10dc37b8c8b14e6190c63784d501be42fc16286a30779037e1a3872c8123024425380610122046413a84730b221284b39817c8123024421b858503fe094c06f85ab1911037e12980910dee194c08c806104e209d407080df08e610dc2c8882725c621c4ace8b1302b2095c54e818f13760e6c15b8a3b217e10a441142b7963e25e45c18319061637744be8db72a9e250401385bb239237b212bcb130dee4074ace825700a6041469e93fb0d86372ca4c834705b21a4212bd59d08e60adc1d882570732005446b425788161de412b42b79bee36c43614159886e02441298b130dee567467a811908e642ac9bc80130e5e0414660815884a70464048806104ea0c244c886890d5e5414855825308e60d944c3411980c20adc1389379001642e408c9208856f10dc030827504e2024408c8689056e16140ff89912b7a152464442b780c2024408c82b722de2ce434482712b7a45dca6e87ef2a290ade03080910d1204641388275086e07fc86982b708c624141a3889706760cf41838c310e59118e08c806104e2317c252889702b60cea15bc991112d0466029806128664de469e9357020a023c048827104ea038406f8437027e0b8415b90bf08c64cac08c4463962625fa15bc43726ae014c030943326f2023c06f81051a7a04fc1708271068e1a44775413f83fe118c447409180c209c44a4813f011e182403080910b6609c406f84730482164408782b72b99118e16c83470f550ade58f82b708ca118c86b86f317d62bfc53294950caa2e3c5b78d1b1239119641a8bda856f2c7c15b846382ee2e9c5d0834322ce2e7a15bd0d70de645845f58aff14ca1e048b89495237605343d98be1171e1b2ca8d413f9292018413880df027e4824087413f81220184138826501e23c148438dbc812316cc1ec83df12920184138827501c2037c239843707da1c04048850d027e05049c393792332280c95f95bd02b30ec4691413f84e203c4ad99209057e2702048c3ed07e6014ca199379020a014ca19808f02b2024424f813f0da6063c8cc8d7905c240f2129d5050e6d046e22c88ea81bf16140ff81ef01be046c9268baf04a646f4a53940503ae002c00990b1248642b44418d5b052a118c054411b81be0adc08d86af04ea5b344f88bba856f0adc08dc0e101be07bc21b858503fe49b40609505013602f4344883924c216dc637811b09490ade06f8507268a152443880e1086e0adca8280bd124624f485f940d13662df401489e0856f10dc06f86b502b2038428a4257ab7a05dc12b82b717a6377476f4257a6e62e0c3078b7a82b3014c04789ce81bf037c0f785850b660f7c8df80c124da030407081ef03fe55ec1f68053202650cc69e84a7093e4fec9bc93d9069a00fc4aa40df83de161492680df102a16cc2c2911f2af5037e0298a8d0b0a127c22b81ef0026037c0ac825688af014c044443788ae014c2a3858503fe4d140809367086e1adc35586b108ca267c46f82751492023c30587ef09465532232c9170bf209d455a44578a8e16140ff9367086e115c232827513e9119622b854726ce10dc9f187a488af115c2a39367086e1ac4355858503fe245c36f860b133e157c03c870b0945115e13a806088ab541c52844539122260a21bc1ff0a8e1bdc2c286ab16ba018220ec7611aa627fc4bc44098dee2d74644407d8dca01f21f0c5ab0eea182a067cbb1019e2ee48b88b94806f00b401b8d6e87af1f0448843c992560fcc0d843c780a60ec21b5c10101150d7e028870325810d3e19f84a4868719f426d8e26867f40a449f876280bf293c306805f0f2d0cb62d38ae910ad0b0688a830085234e7c025422b96f2082416781a3035208ac4278078845708ac030424982ae0bfa115c209027206a40d1814f04561eac1244287850e3f8c7b942879fc610dc7b54249829e082416781a30352010c09c822b004a231402582888457026c0a782090352068c3ff81d705920b3c107822b04f64124293945320520bf4144824792ba1282115c09b029e08243ff8279042908668ee95a70f3106fe0d781be842b0a2403085cf04f50846029828883833d5c7a9869d1ea906f611b900d2649))))) (q (q (q (ReplayFast.packedGroup 6 0x648bb41fb95263b6c75741bd8aae06f20e4c019041104be51f812f14a1063e35b88fa82f3316c985416d91ee287456640a3814628143e1404f809e00bc2ab83a70ae504ce2fb92be8213151c48487a107c5036602c936d00a64372049c6fb22bd01d600c903a80e728cc039807513f900e600b8a6680330b447c483cf02da0aac0498019089a0e9c01c401980323e1a01cc5ef0056448c5a295ab0d361a643c580390f19024e0478da6809b5354a2840398ba21ea40ed875f043605e43df85ef021207e4226803901b20d142bd8525009a154483f404d809a024c37f40d98c72052c08481f900721dcc3bb87710ed207243f2813301b215442ef857704d2171a0b6c2c31e6d05967fc8061042a239ca9441619686111421f8f9680ef010402d95f30047014c041401980324d5c6d34019859e152403b801921a642e4004818f0362008c0b085b30b6a160442c894704290586167854900ee006486990b90012063c0dc81b100460584a6596cd128e11aa0b0c077059e434c0dc86b50d5e152400c90b9001605844c7800d0012063c0d88023004201a416881fb2c02167c4d78db110b2178c4a389ad101a23bc131827b093a2b6c6aa94a882c3160cb198bff0b69006686982cf00ee008c2a482d103f6063c85c8009001a06e428183ed079201a414485a10bc61794b3595b3042a37640108947105a006414c4023a1a601dc03482cf004501de0b0802121a6063c00b80770a9242e40048ab300d20b4428789471ab6005c2a485b10b0607ec43880e507620edc1b289d508e628320b0c41300ee434c2a481fb031e058485c800902ca4b8c2d994cb0a1e251c6ad879907a505860c7807721a615241e782c305a20aac0fd8017085217242c88e131be211343d485ef0ba256440b083b30dc605b48c48a3280ef01dc117429d8042128a14ccc850cae267203bc0770bc60a7486985e50bf6063c00b8021082614cc85c8009079e0b0c16882cf072a00ac1558061002e008480988e707da0b8c1f0829907450a7603b818f00d2215c14e83171b62158c3068060862f01dc00b829d10ae00840c783170ac6183459443178b523e541f683c306ce3e1214ec0692b660a7403b80170042434c03482d1059e0c5cb488a35164a1f145d64317853a434c85c800900ee005c01083170726215c0fd85490f4216a41e782d1059e286c239806906120e8c3cd884b032a1a2a18bc29d00ee07ec2a487a1002e008442b83171276128c048429d80ee152442b856321a642e4004894710b21b4c33c81fb0f42003416882cf053a164400b85a9004201a46d88437088222e429a8b248883005c01085a909aa14d458b8b2d03d2219221bc309140e28dc1f084d5122628a21f0c8b914690a762158b5f10b108be03b8017004201a46d88165a1a60f3c1d18535146a04ac4fd4077a17200240c780690a920b0c16881fb05121a3403b850f00c2251c17683b11ff2158c19a816513aa0e6414e85450b4608ba14ec53907be27341f0416595060bb203bc54905121a340fd82c321a6063c14e90b9001600241e7802b00d20b4416782ab0826143c03080772026239c92b87010b060b8c19a860502ca16bc2a2894d13e60c2c48187d080ef1a3428789470556563c03b82e3066a31dc4a6847d2d9a129c3e840778d1a143c19d80770452510442a91be82cb05947368ab0882701a4ad943a3ab0e281a0b6c021082501de00b868d0a1e08a44a392e302da46fa028c3a300a201da14ed0f3237e0a72214d0f325d20a72209ca97144d0f4e00b85b10b060d945b643cf859e398a1d9c61d2242201a177d0932b81033602280cc849f06c41274037806e38e40158d7e840b00c405241c385de21e20b7c0b7034605ae3b5890482cf059c58a8017194a324c8b187810e522a645c7832b02de01e46cc816b00ea053464d849b194105be00b8ca500a615ac64d416b865611cc0e1930a82cf2c540b38c1d011e2e3c19a8a9903b60c2400b8ca51926560c3c087290ca608140b583b326c20b0c2b5885b02de05947368e4f1c8a39ea0b7cc6502960c240ed81c302dd0ece71b81c38256327a0b5ca99066a31940a5808f171e0c2400b8ca51926560c3c08729024a402c0e1816b08e601d464d83b3042648221d9c3b31d21081654c8c1d066a31940a58b8f03b60c2400b8ca52b061e043948205024a08f40b5420584062e3c64f812b1645059e5c782ab15322c540948205079e059c0a08e3682cf45dc804820b2016002c294825502cd0f3e10481451c6d039e2a287752d661afa050c0a101ce0f4a1dec5051b1d0ebe1d785130a16129c37b882a875f144c35986ad265a1b7a1a5c3d90b0d007600e86bc868f07943e3430b8c925542177c4eb15ad0bb602983b6856f1b74177405d80ba5982118c2310c290a06029836e81bb014c06e4031802e00c212bc043018a06a445f425383fa0eba0ffc1fd14fd067e3ed819e83bf07f44a9400f801e20c20eec3e908e9072e0f78aec836f053c0db413f8c020d2a08cc6f910ed04362a3882481bf0f544b983ce8147076c0ee81df13f1024656d8f828063024421b8031023219cc086936700a6037ca198d3d26ae04149bc90b1014604fc47c856c8233023c018410d812200c421b810d011e014c140410d8a9200c402985850826037c21b810d03de0304936808f05c2) (q (ReplayFast.packedGroup 6 0x51e070828115fa2f4c82b9167115221d45e8406d97a6297c0f2801717aa1bcc34b91790b2e1e1410687cf17921b24119814d1759007e0038147049a055400f8187181635242cb806d1a6a16f4a5a406d95a60cac258877f0ea21e043d98d490b2e0384029839b20ae495c80985d91a720ddc1c18385077251d40368b3d2c1a02ac05b81ff04c2090413d406d95a60cac258877f0fee1e143bd87351a92165c0aa8017032645b46a0875b0b66244468e85131b9a46ec93e946d00da19ea0a6c77f0fee415c92b8385029a233443e925922ce105c5684187800e093400f81870f0a1f3c0a381550de6014c136851c830f1bcc1a3908b15b1053692b83772026415c07080530f021e143d987cf0a3205344888b411a3207bcb0684c9079a464c05e92210ed631f20a6c0e10502459c0cb401f84fe051c029801f09360eda00fc147003e014c1d891151195007e126801f0b320c54003814702aa09fc0f695830f021ecc14586f3029a17640c38c0a829b038c029841106ee0edc239942915a62cf469c814d23264e3464189ff13b5007e003824d01f2051c0aa827f03da560c3c2877b05161bdc329869700a60e6c3f9835b0b72038c8488a4108220e0c00f8779068a0c541e28011123216ac6df8fc11f9e00bc30b4345a1220ee437b83d900c22a742058cd5209e1a24336401f81c610441c18a410dee014c34395af19aa007ca8a8019066d0a2e13f86f7000e03e40a3824d02aa014c0f78343062a16641a281ed0fe60d6c2dc80e320f6290420895c5136e0e0c7fe828b00c107b6184831f12be0cac56981ed14f10d6e0aa86f32b061fcc3c285bd0f9e34cc69a967915950d1637b849b0c86204403c86df061234a21a1c1ef00a60304384431584fe03e4003814700a634746018abd065650a4239887d03ce2432145c1ff153909fe1268569000e09440a38d4700a650a4136c473076d093600b8c0d01c2001c56a832b028e014c07c8d45285211cc6a58add0c8609b41268d4c84db005c431826d1a3e0a0459f416980a605a2126c1e72779051e00b8007028e2b546a28cff065623420a3c00702aa051c195824c83db191433884732af905560f681e515a5051e1268017000e560c3c187ed01f215ac6008cfd028e288c67b94290b7a11cc25c93c30c86340c3ab93bd011e079a0a3ccfd2b061dfc3fb87850f9e176413f8d03051633a48418861285213542798cfb08e6343c25c8b25030a05548a581470c861bdcb67428b8bb21dec379875b212233ec14585d921220ee43ad8cfb2bfe038400b850f00be239c10e831512de4eec0e580d9145d0c5667e9373248a343c1ad8c98851733f439a87cf006242ac34490b1164a44fc43a8c2f126a343a13fc6c924b233a43ad8cfa849b15ac55841e78c3e18943d6862720a201e433083370f32087c90441b383de0efc4178d77045d066e4e18918830f066c0c38c00833729b400384952af9061e00b8c0d14da001c07c8053030e0c24190831517ea2fe432289ff0fd20c0c60786d10516165c5fd8407041a2c1c9dd8c04830f014c0038017181a1bcc53681e501f20d843c087850e521f3c0c38c07029a11fc1ff9373024a13540d98b07291221d49c68c0f181221545fa418789360bb20a5c6df0d0e33e206bc8c513c9001e0038bfd01ae33440708017199e2a8c0c39443199a079c2b38cab050232e42cc814b20ae2b9206bc0d7030f0504093cb091cc5035e66680e101ae0a0465c81270297005c66785991546079c66488ab029a234c57286cf0745049e00b8ccf01c20a0465c859900a62a8c0f381ef0936415c03c8cc5066e16f40ad913d03ae061448a40d79956005c0c38cce800f03e413f8cd115462ff41a280e1002e333c66681e7049a33149f094730b2e1f2c3e48cd30f661ccc4ff8c6d06ce2a8c0a58017199e33340f393e10b2e334c2de954f1972215466585930de2259c2b7828119922c6c98c91930c7a10640bd902106fa0dec20d873f0336035c0938006849b2a8c66681e7068a005c667824d068632e4aa786cf13fe31b40a5836720ae33241d1c4c524ad0d0e00b8ccf06860d9e0c38caa86871764aff837710aa332c00b8ccf0de20d1407090570502332458d88750f9627fc3d9919318d909362ec8ccd01c2005c667834317360934140856b19550936666834303de005c6678cd30b2e2a8c0f38cb9049a420c2b587c919561e7c029909120f60ee41f54343802e333c66985971546079c58d9019068632e43ad8cca868b038400b8ccf1546333445581e7092a32ac82b856f198a334c2de834505022c6c27a83518b2e44f21a2c017199e16f46698aa3199a079c4108cb884ff005c13f42b595223cf415a8844862f2e94a148be885bf4d5c047860880ff01fc6f541d183a2482a167c2791e010a3e1678cab051e11cc70f428f859e2eb46558ab10656022c51a82df00c209c41498cfd043644cc147915a85bf0b3c4ad42d193e6077a167c08b2b650b0e0d183bf035220ea0cbc3512502065c9c28d4281e730bc50f8c49188e2c3405680f28533078c8d641c3843e01820c4c1c303122f8213ad5db17722ea42788bb284e709d43d241d383a609cc46e4269a6a22dac4ae411f823e050473141298c4618ac2a2411f832604a455e811f14ed04a6094812b1871098e1cd8848845f0b7c00c82da8437) (ReplayFast.packedGroup 6 0x53fc49084b91f51062e067812126a2190c31f8017029e24242d092fb014642942c180cb024610b49984123830a1d4a090c0cf002e053c37d80a30cbe5acc09181090a8e16d442b8b290316012c10f81208317022c81989268243028c2a386fb0cbe5acc2da8017029e048c06781090cf2215c30385910096158c1d88db102422ee45ca8a1103d242ec453412181461bec32f96b30a8e16d40918857019e012c2b18db10762053c5948221260e15fc02590d3002e053c85d828f02421f842248997047a35aa091c0a30cbe17d442c40cf8146033c079c6fb0cc25acc3348547029e187c3d08578819f434c37d80a30cd21984b5985470b6a0fcc1f8801700420c240a788b1171600cc169956f019e20b414780f31336048c11e879a824737242248d7281e755bc25c846f121607d2067c0cf241211b2067cf030f35030e4f2804a81471bec00b814f0bc6434c06783f307e216a42d085e70b4e00844068c8510b203cc051885713b220642ff9505002e1bec2f3808b08e60c240308215202654a46d8879b131225a2051c0f3002e053c06785a10b4e203442c85e30df6179c0108c8507e2028c2b280612026030c8e6839308c252440f885cb045e0cda061c56521a6030c05d8995066e0b0c44081231436017a079c0170bc61bec06785e70042022c1f880a3105a03ac6d88017004216840a786fb0b4e32140458473101a21642d483f321a6178c030827704ea215ca1585ff2aee095c8e6818b028a142453a88b901e5095e00b80bb0f36095c4c48d15140109d60308789029e16842d3880d10b2426411083370317053c1178121822602ec1df40cfa1a6178c37d8017019621bc97d80cf06120084452812119aa251c5c684730316149c974856312ae441c6d88cb510d22624147418b819e005c437812100c2229401080a321a608a4392942b066a05c475495b3031504860908b8d08e6033c45280170bc61bec030826d0e4a008486995b324121e6a136c6d9002e4bec065852725d2255c33b9505118e09ec021892a8243033c452801700420c2486985e310b2264431f86412ade2cdc9048274819f005c43785e30df60482051c5e30df6005c051886f019e04864928cd5114a012a067c01701464bec43785e30df6473c8698021114a048452c88f1054e0adc34a867700c22a749748395019d04862f186fb239e005c19a80610552048433b86410e4904868e7833505520184162802125d24c9c09086d90c86198c1cb8263121e495c450412180c2226c81f860d02ca033e6d89209175628445d88ba907762e52051c5e30df6473c8698017029e0fcc1f885a90b42179c2d388570042203442c808b01460cd4030889b212a033c06180bb004a0a6c0908b54819f0b1419a91cf0c42213427388b92b6613a44ad8daa8147005c2f186fb0bce00842d0814f0b4e022c40688590b52434c2c8826d239a188452c9025014656cc90480ce84db005c0a785a10b4e203442c86fb190a178c2f38021239e215c2d483f107e6030c05d833705d6159424f8459071e0db4012829f213d09860a78310849b1adc1f18190848312ec47f423386e644943c685210fb904fe36c813f060507d6628898283c708bc170833528c9072e07181cb2c1906ce17e82f50095061e18c9625064d01fe20187270911007e0d98053286634f4080814f03de0c2400f807f26ae061c58e85831fd21eaca024187802e10742d9407f80fe007c0c381b300a604040f7830903c6570403b82ef00ae23040698f6083c7178403fc01f0366014c080830900b2570403f8e6104764f2c7678de12bfa3a8200fc1b300a6005c00f89770ad607d2036c26503fd007e00f81b30612014c0c386450e3200fc08081e300da06e20ffc8b9000d01b618480530c8a1c6401f88371a7a0fb441688c900da109c46d84b91f7a39d421c8e2883c7014c32287190082182200fc1b30612014c0c386450e3200fc41b80410202053c1fc81ff03c61d8c24f801f1175078e18480530c8a1c64020803f1a7a03fc08081ef1bb2449cb1292490ce6078c106d5fd12b107fe02986450e32010401f80091a7a03fc08081ef13fe449cb4f81ff2baa0b842738a89041a162c1f1420d80a60da45278b7326b659d20ffcdd901a5061e0c381b300a615ac85d401f8876007c44841ed8b6635d467a41e383de127c464927b0842061447f406d8a0601b200fc487003e12a20d9c1b303de1c220d9c14f002e0c2406080bd016e06cc0f1876b0ff6034c36e850f12ee354c01885992989078e0d980c103c6434ca6281870b3225e20f1c1b31b0d071ea848c410b3631820d9c0c103de053c0e381e30366019400b83091b6209f4869853b116a217a0d9c0b7017a03f40ff88130992158c48281b31b62054c18641e386124e2c13e41c781fa071c05b870d03fd071e03283b0830f005c554801706560c4c547416182c2398a0b9c3a103ed05563d39030829b22cc0eb414784ca001a038c07103c61f2c3e687290e3e05cc0e3829880db232424f401f863e34ea003c00701f2007c5ac8bd314be079400b8bd50de645843c287cf04662eb40368bbd1066147440b8bc880db005c5ea8a5f17a607948b087850f9e08cc5d6805300da2f6437980e105022bf40a38bc9285e083428e967717ae164423988a917a21bdc408884300f21a9c31287ad1345))) (q (ReplayFast.packedGroup 6 0x156200ec3270fde0c2400e80df02a204ec60a82f905b64ddc16c413b829e07bc0bf855904ae13240dc813b036d054600b801d005200c4287401d829e1fbc18481510a0a26340ab9029094202f438d830104920bfc3268649263a376400e83be817b069c05e80b702d5055e18487ef02a2053c14b8157033e09ac2ba419f8fde053c1848151052e055c1348505060a376416483090ec6067a134c3090fde0544282898d0c9e219c25082cb1c41055e0d380bd016e13243b588d882a3053c0f7817f0d824774a8e8157060a0c0c9b181b902a213220abc14f02ae18ea12bc009002605443fd424f89da2af210cc6f90d0e441c82d80670dbd030e10c80c28497014c03c42239632088c5228b3328520cac57d4223ab3e2cca061c5cd0df657c48268061116e404c1c1858304d2242436c86450756030a10cc017004257c2100c80d2d9907d65849373161d07665b0937316dd073e2e985d704ca03e41bc89c30a8e277a0e1c12b025a2c2a02ac05500ae14fa0ddc013097906b65b2859916e106ae10e84228327265419b41838db2190c1cb417388b223f208ec6f7019e441a00ec01d00c1006e163833d058e17e431286610dee080400d82eb00c2069407095af04f61a24a97858880370a9408e801b15dd035e8619060801b17e400685290c56152c06b93631ff60a9c00d825502e6141c97d895882e714a47fe801b02e606e41fa92fa82e70f5428395a70b2a0a2206bc18323c2003431580cf0bf22ce41cf828900c209c40258763168e0a92006c0cf0bf2035c9f186310596003414a859c801b033c2fc82890df2035c0b98631059608043d086ad0dbe4f8c0c9800d05521be435686df0c9e416c067819f931a1284710400d801a0054041804a83270be42b08229002a1ef20b9cab926c606e206bc2890df2033c06b91dd0be22ae49b1890b125605cc96392cf22260b1c00d8aef168e085403c8ff92aa505ce06b82890df22ae49b1890b0bf208048ee80e7019e18c4163817183860c1206bc5f904020a243d086f9019e1ab40d693e30c621b7c06b82fb052e0be4491952b0096015401e802481af06b40d385070df2035c025803d27f22a9206fc6b70d621aac2a380670dbe2164a6580df037205c42fc9363034a42c414241718d561ac403386df0a8e216413986b702e6037e35586b100ce1b7c42c85470376532a033c54701be05c49a286b700ce05ce0dc820f2ce905c60678547029e168c47784a102e63e0a033c0df0be6053c35b80cf00ce06a40d1804302e203f448280c102de1304971865082e3019c0cf92b925b205cc0a785470d6e033c34b819302e2168c61888ef1fda12840d5417180ce067c95c92d902e6037c2a386b7019e1a5c0c9934502e247849b18e850355019e36e854701be073c9a286ab0d62033c03381d38a1e062c030406783a6040435b8067002a151c06f81cf268a47842f986dd019e4124030850f043a0aa416b863083a7037c14441cf81be06ee0608288833f17cc36e814f0d6e263c7fe95f90b06157c32591e903720fc44944173819e053c0b985470b4623bc567417381be17cc0a785470d6e4d148f0819f0abe57e40dd81b91fca290c1078172837711cc067848d114a0eda0cfc473019e0eb424640df8be61b740a785470b3e0464477814f0b3e16a400b85470d561ac435b80cf09420eb40cf8adb01bd067e0a7898f2c9615340e78b7281bf037c9288fa8819f189406786ab029e067c2cf880d10b1067e067814f0d561adc30f86250c4e1bdc34b8193033e268c36f81bb2b5e1d5c3208851133e57e4151898f24a206ac48d840283573e3c7c58f7d09fe3ce20cfc0cf029e1adc30f86250c4e06943f8828303de532c06092a3033e0614b1741a584ca03e43d6419f80165212067c61f0c4a189c37b814f019e1a248f0819f0cd2197c0dd83a50f5a11a4a6c8283110607bc127419f8dee033c55c850723c21a240cf809b205e11a44d18078833f033c921862723c21a240cf8fed110611a44f8419f819e187c0c18689029e1894a02819f13461eb43d08284833f033c8f0814f0c4a5a8c125880c819f033c312861f029e0762067c1ab033e189c30f80cf034a37640d881ef071601e495a81871c5906ae37b86270c4a187c06781a503721ab40a7830f0375069610781a5019e053c3128627110616244ac41a5a6c6033c313864323ba19140d281ab25ba51a40ea81d312b1033e0fa81a90086189c067828901fa48420fac223206608640fa819f029e187c31286f700c201e43d6865f0dbe1e64356909500cd088e0fa814f0c3e189410c801700c21eb42874219819e0a220fac19f029e187c31286270dee4b0c9df809b0f5a14c434281bb043201e4283902e83cf21cc173419f8cd2198437b814f0c3e1894313819f0416079c0fa87ad1132021a110c337043e143a0fac1e70c4e1894105819f0cd24b0c04341e78c4e1894105819f0cd238820cfc19f00c2023c4548669029e079a0cfc6690cc21bdc82d814f0c3e18943138337290e056c3ae90230f5a363c36f89f3060d062e3eb833a824711cc339848c8243249466a41098de2520475140cf8446028e0a780a3019e048430f859f0d560422090c0cf0146151c00b814f02424d4485289092d2a18fc32086430b06168406592fb024610b40c581f52b8a067c81783b683eb) (q (ReplayFast.packedGroup 6 0x5ea013c0590046009c35b81fd06220f6445882cf02d6177400b808b0bca28f42d0839b0ca61c1c2a78e1482d71adc1ef87910499000e819805301b24e9401081b90316000c1118abb11c206e43954003a0660b3c2a383f70006160c2e2816a831740cc0298f450042151c1ec83650b064cfc48082b70b69000e81980d900a600849d282d70bf2016401180271e8a4d0c1cd81fd0a8e0f643ef83f70b0657e42d7854f0bba4d3c15593a50736398c70484671c5e065470a84490662000a06bc6ab00b21ac44f280d721861adc2a3808b002e2a9c0c5834e8333066425380df00a6032c16f872a8333053c334865f092e35d20bdc14f0a8e4ba42da8b6b25fd057eab395f8815b2fa415380ad141e2fc4581815f17da005c50c880f238207140ce87c882bf02b45f882a703d22c0a056c2a716060b1c0568bed054e2c0c0af87d307dd057e3c39163174902b61538b03015a2f1427991ab174902b600b8a19054e2c0c05681e116222f3406a91f90e3a1c7c39987cd049e2f8c26e817b0a2e1cf40af8198854f2e9415382c117e10a9e1658be3174a0a9c26b8bd685970b2400b801d09220c5a164c0610512173c10c42c789de2f5a160cbd717d2496c53442a7a3562fa20afc15f14d1093e2d485012c3901fe5d28be9141e46aa00fc07f15862a7c00f926f2355007e561807f1592093c1538a9f1586413c00f8a5a83d3078427a859706a21b348be407f83d22abc54f807f158a2af4561885d08a2440c0068222854f01fc56295e713f907a656181e9158e01fc5628a9f054e088c8b187850f9e1bb455e42a7958600340f4848928522a7a0f4c1e9019e003456186f7157a2a7c8838ac109ae413a0f4c22315862af4277807f158a21ac8ab89fd023e15bc20190d7153d01fe0f48309054e2b0c54f8abd00fe0b0456484ed21ad0b0620e81e9953e2b0c37a801713fa44cc3c287cf03d24a4215bc6f900c222dc1d582d1009507a6244847315862a7c89987850f9e21f41538a9f15861bd400b89fd03d221ac16082b70a350b0632196df0df6204435386250e750ade1278ac8854f005c0458aaf2ade11cc561957d153d07ae2f188590aca25c20c4ca1317822f1c0c48bbf03d619f43d140db81b635d2152cd6505474ca46bd429f89fa2ab4488429b8c4a2d7214cc6f710a503961fb83f901ca143214bc14103de4842147c65f0cca32020a3c14700c1047e08f82228517126c19e4285872a126c1cc42338c8a1fea077c5cf0b9a03ba038c49500e24c6a0c1c6f7149e060c4f7959c810f4fe404340898cb208ca011c02301110a060208c7300b2115a0e7c1cf094d09feab387de82e31aac0b8424b8042005c2d989cb00a6005c2fe83f707be46fc29782ed076257e495f834300c2099480580071312049e087893881cb16a414480918d6a1adc03389cf0d6e19cc07280670d6a5acc7a687ef0c9e0242072c0671e9a1adc0728549024e30545a6412780621fbc3278adb00f20404a2d40e59e9a053c0728f4d0d6e0a02072c9ad0fdd019e1258f4d029e1adc07285a30b56322425089dd00cd039600b92e310e200c4357840f1e9a0074285847300a6053c35a86b709aa0ec413f916f050a128458981270a6e15244b580e50b060e6400a94a4824f050444990d7024d0a167a686b708be0a0660a806684ff014c1d880171e9a007435a86b72a2e09fcace845f182a29f4191427f802e3d3400e931524d61abc35a86b709420de467a8cc1134a160c9e0890484eb014c1c083b084e716cc3228d75162501ce519807315c2296a136c3d52cda130c347881a84d30404427406780ce0c9a124c1c71f0d091e436821dad722fac27b8bd281cf0f6c07341b799c20cf20d3ce63241211520cfc8cf045d05fe1f395ae82d705ac3c885af02e31ac436f416b8b5222c20abc0311e8a4d0a0a8d4b713d5042609584ef021104ee01a802f0076358207bd675006207da07ac043202e221a076c3f12b9e20a448240e79576088a05ac0b50612039c81d804b05f20c9c828895c81cf02d416480e71bb20c24076804b060a4d5c1e040ed861202d416482cb05f2257453e825081cf02d414b82cb061201148248061217214a42e786a5277e09ec17c82f7043a1ec44ae892301760274b1b8d52816b0c2405a80d1802e08ac104938b05b502d61849029016a3764023820f039a005c0e881b3048d02d6184800d2c4a0c0c36a86dd030e02d416d854b18c502d6030937722bd021681483990abe0b02040d6d914d60cbc5d3400d86120034067801d016a019e5898318803b003418480cf19ea1904339847306f22494589801d0dee018420e8289063225f400f8935170637748838591006203b4040850f0aba16f45bd401d803a16ac2d1800d019e0c240a78c88803b141c00680cf0dee0c2435c400d86121fbc00683270a0e053ca27806704ae204c3d892a301763fac0dc8e9d060605c4166828910ae591a006c01d0512039c193814f0fde1be409d800d0d5e167c2d28b30801b039c18485050fde263426a801d0462354c04289ab04a202c428b87cd0e3e03dc07a80d100d201e4250815b2052248c1de800d1ac5039e193801d029e1fbc184806700c20a2437c85cf0dbe1a0c0a886c1001a18ac180821f01cd054603386f90b9e1b7c4a18171043e09b47f5413b8bc61faa033d1dd00ce) (ReplayFast.packedGroup 6 0x35a06ccbd515fa2f6452f8bd10dd6076c0d040d7802e092c1ef801100a60edc1d895cb03fd032628680af81ae005c2d980530022086c18480310b220ec41db8473015e0fb41f9806104ca404c00380c92412275412c89b5047a200a064c0d9120d02be00b85b300a600441db84730762035c8df821b04960c240648945015d035e02983b1032e005c2d980530022086c26a824b237e043c064d20900c21d2c03280d704ca0a1400dc161000d004606486ab0d6e1ac40298031002e006c1da855b00222a9c4d181d28023053c2d1801102520cf200dc0c9029e1aac35885470cd2006c06d85a301d20cf206dc01701b5006e33480c90d6e1aac35880530062005c00d8aa703a5006e334814f00361aac35885470b4603a419c87e9191903a6014860b094103262a38017029e03248df83df171618b206cd37302ed032600b862e818b044c45c40bb8ab2024443340b7802e124a05ac547021a16ba050c0a10759009e01382b4814b0f640658364804f009c15d817a8143000c1d8409b900a0a7c1eb40998a92320204bc06104ca005c014850f01d61ff40cf81fe80ab023410e805517a613645e8814705910156046821d09aa13ac26f8be10d0e06147fe82c903de018407081d700aa033c637405594ca2e840568491026e2f6c22e815b00a90236046809709f22f4a04bcaff011b0f646ca4087942e2d2c15f4083819e0552035c09d019901563f7833b1ec9003e007808d00d6010c9c98097029e068c0d480870a4e14c4320907d190a0154041952b01320b0c2b18192813314cc86081a9034609a40a781af076a271cab788c5085e12e41df88f5185d020e0ea811124220cd4041815d118a271a02ac641035e068c0d4804300a9021e04b808d00d606bc0d181a90086021c32180558512053c02a962c810f068c021808d012e003c0d783630352053c04392a3016e018413280e1000e405c0eb816f013205744638ae7026a10ba007c1a9011a010c16980cf2c9e1984908833700ba003a046c33d029e06bc0d180430272021c95180b709923a0c46c4087851201ae04b804300d622b404b806b010e0b4c39c4087829e06a4917815b2a560b0a035c1a9008601ac9088143014a021caf7806b0679021e051833c80d7005c0d181a9012e053c16981390136021c010808d058620ec0358392811b028c567814f035e010c046858325be0284833408d826a02347d44087810e4d345674087802e08ac0218086813704e416981a30352010c9c98097029e02ec1df88c5029e026c05185a10b4e14b204dc14f269a3a0c0a64097812e026c05a84a10cd6110a05ac28901fa0a240a780b70202025c021829705864e9a04dc0970136128433480b50042127a05ac14f035e068c02192a3006216cc971816f120a4524a29850e8137005c051829c812f06bc04b805500c2026c253866b0512028c8af409b829e010c04b85b7035e015404d80b4812f068c0d4804303ae025c08b88b2816b402c010825a812f010c0d18905035254ac0eb814f012e0d3423884a7004202d43ff83c1050502d604b968b08e1025e02181a3272606a4a95814f0586075c04b9491066d025e13b82d4811b04d42664045a1a6005c02280c50192025c04e93f910de082400c80e9011a0aac11585dd0f4e497c22186d72716412403082150a4e08a47a2807912ca03640ad8571016a3d547a98f570c0605aa06cc9f709490316104801901d2036406240e9829e1bec051824281b302342d4850727161b02062c061209214ac2938017045608249c5822f21a6023405d8019008a0f043d380c5009609ac92f80d1272e0aa2068c2570f61031600c804501b201a4869938b008a08ac01180e904ae248c3f78e59136207045a78ad8813309dc462892c811b011400b80c5012e473404c808d04120064068904900c2085429385cf045207c48f3416b87ca148c1ba40ef8dee0a6a075c6b104fd03660e681d0809f08dc0274055839a015200ec017003902a600481ba814b005c0774033803200ca041c0a92421018e3398b4c80b3018c129405583aa130201fc57d1455000e02c80d905be02940c4805901b2000c9ab85e300c200fc0298b47118e16147a28255010601541d588b70bca053c047847301d622bc2f38497087a055e1238939103903ae029803f0106015c06c808f015a03ac19387ef052a0bfa075c03f010601545a3808f00d211cc90280eb0942524c14382d908b6226a02cc0a500a6000c9ab818900d2023c2f185e50756018445b8059168e053c23982e102ae22bc49295af092e2fcc18c881e82af0b84056832711f22d9c5058b610dde170a075ca1517362f4c5e486ef26e1016616f80a50756062400193570bca178c2ee839b011e01648198157024238bc12880eb089a05aa0c4c28902020812052c08b00620dac052417b85620af4719416b9ed23b447cf855502f503ae11d8e3881af0f0c07540279cf63d0c15782b48007023c013800300c20844045803101fe073c13d4027804e005c0a780030a8e022c45183ab04c207ac16f865f0332151c30385910b6a4b442c195fb06ca0622013c017029e000c2a385a90b42022c2f285e30756559c1968857101a1002001c2cf004e05ac35886ab04fe000c1f180d682f708ec69395c282d7009c81982cf0a8e05ac2c185af002e000c045416b87ee)))) (q (q (ReplayFast.packedGroup 6 0x2d43a580ed2ce9006e008807b067603c4047821b00360aac4f484a7096501ee00d82ab0106005c01880110052143c109821b011e03c418483351ff202bc04b8c6f132246fc03d8b1f0966089421884a9079622341a0835909ea274204bc017005202bc018850f00360cd4041821b011e005c329806104ca053c00380bd0a66153c8df92e310aa01841328007055600c404b811321a204ec3898989239223ca05ec2290c8e08bc33a88b8815f1e444d1401b802e00c4014850f066e0bcc00d8171091d006e0308265015e006c05780110436005c01880290a1e0cdc17580831cc63aa40308265011e07fc2028db114ea070c00340af8282020e03080e1011e0dbc0f7801100c2038400b80310052143c971942b03ae06040c296330b66478406f88710436023c1848709105a003c1ce80c7010e078c0f3402980c203840a7808f002e020c0f7836f0b662a9c0148709017a0cda041c21b00c209e404792090b72023c18495b3002e00e40088591172a56b457c40738d5603ba026c289029e01cc06780c50bc60132039c0cf0dee053c04180af0bc6028c2d2859f043215647f289190116178c030807319f227241c68a4f153901ce1b280731b4d0316a2885a50b3e0802057c5a9010501be65c806f015e2ef4195801e815f34743c9942880df0184132800705122ef400f8265000e28e40378cb9065607944cc8d1d22661e1439080af018654b469040af9472410468b40998ec6127a03ec011265901a606788b080730a245d18bd517ce00e4245806922062c02034c03900d2007492d8bee80d301f402a84ed09de2f0c5f78069160101f6363803880d300e45f380c1003a07bc2838fe5020e06e45d18069024a512cb32406da4ae0182033c011004100ae2c68722802300ac00b806725fa02bc00880530b2201e4239806d0db21b4c36d8099018a13541f683f30e02240c06485030d2601f41328007104609f44d590d702ed01f626a807908e6120432e89b91d322fac5ad807d171d03261a180e4818b014c0578017005601b4008807900ce1b4c48186d901324bf41a1806104ca09f4093800680db014c008807900ce005c015852f07be02bc1d880c900da03141f880bf28f20e244d440c580a645bc48184ce80db032402980af01ae0ec42a4801100f200ac00b806725fa0f7c2c895cb018a12841c0944101ba07bc030938700d9032602980af002201e4015806707da0fcc8b7890309a6032206bc053002201e40338017005614bc1ef91bf015e16bc2c180d901ae4ddc86983f7137a143206cc053076203640b9947881b302bc02983f322de240c45e40d780a602bc1d88017005653842d785832122004403c806725fa0f7c8df859102360314064c3430a190316029801707ee02ac06080c5000e099424080d90159019e015801100a6005c03c80670a8e0a3a033c053015e0ec4008837900f2126c00b802b07be00c41a18067015e00c400b83ed096e143a033c0170a1e018488a826522ce001c2128197127100ae015814f0dee02bc2d185ab0022005c4288c8903361e44b0f8060805700ac06480ae8057004402980790022019c2508473163e02bc2d185ab0b22053c01591492ce6035c06d83c7070e15143ba80e70616050445c832281cf005c0b6898527c203ea06bc0d70056053c0088067094202bc2d185ab00621d8c06d83c7070e27cc1438545000e0a8418582651325036e029890281af014c481801100ce00ac8a48031078e0a1c003826525b6005c287402b8022019c25080af0b4616ac0a788ef089e014c01880170f221ac40b880e9028218c42fb85f92052398c60b8f531b323d3c7998f13005610d408581f9000e0994122943706be3d22057c0af002e014c1db83b10a8e1e446ba94cb07c62e12057c01100a601e400880170b66019c05786f70ab219ba057c4a104ea11cc2c8817d002e16cc008847300ce014c13e80170b22152486993890b6206e42c18b1f015e25dc4d593e10df902be0dc80e68023035c0578053043600c400b80db0b56168c00886b507620b44030850f04ca00a40038141034e398c904812d025d004605780db0b4616ac0a78053002200c400b914905da0ec40758299036e0cec48184a106160e1c2a240eb93e6143a06dc053076e02bc06d80310022035c075810d13fe086c06380af0062004406b80db01d6043401489ff023a1284b398473002e4b8c029821b0612545c9c38647058a4cfca48906104ca001c4818365099626245e0840b1b59047605780db0062004406b80eb021a27fc01480170d6a074a086c309067a2c7c37b85ad18de11cc0a084d5081e047c7318b0926e60d640b387850e6a4ec459e81f5025a292a075c01710e2035c05780530022086c18486af0d0e0edc23980eb05161094205893906821fd2075c0af01b627fc357868701ae004410d80310816031ca8b846681b702bc01883370052014c00b83b11ff2143a06bc011015e01840708017019221c401891e103de086c18480d701b6031c37b81e3023a29cc1c584731d5221cc0ec40c7802e031a06dc05303de036a06bc05303de035c06dc00f0e11035e0578011043600c400b80d7018f1d2c06340d780a60044057806104ca001c0708017019221c401891e103de086c0f1811d066e2a2c3fc40c980a655fa057c0170b660d0c06480af0e8a) (q (ReplayFast.packedGroup 6 0x841d5804b004e4ba4032828500c6269c2f185e512ae152413e88590cf211cc2c885410fce26aa031c02900b6009c97b80090042017497483ab00960194142819113aa269c23980170e9e152413e815680b7002402e958f00b6012a02fc02100be003c0a0405f80420174004800322ee017c031804b0052009c9748065050a275423983271cba23e40c6406380ba0024582405f805222c202ec0210006017c2e68063149e158c00485e51ff20cfc2a48021002e053c416815f00ca4184a1c806900b9018e004804a80bf179401383830b9a053c061809f02be009c01485830b6a1524004805d84fa00240a480ac8053053c00485a50df2167c01485cd00b6012c03289f313c5016e00180208053008400480290006012a014c0210b4a269c4f988588043053c004805d004200a424b8009001a0252014c021016a005c01385e30052016c02f92e90012053c2f29357010a06c4b00815f05c2018a042c05b016a005c014904d21b9017eae2940680b70edc05a4029816a009c974800900ba016a010c05d016a009c004802125d200a402dc39900b601e2014c0b50042053c00480290a52151c4848027002e032c0048961166a144c0424029816a009c01085b50b06027a010c0b50bc6053c00486f9092e04640148383166e473c010935702b100a62f181190df2017405a8027002e002403c805b073214cc2af96cd029600a402f405d816a053c1c3805d0bc61d52042c94b0166383a02fc0a500dd017602e93570041017605a802725ee002420a819100ba0b8400b8a7a80bb002405a802725ee10540c88062804f17942f185a10b4e053c00480a1018a017c10580272bfa158c0328ff900ba24fc0429601064e0fc471740278b42169c0a780c500be17942f180a10012012c1d58027239e215c49b8acf0459009e050800900960eac2d085a7002e053c062805f0bca178c2d4853d041618cc06383870c1615142ff8a7b182e009c1748a091ec9031e050800900960eac2d085a7029e031402f85e50bc616a429e820b07360f6406480270ece031a064c0170012028402583ab14f5031605085e50bc6169c00b8009018a012c1d5939f0192473cab38a7b05b9032600b85a70b420314004804b029e02841d58909273e16a40c88a7b05c1031e2e080ad0e6207ea062c0a10bca178c2d085a7029e00242b181df1ff2151449f85f505b24e2411740bd864e3d3205ac017015f0024149405f8012125c4588b26809b398448f4049805e0dca01fc0390b2e381a015c2410855003e9f2800f03de018438480e100bd003e01f800f035200ac14493e5009a018201fd3e50512012402580651ff20184afe803f00d2128481485e92ce901a610f85cf07ce589404981210a8e24fa026c27700950126805806105120124162804d0012024a026c009041a04c2024c009012d00ae03093e500be00fc144826501f2173c024806908be075c0c2818124c2129c99a804d213e00ac0b28257077e04fa034c45903ae06140c089a104ca03e424d838907020efcb1783d1064e28b2024c1d703024f940258ff900ca0efc09f817f094100fe230849f27ca55ac14484610222163c03081b300964454057803f008e012425083e7012601a433740afa7ca55ac144806104ca03e406180ae80bf099407c81a90346010c80b883b03ae009426487af08c2027410a89f700bd02be23084a08047008c6b340a3801209ac12d408b81163d3204bc093067901ee138807a811708fc6d34083ab8e08e4a8a407b8012096a03ac39d07622842011c02300ea369a011c009011e0a8a009c0172625002e009800b004501c630f81a50f31019e00c833c8067275c6df4029950e10bc08b81608043002403c401b97522e545088bb906ba2eaa004c0090512006c10d800900ce022c628401b80520084001801b00ce11cc184803300aa261a019c47306121e3c65a401b8042000c03d82ab0052086c1ec801b1b7a3b3463f94110e91006e010808300f60cd42d4802108e60024184889d1c0e006c65a803328521b9c0388a56806729945d089811701006e2d4807b004211cc70380090462178c4c88679066a0c242c8849b1476006c5328ba12bd6229c374844b02f100867c1807b012e00cc32982ab0052086c2ee80a3004201546de8ecd07521342010c07b00660024010956f1751028e03d8097014600a42f2814f0b5216842d38c8505a606e40878f84812f0c24047869f11c655bc65a407b80ce01ec04b88e31f05025e03d85e30bca29c4ab3866101e620fa03dc0670052086c239807b10b2020c0518669012e0afc0dc817515e5025e18488ed2cea551c1a4860126d1020e03384a680f7198cb4584a48053178c014800900ce022c0df821b2cea09ac904807a80530024033808b043600a4904808b00f7135403d402984d600a4051821b2ce900a603380090116135410d8029241201ee18495b32bb500a62f2833b05e65acc10d814f067a1d2c0308d150a8e2d2200dc4ed1c4d005600781408013002400d8017006200a428780610442158460a91be8013006c00b80310052086c00496cd08f616ca004c017006200a4287942b0036020c03080e1011e1b5436c894705e6074c4d180090026005419b863f12ea45bc1aa82a90a7e08ba00dc0110052005c018850f00f60cec00d958f05e2053c10d90910b06) (ReplayFast.packedGroup 6 0x14c410f87e90ec9010601a806104ca03e400180791e9a129c02086252bae197cb5e80710632087c3b14041806a000c03c89bb094d00fe00180790022168c2d5803f08ee575c170403f80c2099407c86f700e625aa01ac06101c2000c00980011e9a002c00b80350b22004413e85b307b20dbc01f81e5065e52d42dd92171b4d00fe0018b9515ee51bc510812b112900d60008f4d002e0094022800300c203841b78f4d00020094009800b0056165c05c80bf01020e4401a8ba700fe0c8411981ab16e900d600980011e9a000c192832b2b7a30ac0d58ce4802700047a68017006a004c01f85b3008a009201fc013006a00047a68017083a00fc012880121a602442c18364807f3d3401a803380661072009c03500023d3400b803f00260104022c35306561442020d3771f0d00fe107800326ee00d47a6800b1aa6166444289bf015900f6018831d009d00d60008f4d0072058c73180390006007c10780470bd24e0c01a93011f123f9c0178f4d047e3d3452380888073000c6d340018002007e00195b28003003400040138026189c8284013817633d2006c0030115000607880210002004c38a87950092007c7a6801d07b2003401c83dd00d60d5a01ccf4d003a004404889e71f0900ce2cc800a803f004c1ec8017069616cc7c3401381e21c44010400d800609f403c84731c6203dc001827d00163d340068a6b0b2e03c40608013003e36fc7678055074e2cec7e581af1cf100ae01280031c120a9412f94c8804b000c01940238736000c00b956f073a0a34011864529b602a41398025149e158c0e5822703060ebc04d878e804b008c00b839b00060e7413986450152536c329828d01c63f14171876301a6098c206956b02a6149c298854f0baa02741338025019a010ca3795bd1442107c15c87430e8e401c3b6833302c60184287826504da42ac10b84090a86071c6c640238736000c253956e8007023c080800300ee03da001c003020a03fc0298d3d004600e481d939f2b8214acb64805700565c4a001c02300064e9401cc10101ed000e1ce810100a619cc091800307fa202402640238046014c590402380a6005c0118b530072159c056402380a604045a9839d004601dc4b682d480470e7403b85e08043008401e800b004600446df803f1b3a0c643f7859712a20e4201fc021007a008c0088dbf00160cdc1558019008235fa011c021007a002c01f80090046072419b8dbf1afe0aac020c5990e6100fe010803d2176367201ec053011e3a4a010c0211b4e023c0298105020203dc9ab939f05020bbc2ba85290a860b9201ac14f137a258c1b740218042040481d80f680430b8c07895b31b4e00bc01088cb1de200c638793248043001400b802100124144013c3fb04b500866d395b3000a022c8288f4d002e03c475d8b3b1cc600847f082f9022a009c0188d75027a59d2013c14f1f0e095c12f8e0909920512010c017036a0f640a0800d11620922002c2e3002e001462895b30042028c5408149036a28941ec8b1304e60922002c2e32b663e2401080270ca600d480582eb14fa285c0028f36806b009c00b86731626022c2399177007e3e1a013c33d017900866d395b31de206f4329833d0291002e00580270012096c005801700720084080826b2411009e0058017007209f4080802181ee002e00b8039006a002c9ab808a801700d400b803900160404045400b802e00e4030803500820384013803d020a4e7c140800b00ee014c177802106f214a413d925718ce12fc678403d802e00e40308035007901069d2938b007b020c1388574806b005c03080390012023c0e4857504e2232a014c0f10c21009e0148017007225dc01a80090022009a01ac035007a019c12d403d8d7636cc8248e08806b018413880351dd64e7ca8a403580c209c40478067241100a600b803912ee00a401a81f700ce3d3201ac017007225dc01a81c91e9900d6080802900c201149044029801200c42a48e2f020209f2013c0b7002e25dcaa4401b8052009c00b801b007a56ca00dc041007600d400d80610b9e514401485dd009609c477892ed04de166c02d405d84b609c4778405b86fe2fac7458ba6807b00f41cd914d0739012e00d802904b50116138825a80833aec014c04500c2006c01380290032025a014c01b004e173ca2880931c1200a41f48deb0082196c4df88891e5e152c10792d103ba2adc18d40418036009c0148deb1c120fa404980ad046a217c140905280533824014826b1c9a00d600d8f868053009c00d8e09006a00a41cd83710f1a1c14148854b00823f3c7b38a851e0d0106013801b00960a442a58e09006a00a41cd83710f1a1c1404983c104ba3d346a983f900823cb45428ee2808340ec02080a701a21fba014c01b0126005c0148b531ece097478b826b165d00a600d8017074e0e74529804b1b7e09ac12e95b4804f006c0fb4021873657cc1ce401b80360084036401b803600841d68017015e006e001801b00420e7200dc01b0012022a00dc00900f211cc01083b1002e01d400d85a90f35006e5d580d5002e053c0048ba90162006c5ca8497015a1bbc8c8402180ba00a4010800900be0aac02d839b004e0eac97b92e9009601944d389d5050a064403185e30bca255c2a4827d010a01a403787311bd90216411884080d30024014805d00b6))) (q (ReplayFast.packedGroup 4 0x10c07a80592a55001e003800d000601e42398e1a800f0e9c006801f00410006001801d0002001c6de87b7002603da003c001001a00841cd8007003a000c03c8f4d00aa02640078fed073a271409982ad086636e2007c00d00aa003c003800d00063d3444582bb13a5003e001844713a50006003803b001a0074001807901e20e9c00080ad00a2013c77e800f000e003400e800300f2004c00b811302823824155825f0e6200a41ec807d03d900061d38007001a0074001807900023d3400b80f10652196468690370e623c24ad083d900aa003ca8b8f05031e414a003c00d002600047a6800301e235fc017946f000e00f474a4007800601e400e8023001e3fe42b18007257e14e429581132ad60542003c02305aa099400380231ff2000c03c801d001e004c6f6811302820b34ab590292c4a1282011c013000635fc017800d00f203c41d88ec700a24c7c309401d802600047a6800b000600d400e802b0066008c2cc802504fa0244046871680473984011897880673d340008011004a00ac0198034805700d40018079002600047a6803f008205a402284770fde00ac05c8bbb01a101160208f4d0002004c01a803f00c20384132800300f21bdc24d8007008a210c30c8d8f2b360b740e68186808b099407c80030c4a189c32f80710632) (q (ReplayFast.packedGroup 3 0x3c74a800b000651ba007c00900f60002005c007000635fc078940880130004001800580324d840028336800f002c007856b000200241018061007200b400382ab03e61d0c8038265040e0172007c03900c2001c1558203000200240788d0d00b9001e0008007040600360048017004d001e003800d0002004404380030002080c904800f000e02ac184800b002e29440d680c115e62dbc0848b688023000c6d38203000648247788007020603f41018003001a00dc07883a71a1a00c41718b630565003e00080091f0d003600a8000800f080c07b4001800200740018013000e00441d895fd12b20b5407082270206) (ReplayFast.packedGroup 1 0x6c1448003000200140038001000600349044007800e000c0048d7f005e00240308265000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38795 : (runProg 6 (evenMask 217) (s38795,get4 s38795 0) p38795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h40 h76 h84 h86 h88 h94 h96 h98 h104 h106 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6505 u30 30) u40 40) u94 94) u104 104)
  have u95 := (R (R (R (R Z6506 u30 30) u40 40) u94 94) u104 104)
  have u47 := (R (R (R (R Z6507 u30 30) u40 40) u94 94) u104 104)
  have u111 := (R (R (R (R Z6508 u30 30) u40 40) u94 94) u104 104)
  have u34 := (R (R (R (R (R Z7690 u30 30) u40 40) u94 94) u98 98) u104 104)
  have u52 := (R (R (R (R (R Z7715 u30 30) u40 40) u94 94) u104 104) u116 116)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u50 := (R u52 (R u49 (R u34 Z2544 34) 49) 52)
  have good : Claims4 f s38795 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4749 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1990,(R Z5466 u106 106),Z1990,Z1990⟩,⟨(R u113 Z2956 113),Z6980,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z180,(R Z4120 u76 76),Z180,Z180⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z4980 u76 76) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2250,Z5630,Z2250,Z2250⟩,⟨(R u63 Z3140 63),Z7161,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4368,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1389 u95 95),(R Z5070 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2382,(R Z5772 u106 106),Z2382,Z2382⟩,⟨Z3318,(R (R Z7377 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z646 79),Z4560,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1796,(R (R Z5243 u84 84) u112 112),Z1796,Z1796⟩,⟨(R u113 Z2731 113),Z6759,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3616,(R (R (R (R Z7712 u30 30) u40 40) u94 94) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z962,Z4820,Z962,Z962⟩,⟨Z2121,(R Z5532 u96 96),Z2121,Z2121⟩,⟨Z2995,(R (R Z7017 u40 40) u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z233 65),(R Z4164 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1274,(R (R Z5004 u76 76) u96 96),Z1274,Z1274⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5694 u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R Z3199 u30 30),(R (R Z7195 u40 40) u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z452 65),Z4440,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1406,(R Z5146 u96 96),Z1406,Z1406⟩,⟨(R u49 Z2515 49),(R Z5800 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3397,(R (R (R (R Z7437 u30 30) u40 40) u94 94) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R Z697 u30 30),(R Z4608 u112 112),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u52 Z1826 52),(R (R (R Z5264 u84 84) u96 96) u112 112),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2782,Z6825,Z2782,Z2782⟩,⟨Z3680,Z7786,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4020,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,(R (R Z4910 u76 76) u96 96),Z1023,Z1023⟩,⟨(R u34 Z2150 34),Z5556,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u127 Z3049 127),Z7052,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z288,(R Z4208 u84 84),Z288,Z288⟩,⟨(R Z1314 u30 30),(R Z5024 u76 76),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2331,(R Z5723 u96 96),Z2331,Z2331⟩,⟨(R Z3228 u94 94),(R (R Z7244 u30 30) u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4484,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5177 u106 106),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u113 Z2538 113),(R (R Z5843 u106 106) u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3467,(R (R Z7613 u40 40) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4660 u106 106) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1896 u33 33),(R (R Z5281 u84 84) u112 112),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u63 Z2820 63),(R (R Z6868 u40 40) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3741,(R (R Z7821 u40 40) u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4068 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R Z4931 u76 76) u84 84),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨Z2224,Z5585,Z2224,Z2224⟩,⟨Z3101,(R (R Z7120 u30 30) u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z334 79),(R Z4244 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1340 u94 94),(R (R Z5047 u76 76) u112 112),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2354,(R Z5750 u96 96),Z2354,Z2354⟩,⟨Z3264,(R (R Z7296 u30 30) u94 94),Z3264,Z3264⟩⟩,⟨⟨Z576,(R Z4520 u96 96),Z576,Z576⟩,⟨(R (R Z1631 u24 24) u31 31),(R (R Z5224 u84 84) u96 96),(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨(R u113 Z2635 113),Z6714,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3560,Z7665,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z762 15),(R Z4710 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1933,(R (R Z5303 u84 84) u112 112),Z1933,Z1933⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6910 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4761 u106 106),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z2015,(R Z5489 u106 106),Z2015,Z2015⟩,⟨Z2966,(R (R (R (R Z6985 u30 30) u40 40) u94 94) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4138,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z4984 u76 76) u106 106),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2254,(R Z5639 u112 112),Z2254,Z2254⟩,⟨(R u127 Z3154 127),Z7166,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4384,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,(R Z5104 u96 96),Z1394,Z1394⟩,⟨(R (R Z2395 u106 106) u112 112),Z5778,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3325,(R (R Z7382 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z657 79),Z4572,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1800,(R (R Z5247 u84 84) u96 96),Z1800,Z1800⟩,⟨(R u113 Z2739 113),Z6774,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3620,(R (R (R (R Z7717 u30 30) u40 40) u94 94) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3978,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),(R Z4849 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2133 u106 106),(R Z5540 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3006,Z7026,Z3006,Z3006⟩⟩,⟨⟨Z244,(R Z4174 u112 112),Z244,Z244⟩,⟨Z1287,(R (R Z5009 u76 76) u96 96),Z1287,Z1287⟩,⟨Z2295,(R Z5708 u96 96),Z2295,Z2295⟩,⟨(R Z3203 u30 30),(R (R Z7220 u40 40) u104 104),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z471,Z4452,Z471,Z471⟩,⟨Z1410,Z5152,Z1410,Z1410⟩,⟨(R u113 Z2526 113),(R Z5807 u112 112),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3434,(R (R Z7443 u30 30) u94 94),Z3434,Z3434⟩⟩,⟨⟨Z708,(R Z4624 u106 106),Z708,Z708⟩,⟨(R u52 Z1838 52),(R Z5268 u84 84),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2793,(R (R Z6834 u30 30) u94 94),Z2793,Z2793⟩,⟨Z3697,(R (R Z7798 u40 40) u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4032,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1063,(R Z4916 u76 76),Z1063,Z1063⟩,⟨(R u34 Z2154 34),(R Z5566 u106 106),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u127 Z3057 127),Z7067,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4214 u84 84),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1322,(R Z5028 u76 76),Z1322,Z1322⟩,⟨Z2341,(R (R Z5732 u96 96) u106 106),Z2341,Z2341⟩,⟨(R u63 Z3234 63),(R (R Z7265 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z512,Z4494,Z512,Z512⟩,⟨Z1491,(R Z5187 u112 112),Z1491,Z1491⟩,⟨(R u113 Z2574 113),(R (R Z5849 u106 106) u112 112),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3495,(R (R Z7634 u30 30) u94 94),Z3495,Z3495⟩⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z4672 u106 106),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1906,(R (R Z5285 u84 84) u106 106),Z1906,Z1906⟩,⟨(R u127 Z2834 127),Z6874,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3759,(R (R Z7826 u40 40) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,(R Z4084 u76 76),Z141,Z141⟩,⟨Z1148,(R (R Z4935 u76 76) u84 84),Z1148,Z1148⟩,⟨(R Z2236 u111 111),(R Z5599 u96 96),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3113,(R (R Z7124 u30 30) u94 94),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z343 79),(R Z4252 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1366 u31 31),(R (R Z5052 u76 76) u112 112),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2358,(R Z5754 u106 106),Z2358,Z2358⟩,⟨(R u63 Z3268 63),(R (R Z7332 u30 30) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z585,(R (R Z4526 u96 96) u106 106),Z585,Z585⟩,⟨(R u34 Z1723 34),(R (R Z5228 u84 84) u106 106),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u52 Z2665 52),Z6731,(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3575,(R (R Z7672 u40 40) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z766 15),(R Z4720 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u34 Z1943 34),(R (R Z5308 u84 84) u112 112),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2912,(R (R Z6925 u40 40) u104 104),Z2912,Z2912⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z915 u86 86),(R Z4774 u84 84),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5510 u96 96),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2978,(R (R Z6990 u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z201 1),(R Z4146 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1259,(R Z4989 u76 76),Z1259,Z1259⟩,⟨Z2258,(R (R Z5656 u96 96) u106 106),Z2258,Z2258⟩,⟨(R u127 Z3165 127),(R (R Z7177 u30 30) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4408 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1398,Z5113,Z1398,Z1398⟩,⟨(R Z2399 u106 106),(R Z5785 u112 112),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3352,(R (R Z7416 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z669,Z4580,Z669,Z669⟩,⟨Z1812,(R Z5255 u84 84),Z1812,Z1812⟩,⟨Z2753,(R (R Z6782 u30 30) u94 94),Z2753,Z2753⟩,⟨Z3637,(R (R Z7725 u30 30) u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3992,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u52 Z974 52),(R Z4857 u96 96),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2139,Z5546,Z2139,Z2139⟩,⟨(R Z3015 u106 106),Z7036,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u22 Z263 22),Z4184,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1292,(R (R Z5014 u76 76) u106 106),Z1292,Z1292⟩,⟨(R Z2318 u47 47),(R Z5714 u96 96),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3214,Z7234,Z3214,Z3214⟩⟩,⟨⟨Z482,Z4464,Z482,Z482⟩,⟨Z1414,Z5160,Z1414,Z1414⟩,⟨(R u113 Z2530 113),Z5816,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3451,Z7485,Z3451,Z3451⟩⟩,⟨⟨(R Z718 u94 94),(R Z4636 u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z5272 u84 84),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R Z2802 u86 86),(R (R Z6849 u40 40) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3718,Z7807,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4044,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1071 u86 86),(R (R Z4923 u76 76) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2203,(R Z5570 u106 106),Z2203,Z2203⟩,⟨Z3068,(R (R Z7100 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨Z300,(R Z4224 u84 84),Z300,Z300⟩,⟨Z1329,(R (R Z5037 u76 76) u106 106),Z1329,Z1329⟩,⟨(R Z2345 u111 111),(R (R Z5736 u96 96) u106 106),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z7277 u40 40) u104 104),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4502,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5208 u84 84),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u52 (R u49 Z2595 49) 52),(R Z5857 u112 112),(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩,⟨Z3528,(R (R Z7638 u30 30) u94 94),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z747 79),Z4688,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1919,(R (R Z5293 u84 84) u106 106),Z1919,Z1919⟩,⟨(R u127 Z2846 127),Z6884,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3763,Z7833,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4096 u76 76) u106 106),Z159,Z159⟩,⟨(R u88 Z1156 88),(R Z4966 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2241 u111 111),(R Z5605 u96 96),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3120,Z7147,Z3120,Z3120⟩⟩,⟨⟨Z353,Z4336,Z353,Z353⟩,⟨Z1375,(R Z5056 u76 76),Z1375,Z1375⟩,⟨Z2362,Z5758,Z2362,Z2362⟩,⟨(R u63 Z3272 63),(R (R (R (R Z7346 u30 30) u40 40) u94 94) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z589,(R Z4536 u96 96),Z589,Z589⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u50 50),(R Z5232 u84 84),(R (R u34 (R Z1735 u33 33) 34) u50 50),(R (R u34 (R Z1735 u33 33) 34) u50 50)⟩,⟨(R u52 (R Z2670 u50 50) 52),Z6742,(R u52 (R Z2670 u50 50) 52),(R u52 (R Z2670 u50 50) 52)⟩,⟨Z3591,Z7680,Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z4732,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1960,(R Z5312 u84 84),Z1960,Z1960⟩,⟨(R u49 Z2932 49),(R (R Z6960 u30 30) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,(R Z4782 u84 84),Z940,Z940⟩,⟨Z2095,Z5522,Z2095,Z2095⟩,⟨Z2988,Z7011,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z225 65),Z4156,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1265,(R (R Z4998 u76 76) u112 112),Z1265,Z1265⟩,⟨Z2262,(R Z5665 u106 106),Z2262,Z2262⟩,⟨Z3182,Z7184,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z446 65),(R Z4426 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,(R Z5139 u96 96),Z1402,Z1402⟩,⟨(R Z2477 u47 47),(R Z5796 u106 106),(R Z2477 u47 47),(R Z2477 u47 47)⟩,⟨Z3380,Z7429,Z3380,Z3380⟩⟩,⟨⟨Z693,(R Z4594 u106 106),Z693,Z693⟩,⟨Z1817,(R (R Z5260 u84 84) u96 96),Z1817,Z1817⟩,⟨(R u22 Z2769 22),(R (R Z6818 u30 30) u94 94),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3644,(R (R Z7776 u40 40) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z4008 u96 96),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z984,(R Z4869 u106 106),Z984,Z984⟩,⟨(R u34 Z2145 34),(R Z5552 u106 106),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u63 Z3025 63),(R (R Z7046 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z277,(R Z4200 u84 84),Z277,Z277⟩,⟨Z1302,(R Z5019 u76 76),Z1302,Z1302⟩,⟨Z2327,(R (R Z5718 u96 96) u106 106),Z2327,Z2327⟩,⟨Z3224,(R (R Z7240 u30 30) u94 94),Z3224,Z3224⟩⟩,⟨⟨Z491,(R Z4472 u96 96),Z491,Z491⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5172 u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2534 113),(R (R Z5839 u106 106) u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,(R (R Z7583 u30 30) u94 94),Z3460,Z3460⟩⟩,⟨⟨(R Z722 u94 94),(R Z4652 u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1871,(R Z5276 u84 84),Z1871,Z1871⟩,⟨Z2806,(R (R Z6863 u40 40) u104 104),Z2806,Z2806⟩,⟨Z3735,Z7814,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4052 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1082 22),(R (R Z4927 u76 76) u84 84),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2217,Z5580,Z2217,Z2217⟩,⟨(R u52 Z3086 52),(R (R Z7111 u40 40) u104 104),(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4236 u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1336 u94 94),(R (R Z5041 u76 76) u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2350,(R (R Z5743 u96 96) u112 112),Z2350,Z2350⟩,⟨(R u127 Z3253 127),Z7285,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4514 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1627 u24 24) u30 30) u31 31),(R (R Z5215 u84 84) u106 106),(R (R (R Z1627 u24 24) u30 30) u31 31),(R (R (R Z1627 u24 24) u30 30) u31 31)⟩,⟨(R u49 Z2610 49),(R Z5865 u112 112),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3539,(R (R Z7653 u40 40) u104 104),Z3539,Z3539⟩⟩,⟨⟨Z758,Z4698,Z758,Z758⟩,⟨Z1924,(R (R Z5297 u84 84) u106 106),Z1924,Z1924⟩,⟨(R u127 Z2852 127),Z6900,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3774,Z7839,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4106 u76 76) u112 112),Z165,Z165⟩,⟨(R u88 Z1162 88),(R (R Z4972 u76 76) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2246,(R Z5613 u112 112),Z2246,Z2246⟩,⟨Z3124,(R (R Z7156 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4352,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1382,(R Z5063 u84 84),Z1382,Z1382⟩,⟨Z2366,(R Z5768 u106 106),Z2366,Z2366⟩,⟨(R u127 Z3292 127),(R (R Z7351 u30 30) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4544 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1770,(R Z5237 u84 84),Z1770,Z1770⟩,⟨(R u49 Z2706 49),Z6752,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3596,(R (R Z7704 u30 30) u94 94),Z3596,Z3596⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4740 u76 76) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5436 u106 106),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u113 Z2947 113),Z6974,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R Z4751 u84 84),Z864,Z864⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z5474 u106 106),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u113 Z2958 113),Z6981,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4122 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4981 u76 76),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2251,(R (R Z5634 u106 106) u112 112),Z2251,Z2251⟩,⟨(R u127 Z3151 127),Z7162,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4370,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1390 u95 95),(R Z5071 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2383,(R Z5773 u106 106),Z2383,Z2383⟩,⟨Z3319,(R (R Z7378 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z647 79),(R Z4562 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1797,(R Z5244 u84 84),Z1797,Z1797⟩,⟨(R u113 Z2732 113),Z6760,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3617,(R (R (R (R Z7713 u30 30) u40 40) u94 94) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),(R Z4822 u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2122,(R Z5533 u96 96),Z2122,Z2122⟩,⟨Z2998,(R (R Z7018 u40 40) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z237 65),Z4168,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1283,(R (R (R Z5005 u76 76) u96 96) u106 106),Z1283,Z1283⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5698 u112 112),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3200 u30 30),Z7197,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z455,(R Z4444 u106 106),Z455,Z455⟩,⟨Z1407,Z5148,Z1407,Z1407⟩,⟨(R u49 Z2518 49),(R Z5801 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3412,(R (R Z7439 u30 30) u94 94),Z3412,Z3412⟩⟩,⟨⟨Z702,Z4612,Z702,Z702⟩,⟨(R u52 Z1828 52),(R (R Z5265 u84 84) u96 96),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2787,Z6827,Z2787,Z2787⟩,⟨Z3682,Z7787,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4022 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1025 22),(R Z4911 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u34 Z2151 34),Z5557,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u127 Z3050 127),(R (R Z7057 u30 30) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z291,(R (R Z4209 u84 84) u96 96),Z291,Z291⟩,⟨Z1316,(R (R Z5025 u76 76) u112 112),Z1316,Z1316⟩,⟨Z2338,(R Z5724 u96 96),Z2338,Z2338⟩,⟨(R Z3229 u94 94),(R (R Z7246 u30 30) u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4486 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5179 u112 112),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u113 Z2539 113),(R Z5846 u106 106),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3488,(R (R Z7617 u40 40) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z731 15),(R Z4662 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1899,(R Z5282 u84 84),Z1899,Z1899⟩,⟨(R u63 Z2823 63),Z6869,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3745,(R (R Z7822 u40 40) u104 104),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4072 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R Z4932 u76 76) u84 84),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨Z2225,Z5586,Z2225,Z2225⟩,⟨Z3107,(R (R (R (R Z7121 u30 30) u40 40) u94 94) u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z335 79),(R Z4246 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1341,(R Z5049 u76 76),Z1341,Z1341⟩,⟨Z2355,(R Z5751 u96 96),Z2355,Z2355⟩,⟨(R u63 Z3265 63),(R (R Z7300 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z579,(R Z4522 u96 96),Z579,Z579⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5225 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),Z6716,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3561,(R (R Z7667 u40 40) u104 104),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z763 15),(R Z4712 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1934,(R Z5305 u84 84),Z1934,Z1934⟩,⟨(R u88 Z2889 88),Z6912,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4770 u84 84),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z5490 u106 106) u112 112),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2968,(R (R Z6986 u30 30) u94 94),Z2968,Z2968⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4140,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1235,(R Z4985 u76 76),Z1235,Z1235⟩,⟨Z2255,(R Z5648 u112 112),Z2255,Z2255⟩,⟨(R u127 Z3162 127),Z7169,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4396 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1395,Z5105,Z1395,Z1395⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z5779 u112 112),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3335,Z7387,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z658 79),(R Z4574 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1801,(R Z5248 u84 84),Z1801,Z1801⟩,⟨(R u113 Z2743 113),Z6775,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3632,(R (R Z7718 u30 30) u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3980,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z969,(R Z4850 u96 96),Z969,Z969⟩,⟨(R Z2134 u106 106),(R Z5541 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3009,Z7029,Z3009,Z3009⟩⟩,⟨⟨Z247,(R Z4176 u112 112),Z247,Z247⟩,⟨Z1288,(R (R Z5010 u76 76) u96 96),Z1288,Z1288⟩,⟨Z2300,(R (R Z5710 u96 96) u106 106),Z2300,Z2300⟩,⟨Z3208,(R (R Z7227 u30 30) u94 94),Z3208,Z3208⟩⟩,⟨⟨Z472,(R Z4454 u112 112),Z472,Z472⟩,⟨Z1411,(R Z5153 u112 112),Z1411,Z1411⟩,⟨(R u113 Z2527 113),Z5810,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3436,(R (R Z7454 u40 40) u104 104),Z3436,Z3436⟩⟩,⟨⟨Z710,Z4628,Z710,Z710⟩,⟨Z1853,(R Z5269 u84 84),Z1853,Z1853⟩,⟨Z2796,(R (R Z6835 u30 30) u94 94),Z2796,Z2796⟩,⟨Z3701,(R (R Z7799 u40 40) u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z88,(R Z4034 u112 112),Z88,Z88⟩,⟨Z1064,(R (R Z4917 u76 76) u112 112),Z1064,Z1064⟩,⟨Z2155,(R Z5567 u106 106),Z2155,Z2155⟩,⟨(R u127 Z3061 127),(R (R Z7071 u30 30) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4216 u84 84),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1323,(R (R Z5029 u76 76) u106 106),Z1323,Z1323⟩,⟨(R Z2342 u111 111),(R (R Z5733 u96 96) u106 106),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3237 63),(R (R Z7273 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4496,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1492,(R Z5188 u112 112),Z1492,Z1492⟩,⟨(R u113 Z2576 113),(R Z5850 u106 106),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3496,(R (R Z7635 u30 30) u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z742 79),Z4676,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1911,(R (R Z5288 u84 84) u112 112),Z1911,Z1911⟩,⟨(R u127 Z2837 127),Z6876,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3760,(R (R Z7828 u40 40) u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z149,(R Z4086 u76 76),Z149,Z149⟩,⟨(R (R Z1150 u24 24) u31 31),(R (R Z4936 u76 76) u84 84),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R Z2237 u111 111),(R Z5600 u96 96),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3116,(R (R Z7126 u30 30) u94 94),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z344 79),Z4320,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,(R (R Z5053 u76 76) u112 112),Z1369,Z1369⟩,⟨Z2359,Z5755,Z2359,Z2359⟩,⟨(R u63 Z3269 63),(R (R Z7336 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z586,(R (R Z4528 u96 96) u106 106),Z586,Z586⟩,⟨(R u34 Z1730 34),(R Z5229 u84 84),(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u52 Z2666 52),Z6736,(R u52 Z2666 52),(R u52 Z2666 52)⟩,⟨Z3578,Z7674,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z767 15),Z4724,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1948 u40 40),(R (R Z5309 u84 84) u112 112),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2914 49),Z6934,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,(R Z4775 u84 84),Z917,Z917⟩,⟨(R Z2029 u111 111),Z5511,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2981,(R (R Z6991 u30 30) u94 94),Z2981,Z2981⟩⟩,⟨⟨(R u1 Z206 1),(R Z4148 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1260,(R Z4990 u76 76),Z1260,Z1260⟩,⟨Z2259,(R (R Z5659 u96 96) u112 112),Z2259,Z2259⟩,⟨(R u127 Z3166 127),Z7179,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4410,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1399,(R Z5120 u106 106),Z1399,Z1399⟩,⟨(R (R Z2400 u106 106) u112 112),Z5786,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3357,(R (R Z7423 u30 30) u94 94),Z3357,Z3357⟩⟩,⟨⟨Z671,Z4582,Z671,Z671⟩,⟨Z1813,(R Z5256 u84 84),Z1813,Z1813⟩,⟨(R u22 Z2757 22),(R (R Z6786 u40 40) u104 104),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3639,(R (R Z7726 u30 30) u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4000,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z978,Z4859,Z978,Z978⟩,⟨(R u34 Z2141 34),(R Z5547 u112 112),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R Z3016 u106 106),Z7040,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u22 Z267 22),Z4188,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1296,(R Z5015 u76 76),Z1296,Z1296⟩,⟨(R Z2319 u47 47),(R Z5715 u96 96),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3215,Z7236,Z3215,Z3215⟩⟩,⟨⟨Z483,Z4466,Z483,Z483⟩,⟨Z1418,(R Z5161 u112 112),Z1418,Z1418⟩,⟨(R u113 Z2531 113),(R Z5817 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,(R (R Z7567 u30 30) u94 94),Z3452,Z3452⟩⟩,⟨⟨Z719,Z4640,Z719,Z719⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R Z5273 u84 84) u112 112),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R Z2803 u86 86),Z6851,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3719,Z7810,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4046,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1072 u86 86),(R (R Z4924 u76 76) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2204,(R Z5571 u106 106),Z2204,Z2204⟩,⟨Z3071,Z7101,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4226 u84 84) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1330,(R (R (R Z5038 u76 76) u106 106) u112 112),Z1330,Z1330⟩,⟨(R Z2347 u111 111),(R (R Z5737 u96 96) u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3248 127),Z7279,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4508,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5212 u84 84),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u52 (R u49 Z2596 49) 52),(R Z5858 u112 112),(R u52 (R u49 Z2596 49) 52),(R u52 (R u49 Z2596 49) 52)⟩,⟨Z3531,(R (R Z7639 u30 30) u94 94),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z748 79),Z4692,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1920,(R (R (R Z5294 u84 84) u106 106) u112 112),Z1920,Z1920⟩,⟨(R u127 Z2847 127),(R (R Z6890 u30 30) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3764,Z7835,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z160,(R Z4098 u76 76),Z160,Z160⟩,⟨(R u88 Z1158 88),(R (R Z4968 u76 76) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2242,(R Z5606 u96 96),Z2242,Z2242⟩,⟨(R Z3121 u116 116),(R (R Z7152 u40 40) u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z375 u40 40),Z4340,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1376,(R Z5059 u84 84),Z1376,Z1376⟩,⟨Z2363,Z5759,Z2363,Z2363⟩,⟨(R u63 Z3273 63),(R (R Z7347 u30 30) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z590,(R (R Z4538 u96 96) u112 112),Z590,Z590⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u50 50),(R Z5233 u84 84),(R (R u34 (R Z1736 u33 33) 34) u50 50),(R (R u34 (R Z1736 u33 33) 34) u50 50)⟩,⟨(R u52 (R Z2671 u50 50) 52),Z6743,(R u52 (R Z2671 u50 50) 52),(R u52 (R Z2671 u50 50) 52)⟩,⟨Z3593,Z7684,Z3593,Z3593⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4733 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1970,Z5421,Z1970,Z1970⟩,⟨(R u113 Z2940 113),(R (R Z6964 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z941,(R Z4815 u96 96),Z941,Z941⟩,⟨Z2096,(R Z5525 u106 106),Z2096,Z2096⟩,⟨(R Z2989 u50 50),Z7012,(R Z2989 u50 50),(R Z2989 u50 50)⟩⟩,⟨⟨(R u65 Z226 65),Z4158,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1267,(R Z5000 u76 76),Z1267,Z1267⟩,⟨Z2276,(R Z5668 u112 112),Z2276,Z2276⟩,⟨Z3188,Z7186,Z3188,Z3188⟩⟩,⟨⟨(R u65 Z447 65),(R Z4428 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,(R (R Z5141 u96 96) u106 106),Z1403,Z1403⟩,⟨(R (R Z2478 u40 40) u47 47),(R Z5797 u106 106),(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,⟨Z3392,Z7432,Z3392,Z3392⟩⟩,⟨⟨(R Z694 u30 30),(R Z4596 u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1818,(R (R (R Z5261 u84 84) u96 96) u106 106),Z1818,Z1818⟩,⟨(R u22 Z2773 22),Z6820,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3651,(R (R Z7777 u40 40) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4012,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u52 Z985 52),(R (R Z4885 u106 106) u112 112),(R u52 Z985 52),(R u52 Z985 52)⟩,⟨Z2146,Z5553,Z2146,Z2146⟩,⟨(R u63 Z3030 63),Z7047,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z282,(R Z4202 u84 84),Z282,Z282⟩,⟨Z1303,(R Z5020 u76 76),Z1303,Z1303⟩,⟨Z2328,(R Z5720 u96 96),Z2328,Z2328⟩,⟨(R Z3225 u94 94),(R (R (R (R Z7241 u30 30) u40 40) u94 94) u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z502,Z4478,Z502,Z502⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5173 u106 106),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2535 113),(R Z5840 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3462,(R (R Z7584 u30 30) u94 94),Z3462,Z3462⟩⟩,⟨⟨(R Z723 u94 94),(R Z4654 u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1873,(R Z5277 u84 84),Z1873,Z1873⟩,⟨(R u63 Z2811 63),(R (R Z6864 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3737,Z7817,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4054 u76 76) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1083 22),(R (R Z4928 u76 76) u84 84),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2218,(R Z5582 u112 112),Z2218,Z2218⟩,⟨(R u52 Z3091 52),Z7112,(R u52 Z3091 52),(R u52 Z3091 52)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4238 u84 84) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1337 u94 94),(R (R Z5043 u76 76) u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2351,(R Z5745 u96 96),Z2351,Z2351⟩,⟨(R u127 Z3254 127),Z7286,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4516 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1628 u24 24) u30 30) u31 31),(R (R Z5218 u84 84) u112 112),(R (R (R Z1628 u24 24) u30 30) u31 31),(R (R (R Z1628 u24 24) u30 30) u31 31)⟩,⟨(R u113 Z2632 113),(R Z5869 u112 112),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3540,Z7658,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z759 15),Z4700,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u34 Z1929 34),(R (R Z5299 u84 84) u112 112),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2855,Z6901,Z2855,Z2855⟩,⟨Z3793,Z7845,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4108 u76 76) u112 112),Z166,Z166⟩,⟨(R Z1181 u95 95),(R Z4973 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2247,Z5615,Z2247,Z2247⟩,⟨(R u63 Z3125 63),(R (R Z7157 u40 40) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4356 u112 112),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1383,(R Z5064 u84 84),Z1383,Z1383⟩,⟨Z2367,(R Z5769 u106 106),Z2367,Z2367⟩,⟨(R u127 Z3295 127),(R (R Z7352 u30 30) u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4548 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1782,(R Z5238 u84 84),Z1782,Z1782⟩,⟨(R u49 Z2707 49),(R (R Z6753 u30 30) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3613,(R (R (R (R Z7705 u30 30) u40 40) u94 94) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4741 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1975 u98 98),(R Z5447 u106 106),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u113 Z2952 113),(R (R Z6975 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u22 Z875 22),(R Z4757 u96 96),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5481 u106 106),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2961,(R (R Z6983 u30 30) u94 94),Z2961,Z2961⟩⟩,⟨⟨(R Z189 u76 76),(R Z4124 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4982 u76 76),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2252,(R Z5636 u106 106),Z2252,Z2252⟩,⟨(R u127 Z3152 127),Z7163,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4378 u96 96),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1392 u95 95),(R Z5072 u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2384,(R Z5775 u112 112),Z2384,Z2384⟩,⟨Z3320,(R (R Z7379 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z648 79),(R Z4564 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1798,(R Z5245 u84 84),Z1798,Z1798⟩,⟨(R u113 Z2733 113),(R (R Z6768 u30 30) u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3618,(R (R (R (R Z7714 u30 30) u40 40) u94 94) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3946 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z965 u84 84),Z4824,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2130 u106 106),(R (R Z5535 u96 96) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3002,(R (R Z7020 u40 40) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z238 65),Z4170,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1285,(R (R Z5006 u76 76) u96 96),Z1285,Z1285⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5702 u112 112),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R Z3201 u30 30),Z7215,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z459,Z4448,Z459,Z459⟩,⟨Z1408,(R Z5150 u106 106),Z1408,Z1408⟩,⟨(R (R u49 (R Z2524 u33 33) 49) u50 50),(R Z5803 u112 112),(R (R u49 (R Z2524 u33 33) 49) u50 50),(R (R u49 (R Z2524 u33 33) 49) u50 50)⟩,⟨Z3420,(R (R Z7440 u30 30) u94 94),Z3420,Z3420⟩⟩,⟨⟨Z704,Z4616,Z704,Z704⟩,⟨(R u52 (R u34 Z1832 34) 52),(R (R Z5266 u84 84) u96 96),(R u52 (R u34 Z1832 34) 52),(R u52 (R u34 Z1832 34) 52)⟩,⟨Z2790,(R (R Z6830 u30 30) u94 94),Z2790,Z2790⟩,⟨Z3684,Z7793,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4024 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1026 22),(R Z4912 u76 76),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2152,Z5558,Z2152,Z2152⟩,⟨(R u127 Z3051 127),(R (R Z7061 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4210 u84 84) u96 96),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1317,(R Z5026 u76 76),Z1317,Z1317⟩,⟨Z2339,(R (R Z5725 u96 96) u106 106),Z2339,Z2339⟩,⟨(R u63 Z3232 63),(R (R Z7247 u30 30) u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4488 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z5183 u112 112),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u113 Z2540 113),(R (R Z5847 u106 106) u112 112),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3489,Z7622,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z732 15),(R Z4664 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1900,(R Z5283 u84 84),Z1900,Z1900⟩,⟨(R u63 Z2826 63),Z6870,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3756,(R (R Z7823 u40 40) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4076 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1129,(R (R (R Z4933 u76 76) u84 84) u112 112),Z1129,Z1129⟩,⟨Z2230,(R Z5594 u112 112),Z2230,Z2230⟩,⟨Z3109,(R (R Z7122 u30 30) u94 94),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z340 79),(R Z4248 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1356,(R Z5050 u76 76),Z1356,Z1356⟩,⟨Z2356,(R Z5752 u96 96),Z2356,Z2356⟩,⟨(R u63 Z3266 63),(R (R Z7321 u30 30) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z580,(R Z4524 u96 96),Z580,Z580⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5226 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2645 u116 116),(R (R Z6720 u30 30) u94 94),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3566,(R (R Z7668 u40 40) u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z764 15),(R Z4716 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u34 Z1941 34),(R Z5306 u84 84),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u88 Z2900 88),Z6917,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4771 u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5491 u106 106),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2971,(R (R Z6987 u30 30) u94 94),Z2971,Z2971⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4142,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1236,(R (R Z4987 u76 76) u112 112),Z1236,Z1236⟩,⟨Z2256,Z5650,Z2256,Z2256⟩,⟨(R u127 Z3163 127),Z7173,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4400,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1396,(R Z5108 u106 106),Z1396,Z1396⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5783 u112 112),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3341,Z7390,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z659 79),(R Z4576 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1808,(R Z5249 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2744 113),Z6777,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3633,(R (R Z7722 u30 30) u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3982 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z972,(R (R Z4852 u96 96) u106 106),Z972,Z972⟩,⟨Z2135,Z5542,Z2135,Z2135⟩,⟨(R Z3012 u106 106),Z7030,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u22 Z261 22),Z4178,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1290,(R (R Z5011 u76 76) u96 96),Z1290,Z1290⟩,⟨(R Z2316 u47 47),(R Z5711 u96 96),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3209,(R (R Z7231 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z475,(R Z4456 u112 112),Z475,Z475⟩,⟨Z1412,Z5156,Z1412,Z1412⟩,⟨(R u113 Z2528 113),(R Z5812 u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3437,(R (R Z7473 u40 40) u104 104),Z3437,Z3437⟩⟩,⟨⟨Z712,Z4632,Z712,Z712⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R Z5270 u84 84) u106 106),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨Z2800,(R (R Z6837 u30 30) u94 94),Z2800,Z2800⟩,⟨Z3704,(R (R Z7801 u40 40) u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4036 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1065,(R Z4919 u76 76),Z1065,Z1065⟩,⟨(R u34 Z2156 34),(R (R Z5568 u106 106) u112 112),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u127 Z3062 127),Z7095,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4218 u84 84),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1324,(R Z5034 u76 76),Z1324,Z1324⟩,⟨(R Z2343 u111 111),(R (R (R Z5734 u96 96) u106 106) u112 112),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3238 63),(R (R Z7274 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4498 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1493,(R Z5189 u112 112),Z1493,Z1493⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z5851 u106 106),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3498,(R (R (R (R Z7636 u30 30) u40 40) u94 94) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z743 79),(R Z4680 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1912,(R Z5290 u84 84),Z1912,Z1912⟩,⟨(R u127 Z2840 127),Z6879,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3761,(R (R Z7829 u40 40) u104 104),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z155,(R Z4088 u76 76),Z155,Z155⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z4959 u76 76) u106 106),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R Z2238 u111 111),(R (R Z5601 u96 96) u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3118 u116 116),(R (R Z7127 u30 30) u94 94),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4328 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1370,(R Z5054 u76 76),Z1370,Z1370⟩,⟨Z2360,Z5756,Z2360,Z2360⟩,⟨(R u63 Z3270 63),Z7338,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z587,(R Z4532 u96 96),Z587,Z587⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),(R Z5230 u84 84),(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u52 Z2667 52),(R (R Z6737 u30 30) u94 94),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3585,Z7676,Z3585,Z3585⟩⟩,⟨⟨(R u15 Z768 15),Z4726,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1958,(R Z5310 u84 84),Z1958,Z1958⟩,⟨(R u49 Z2920 49),(R (R Z6939 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,(R (R Z4777 u84 84) u106 106),Z922,Z922⟩,⟨Z2083,(R Z5517 u112 112),Z2083,Z2083⟩,⟨Z2984,(R (R Z7002 u40 40) u104 104),Z2984,Z2984⟩⟩,⟨⟨(R u1 Z213 1),Z4150,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1262,(R (R Z4991 u76 76) u96 96),Z1262,Z1262⟩,⟨Z2260,(R Z5661 u96 96),Z2260,Z2260⟩,⟨Z3175,(R (R Z7181 u40 40) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z440 65),Z4420,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,(R Z5134 u112 112),Z1400,Z1400⟩,⟨(R (R Z2475 u40 40) u47 47),Z5787,(R (R Z2475 u40 40) u47 47),(R (R Z2475 u40 40) u47 47)⟩,⟨Z3359,Z7425,Z3359,Z3359⟩⟩,⟨⟨Z689,Z4584,Z689,Z689⟩,⟨Z1814,(R (R Z5258 u84 84) u96 96),Z1814,Z1814⟩,⟨Z2767,(R (R Z6807 u30 30) u94 94),Z2767,Z2767⟩,⟨Z3641,(R (R Z7728 u30 30) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4002,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u52 Z979 52),(R Z4861 u106 106),(R u52 Z979 52),(R u52 Z979 52)⟩,⟨Z2143,Z5548,Z2143,Z2143⟩,⟨Z3018,Z7041,Z3018,Z3018⟩⟩,⟨⟨Z269,(R Z4194 u84 84),Z269,Z269⟩,⟨Z1297,(R (R Z5017 u76 76) u112 112),Z1297,Z1297⟩,⟨(R Z2321 u47 47),(R Z5716 u96 96),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3217,Z7237,Z3217,Z3217⟩⟩,⟨⟨Z484,Z4468,Z484,Z484⟩,⟨Z1424,Z5163,Z1424,Z1424⟩,⟨(R u113 Z2532 113),(R (R Z5819 u106 106) u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,(R (R Z7579 u30 30) u94 94),Z3456,Z3456⟩⟩,⟨⟨(R Z720 u94 94),Z4644,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5274 u84 84),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z2804 u86 86),Z6855,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3722,Z7811,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4048,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1074 u86 86),(R (R Z4925 u76 76) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2212 u47 47),(R Z5573 u112 112),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u52 Z3080 52),Z7106,(R u52 Z3080 52),(R u52 Z3080 52)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4228 u84 84) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1334,(R (R Z5039 u76 76) u106 106),Z1334,Z1334⟩,⟨Z2348,(R (R Z5739 u96 96) u112 112),Z2348,Z2348⟩,⟨(R u127 Z3249 127),Z7282,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4510,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5213 u84 84),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u52 (R u49 Z2597 49) 52),Z5860,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3536,(R (R Z7641 u30 30) u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z751 79),(R Z4694 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1922,(R (R Z5295 u84 84) u106 106),Z1922,Z1922⟩,⟨(R u127 Z2849 127),(R (R Z6894 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3765,Z7836,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z161,(R Z4100 u76 76),Z161,Z161⟩,⟨(R u88 Z1159 88),(R Z4969 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2243,(R Z5607 u96 96),Z2243,Z2243⟩,⟨(R Z3122 u116 116),(R (R Z7153 u40 40) u104 104),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4344 u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1377,(R Z5060 u84 84),Z1377,Z1377⟩,⟨Z2364,Z5760,Z2364,Z2364⟩,⟨(R u63 Z3274 63),(R (R Z7348 u30 30) u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z591,(R (R Z4540 u96 96) u112 112),Z591,Z591⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u50 50),(R Z5234 u84 84),(R (R u34 (R Z1737 u33 33) 34) u50 50),(R (R u34 (R Z1737 u33 33) 34) u50 50)⟩,⟨(R u52 (R Z2673 u50 50) 52),Z6747,(R u52 (R Z2673 u50 50) 52),(R u52 (R Z2673 u50 50) 52)⟩,⟨Z3594,(R (R (R (R Z7698 u30 30) u40 40) u94 94) u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4734 u76 76) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5424 u106 106),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u113 Z2943 113),(R (R Z6971 u30 30) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z960,Z4817,Z960,Z960⟩,⟨(R Z2107 u33 33),(R Z5528 u112 112),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R Z2990 u50 50),Z7014,(R Z2990 u50 50),(R Z2990 u50 50)⟩⟩,⟨⟨(R u65 Z227 65),Z4160,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1268,(R (R Z5002 u76 76) u96 96),Z1268,Z1268⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5676 u112 112),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3194,Z7190,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z449 65),Z4432,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,(R Z5143 u96 96),Z1404,Z1404⟩,⟨(R (R Z2479 u40 40) u47 47),(R (R Z5798 u106 106) u112 112),(R (R Z2479 u40 40) u47 47),(R (R Z2479 u40 40) u47 47)⟩,⟨Z3393,Z7433,Z3393,Z3393⟩⟩,⟨⟨(R Z695 u30 30),Z4600,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u52 (R u34 Z1821 34) 52),(R (R Z5262 u84 84) u96 96),(R u52 (R u34 Z1821 34) 52),(R u52 (R u34 Z1821 34) 52)⟩,⟨(R Z2774 u50 50),(R (R Z6822 u40 40) u104 104),(R Z2774 u50 50),(R Z2774 u50 50)⟩,⟨Z3661,(R (R Z7780 u40 40) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4014,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u52 Z986 52),(R Z4888 u106 106),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u34 Z2147 34),Z5554,(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R u63 Z3037 63),Z7048,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z284,(R Z4204 u84 84),Z284,Z284⟩,⟨Z1304,(R (R Z5022 u76 76) u106 106),Z1304,Z1304⟩,⟨Z2329,(R (R Z5721 u96 96) u112 112),Z2329,Z2329⟩,⟨(R Z3226 u94 94),(R (R Z7242 u30 30) u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z506 u76 76),Z4480,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5174 u106 106) u112 112),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2536 113),(R Z5841 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3464,(R (R Z7587 u30 30) u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z726 15),(R Z4656 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1885,(R (R Z5278 u84 84) u106 106),Z1885,Z1885⟩,⟨(R u63 Z2814 63),(R (R Z6865 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3738,(R (R Z7818 u40 40) u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4056 u76 76) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1086 22),(R (R Z4929 u76 76) u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2219,(R Z5583 u112 112),Z2219,Z2219⟩,⟨Z3094,Z7117,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4240 u84 84) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1338,(R Z5044 u76 76),Z1338,Z1338⟩,⟨Z2352,(R (R Z5748 u96 96) u112 112),Z2352,Z2352⟩,⟨(R u127 Z3257 127),Z7289,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4517 u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1629 u30 30) u31 31),(R Z5222 u84 84),(R (R Z1629 u30 30) u31 31),(R (R Z1629 u30 30) u31 31)⟩,⟨(R u113 Z2633 113),(R Z5871 u112 112),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3542,(R (R Z7660 u40 40) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z760 15),Z4704,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u34 Z1930 34),(R Z5301 u84 84),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2859,Z6905,Z2859,Z2859⟩,⟨Z3794,Z7851,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z167,(R Z4112 u76 76),Z167,Z167⟩,⟨(R u88 Z1218 88),(R (R Z4975 u76 76) u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2248,(R Z5618 u106 106),Z2248,Z2248⟩,⟨(R u63 Z3127 63),Z7158,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4360,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1387,(R (R Z5066 u84 84) u106 106),Z1387,Z1387⟩,⟨Z2368,(R (R Z5770 u106 106) u112 112),Z2368,Z2368⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z7363 u40 40) u104 104),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4550 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1783,(R Z5239 u84 84),Z1783,Z1783⟩,⟨(R u49 Z2719 49),Z6755,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3614,(R (R Z7707 u30 30) u94 94),Z3614,Z3614⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4742 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R Z5457 u96 96) u106 106),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u113 Z2953 113),Z6977,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3866,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z888 u50 50),Z4758,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5488 u106 106),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2965,(R (R Z6984 u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R Z190 u84 84),Z4132,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4983 u76 76),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2253,(R Z5637 u106 106),Z2253,Z2253⟩,⟨(R u127 Z3153 127),Z7165,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4380 u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1393 u95 95),(R Z5095 u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2394,Z5777,Z2394,Z2394⟩,⟨Z3324,(R (R Z7381 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z656 79),Z4568,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1799,(R Z5246 u84 84),Z1799,Z1799⟩,⟨(R u113 Z2738 113),(R (R Z6772 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3619,(R (R (R (R Z7716 u30 30) u40 40) u94 94) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,(R Z3976 u76 76),Z35,Z35⟩,⟨(R Z966 u84 84),Z4839,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2131 u106 106),(R (R Z5538 u96 96) u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3004,(R (R Z7021 u40 40) u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z239 65),Z4172,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1286,(R (R (R Z5008 u76 76) u96 96) u112 112),Z1286,Z1286⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5704 u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R Z3202 u30 30),(R (R Z7216 u30 30) u94 94),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z470,Z4450,Z470,Z470⟩,⟨Z1409,Z5151,Z1409,Z1409⟩,⟨(R u113 Z2525 113),Z5805,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3432,(R (R Z7442 u30 30) u94 94),Z3432,Z3432⟩⟩,⟨⟨Z706,Z4620,Z706,Z706⟩,⟨(R u52 (R u34 Z1834 34) 52),(R (R Z5267 u84 84) u96 96),(R u52 (R u34 Z1834 34) 52),(R u52 (R u34 Z1834 34) 52)⟩,⟨Z2791,(R (R (R (R Z6832 u30 30) u40 40) u94 94) u104 104),Z2791,Z2791⟩,⟨Z3686,(R (R Z7797 u40 40) u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4028,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1032 22),(R Z4915 u76 76),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u34 Z2153 34),(R Z5559 u106 106),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u127 Z3056 127),Z7062,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z295,(R (R Z4212 u84 84) u96 96),Z295,Z295⟩,⟨Z1318,(R Z5027 u76 76),Z1318,Z1318⟩,⟨Z2340,(R Z5730 u96 96),Z2340,Z2340⟩,⟨(R u63 Z3233 63),(R (R Z7258 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4492,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1490,Z5186,Z1490,Z1490⟩,⟨(R u113 Z2572 113),(R (R Z5848 u106 106) u112 112),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3493,Z7629,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z735 15),(R Z4668 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1901,(R Z5284 u84 84),Z1901,Z1901⟩,⟨Z2829,Z6873,Z2829,Z2829⟩,⟨Z3758,(R (R Z7825 u40 40) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4080 u76 76) u96 96),Z139,Z139⟩,⟨Z1142,(R (R Z4934 u76 76) u84 84),Z1142,Z1142⟩,⟨Z2235,(R Z5598 u96 96),Z2235,Z2235⟩,⟨Z3110,(R (R Z7123 u30 30) u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z341 79),(R Z4250 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1364 u31 31),(R (R Z5051 u76 76) u112 112),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2357,Z5753,Z2357,Z2357⟩,⟨(R u63 Z3267 63),(R (R Z7325 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z581,(R (R Z4525 u96 96) u106 106),Z581,Z581⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5227 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u52 Z2664 52),(R (R Z6724 u40 40) u104 104),(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3572,(R (R Z7671 u40 40) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z765 15),(R Z4718 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u34 Z1942 34),(R (R Z5307 u84 84) u112 112),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6921 u30 30) u94 94),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z914 u84 84),(R (R Z4773 u84 84) u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5493 u106 106),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2977,(R (R Z6988 u30 30) u94 94),Z2977,Z2977⟩⟩,⟨⟨Z194,Z4144,Z194,Z194⟩,⟨Z1257,(R Z4988 u76 76),Z1257,Z1257⟩,⟨Z2257,Z5651,Z2257,Z2257⟩,⟨(R u127 Z3164 127),Z7176,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4406 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1397,(R Z5111 u112 112),Z1397,Z1397⟩,⟨(R Z2398 u112 112),(R Z5784 u112 112),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3351,Z7394,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z660 79),Z4578,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1811,(R (R Z5254 u84 84) u112 112),Z1811,Z1811⟩,⟨(R u113 Z2745 113),Z6781,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3635,(R (R Z7723 u30 30) u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z3984 u84 84),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z973,(R (R Z4855 u96 96) u112 112),Z973,Z973⟩,⟨(R u34 Z2138 34),(R Z5544 u106 106),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3013,Z7032,Z3013,Z3013⟩⟩,⟨⟨Z262,Z4180,Z262,Z262⟩,⟨Z1291,(R Z5012 u76 76),Z1291,Z1291⟩,⟨(R Z2317 u47 47),(R (R Z5713 u96 96) u112 112),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3211,Z7233,Z3211,Z3211⟩⟩,⟨⟨Z478,Z4460,Z478,Z478⟩,⟨Z1413,(R Z5158 u106 106),Z1413,Z1413⟩,⟨(R u113 Z2529 113),(R Z5813 u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3439,Z7481,Z3439,Z3439⟩⟩,⟨⟨Z715,(R Z4634 u112 112),Z715,Z715⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5271 u84 84),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R Z2801 u86 86),(R (R Z6838 u30 30) u94 94),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3716,(R (R Z7802 u40 40) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4040,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1070 u86 86),(R Z4920 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2189,(R Z5569 u106 106),Z2189,Z2189⟩,⟨(R u127 Z3063 127),(R (R Z7096 u30 30) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4222 u84 84),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1328,(R (R Z5036 u76 76) u106 106),Z1328,Z1328⟩,⟨(R Z2344 u111 111),(R (R Z5735 u96 96) u106 106),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3241 63),(R (R Z7276 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4500 u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5192,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2594,(R Z5852 u106 106),Z2594,Z2594⟩,⟨Z3505,(R (R Z7637 u30 30) u94 94),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z744 79),Z4684,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1918,(R (R Z5292 u84 84) u106 106),Z1918,Z1918⟩,⟨(R u127 Z2841 127),Z6880,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3762,(R (R Z7832 u40 40) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z158,(R Z4092 u76 76),Z158,Z158⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z4964 u76 76),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R Z2240 u111 111),(R (R Z5604 u96 96) u112 112),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3119 u116 116),Z7141,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z349,Z4332,Z349,Z349⟩,⟨Z1371,(R Z5055 u76 76),Z1371,Z1371⟩,⟨Z2361,(R Z5757 u112 112),Z2361,Z2361⟩,⟨(R u63 Z3271 63),Z7341,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z588,(R Z4534 u96 96),Z588,Z588⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R Z5231 u84 84) u112 112),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u52 (R Z2668 u50 50) 52),(R (R Z6741 u40 40) u104 104),(R u52 (R Z2668 u50 50) 52),(R u52 (R Z2668 u50 50) 52)⟩,⟨Z3589,Z7677,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z786 79),Z4728,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1959,(R Z5311 u84 84),Z1959,Z1959⟩,⟨(R u49 Z2921 49),Z6941,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z939,(R (R Z4780 u84 84) u112 112),Z939,Z939⟩,⟨Z2084,Z5519,Z2084,Z2084⟩,⟨(R Z2986 u50 50),(R (R Z7009 u40 40) u104 104),(R Z2986 u50 50),(R Z2986 u50 50)⟩⟩,⟨⟨(R u65 Z221 65),Z4152,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1264,(R Z4992 u76 76),Z1264,Z1264⟩,⟨Z2261,Z5663,Z2261,Z2261⟩,⟨Z3177,Z7183,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z441 65),Z4424,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,(R Z5138 u96 96),Z1401,Z1401⟩,⟨(R (R Z2476 u40 40) u47 47),(R Z5789 u106 106),(R (R Z2476 u40 40) u47 47),(R (R Z2476 u40 40) u47 47)⟩,⟨Z3373,(R (R Z7427 u40 40) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R Z692 u30 30),Z4592,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1815,(R (R Z5259 u84 84) u96 96),Z1815,Z1815⟩,⟨(R u22 Z2768 22),(R (R Z6811 u40 40) u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3642,(R (R Z7729 u30 30) u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4006 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u52 Z980 52),Z4867,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u34 Z2144 34),Z5550,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u63 Z3024 63),(R (R Z7042 u30 30) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z275,(R Z4196 u84 84),Z275,Z275⟩,⟨Z1298,(R Z5018 u76 76),Z1298,Z1298⟩,⟨Z2326,(R Z5717 u96 96),Z2326,Z2326⟩,⟨Z3220,(R (R Z7239 u30 30) u94 94),Z3220,Z3220⟩⟩,⟨⟨Z485,(R Z4470 u96 96),Z485,Z485⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5164,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2533 113),(R Z5838 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3458,(R (R (R (R Z7581 u30 30) u40 40) u94 94) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R Z721 u94 94),Z4648,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),(R Z5275 u84 84),(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R Z2805 u86 86),(R (R Z6856 u40 40) u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3733,Z7813,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4050 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1075,(R (R (R Z4926 u76 76) u84 84) u96 96),Z1075,Z1075⟩,⟨(R Z2214 u47 47),(R Z5577 u112 112),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u52 Z3085 52),(R (R Z7107 u30 30) u94 94),(R u52 Z3085 52),(R u52 Z3085 52)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4232 u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1335 u94 94),(R (R Z5040 u76 76) u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2349,(R Z5741 u96 96),Z2349,Z2349⟩,⟨(R u127 Z3250 127),Z7283,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4512,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1499 u95 95),(R Z5214 u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u52 (R u49 Z2598 49) 52),(R Z5863 u112 112),(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3538,(R (R Z7642 u30 30) u94 94),Z3538,Z3538⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z4696 u112 112),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1923,(R (R Z5296 u84 84) u106 106),Z1923,Z1923⟩,⟨(R u127 Z2850 127),Z6895,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3773,Z7838,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z164,(R Z4104 u76 76),Z164,Z164⟩,⟨(R u88 Z1161 88),(R Z4970 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2245,Z5608,Z2245,Z2245⟩,⟨(R Z3123 u116 116),(R (R Z7154 u40 40) u104 104),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4348,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1381,(R (R Z5062 u84 84) u96 96),Z1381,Z1381⟩,⟨Z2365,(R Z5761 u106 106),Z2365,Z2365⟩,⟨(R u127 Z3291 127),(R (R Z7349 u30 30) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z618,(R Z4542 u96 96),Z618,Z618⟩,⟨Z1765,(R (R Z5236 u84 84) u96 96),Z1765,Z1765⟩,⟨(R u49 Z2701 49),Z6749,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3595,(R (R Z7700 u30 30) u94 94),Z3595,Z3595⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4737 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1972 u98 98) u104 104),Z5429,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u113 Z2946 113),Z6973,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3884,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z961,(R Z4819 u106 106),Z961,Z961⟩,⟨(R Z2108 u33 33),Z5530,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2992,Z7015,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z232 65),(R Z4162 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1273,(R (R Z5003 u76 76) u96 96),Z1273,Z1273⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z5689 u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3198,(R (R Z7191 u30 30) u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z450 65),Z4436,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1405,(R (R Z5144 u96 96) u112 112),Z1405,Z1405⟩,⟨(R u49 Z2514 49),(R Z5799 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3395,(R (R Z7435 u30 30) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R Z696 u30 30),Z4604,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u34 Z1822 34),(R (R Z5263 u84 84) u96 96),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2781,Z6824,Z2781,Z2781⟩,⟨Z3672,(R (R Z7781 u40 40) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4016,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u52 Z990 52),(R (R Z4904 u76 76) u84 84),(R u52 Z990 52),(R u52 Z990 52)⟩,⟨Z2149,(R Z5555 u112 112),Z2149,Z2149⟩,⟨(R u127 Z3045 127),Z7049,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z286,(R Z4206 u84 84),Z286,Z286⟩,⟨Z1308,(R Z5023 u76 76),Z1308,Z1308⟩,⟨Z2330,(R Z5722 u96 96),Z2330,Z2330⟩,⟨(R Z3227 u94 94),(R (R Z7243 u30 30) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4482,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1447,(R Z5175 u106 106),Z1447,Z1447⟩,⟨(R u113 Z2537 113),(R Z5842 u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3465,(R (R Z7612 u40 40) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4658 u106 106) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1894 u33 33),(R Z5280 u84 84),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u63 Z2815 63),(R (R Z6867 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3739,(R (R Z7819 u40 40) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4064 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1095 22),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2223,Z5584,Z2223,Z2223⟩,⟨Z3100,(R (R Z7119 u30 30) u94 94),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z331 79),(R Z4242 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1339 u94 94),(R Z5045 u76 76),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2353,(R (R Z5749 u96 96) u112 112),Z2353,Z2353⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),Z7295,(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩,⟨⟨Z569,(R Z4518 u96 96),Z569,Z569⟩,⟨(R (R (R Z1630 u24 24) u30 30) u31 31),(R Z5223 u84 84),(R (R (R Z1630 u24 24) u30 30) u31 31),(R (R (R Z1630 u24 24) u30 30) u31 31)⟩,⟨(R u113 Z2634 113),Z6713,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3553,Z7663,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z761 15),Z4708,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u34 Z1931 34),(R Z5302 u84 84),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u52 Z2860 52),(R (R Z6906 u30 30) u94 94),(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3797⟩⟩,⟨⟨⟨Z174,(R Z4116 u76 76),Z174,Z174⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4977 u76 76),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2249,Z5623,Z2249,Z2249⟩,⟨(R u63 Z3128 63),Z7159,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4364,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1388 u95 95),(R (R Z5069 u84 84) u112 112),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2373,(R Z5771 u106 106),Z2373,Z2373⟩,⟨Z3317,(R (R Z7370 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z645 79),(R Z4552 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1789 u33 33),(R (R Z5240 u84 84) u106 106),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2727 113),(R (R Z6757 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3615,(R (R Z7708 u30 30) u94 94),Z3615,Z3615⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4747 u76 76) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1989,Z5464,Z1989,Z1989⟩,⟨(R u113 Z2955 113),Z6978,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38795 ok38795)
