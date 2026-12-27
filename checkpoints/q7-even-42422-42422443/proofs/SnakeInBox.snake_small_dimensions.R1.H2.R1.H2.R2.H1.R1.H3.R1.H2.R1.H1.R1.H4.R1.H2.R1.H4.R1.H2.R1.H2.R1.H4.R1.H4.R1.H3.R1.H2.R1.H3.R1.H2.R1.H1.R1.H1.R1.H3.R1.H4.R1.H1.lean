import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s31754 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473785) (lf 1044936275599523896) (lf 57349)) (node (lf 7046733833) (lf 783712100156669976) (lf 7046733833) (lf 7046733833)) (node (lf 59928551710789) (lf 7084387493895012302902) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121147479) (lf 801717702841630732) (lf 8121147479) (lf 8121147479))) (node (node (lf 9597722763) (lf 810737553593761820) (lf 129755928952906) (lf 9597722763)) (node (lf 133602945179827) (lf 5637783576) (lf 133602945179827) (lf 133602945179827)) (node (lf 120410684874907) (lf 138546787237964) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245805) (lf 882786895388770324) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 83418980840616371454885892) (lf 102265520767034) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543159) (lf 1116978477548535836) (lf 4362543159) (lf 4362543159)) (node (lf 6778560549) (lf 1564732) (lf 6778560549) (lf 6778560549)) (node (lf 3522833) (lf 11140382756) (lf 3522833) (lf 3522833))) (node (node (lf 990879889489084564) (lf 810733698323546128) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 516143) (lf 9297978763947629002798) (lf 516143) (lf 516143)) (node (lf 130307833233580) (lf 7453232278088559411208) (lf 130307833233580) (lf 130307833233580)) (node (lf 3522881) (lf 101166210285606) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597579) (lf 3539327) (lf 9002956965054864048184) (lf 1597579)) (node (lf 129205167055019) (lf 94563234840600) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 864793388137316410) (lf 1728595) (lf 1728595)) (node (lf 66528306077753) (lf 8560036924712169029644) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 81000834017446539126980612) (lf 1135014318951071772) (lf 134155988795496) (lf 81000834017446539126980612)) (node (lf 33538661834773) (lf 6420241642551826022428) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725718491165) (lf 7516880974) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056863) (lf 6789203541226405904404) (lf 1056863) (lf 1056863))) (node (node (lf 14429642887) (lf 105564055928896) (lf 14429642887) (lf 14429642887)) (node (lf 106115288719541) (lf 7084360466799689891884) (lf 106115288719541) (lf 106115288719541)) (node (lf 15638257863) (lf 14764728412) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 101159096746020) (lf 3490077) (lf 3490077))) (node (node (lf 1564833) (lf 1135001672419213328) (lf 1564833) (lf 1564833)) (node (lf 581699) (lf 1116988373153251374) (lf 581699) (lf 581699)) (node (lf 13577380161132323242088) (lf 7453286321284087955464) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3359055) (lf 115459861659686) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10000343173) (lf 10939432976) (lf 1062960569982206012) (lf 10000343173)) (node (lf 59926403915789) (lf 837768490630152216) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672045651) (lf 9150566947541339553850) (lf 64327672045651) (lf 64327672045651)) (node (lf 1121531563521933496) (lf 909804095509331980) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11745222795) (lf 837765199141748782) (lf 11745222795) (lf 11745222795)) (node (lf 101716973740181) (lf 6715425576528734748700) (lf 101716973740181) (lf 101716973740181)) (node (lf 876645) (lf 882780300131205128) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 1044916484390223892) (lf 1958079) (lf 1958079))) (node (node (lf 85232590957988797898440714) (lf 10939662414) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 138001260044443) (lf 864785693971841068) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925227) (lf 8707493781512778776584) (lf 1925227) (lf 1925227)) (node (lf 3244331) (lf 945863679390810148) (lf 3244331) (lf 3244331))) (node (node (lf 1581217) (lf 981883680853491728) (lf 1581217) (lf 1581217)) (node (lf 1630279) (lf 9150422829054728552500) (lf 1630279) (lf 1630279)) (node (lf 16846315699) (lf 7748515291257270468616) (lf 16846315699) (lf 16846315699)) (node (lf 3359067) (lf 8560172049193664806954) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208417415) (lf 102265520603160) (lf 8560235113882099269700) (lf 11208417415)) (node (lf 16040452239) (lf 1116994970222805016) (lf 16040452239) (lf 16040452239)) (node (lf 118211594469526) (lf 981890277923520576) (lf 118211594469526) (lf 118211594469526)) (node (lf 16846119099) (lf 9002920912068589207564) (lf 16846119099) (lf 16846119099))) (node (node (lf 10403094675) (lf 963877534721294388) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669491) (lf 837755297832845340) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990891) (lf 107764957872164) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 9002956945263654748180) (lf 3187075) (lf 3187075))) (node (node (lf 51129237020685) (lf 94560952975376) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221977645) (lf 1116987273641623596) (lf 35738221977645) (lf 35738221977645)) (node (lf 1941613) (lf 801715503818375176) (lf 1941613) (lf 1941613)) (node (lf 3506487) (lf 16375513124) (lf 3506487) (lf 3506487))) (node (node (lf 88859811120685952352403462) (lf 105560632983568) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127556637982856) (lf 963869282075787316) (lf 127556637982856) (lf 127556637982856)) (node (lf 112434676557187076642734132) (lf 134149546344456) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3285391) (lf 1062947375842558002) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 7748515317645549535288) (lf 77978150488493595035746308)) (node (lf 1333122668064702472) (lf 864776894657298456) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 59928551710733) (lf 864791189650931766) (lf 59928551710733) (lf 59928551710733)) (node (lf 16712130791) (lf 909804095509135372) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476787339) (lf 837759151358033948) (lf 9003074068540780544074) (lf 11476787339)) (node (lf 133603213631667) (lf 136347495546904) (lf 133603213631667) (lf 133603213631667)) (node (lf 1126020867820175514) (lf 136347495596108) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 141304224719069) (lf 1062930883167944724) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85771907383428) (lf 102265521045562) (lf 85771907383428) (lf 85771907383428)) (node (lf 8120639543) (lf 1134992876326469660) (lf 8120639543) (lf 8120639543)) (node (lf 16443613413) (lf 13154115652) (lf 16443613413) (lf 16443613413)) (node (lf 3326229) (lf 1098969576328445988) (lf 3326229) (lf 3326229))) (node (node (lf 270363) (lf 85767544340496) (lf 270363) (lf 270363)) (node (lf 1564847) (lf 9150449847353957941294) (lf 1564847) (lf 1564847)) (node (lf 1957999) (lf 8560036922513145774088) (lf 1957999) (lf 1957999)) (node (lf 3260741) (lf 882796790993616934) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1089541) (lf 107212852920336) (lf 134152767569976) (lf 1089541)) (node (lf 8633859947400709554314) (lf 1116987273641295896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438002440724053245970) (lf 864793390553235514) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259417144) (lf 93467883945996) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 95118293049483) (lf 837764099630121004) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987412501) (lf 774704903049543708) (lf 64324987412501) (lf 64324987412501)) (node (lf 14832853149) (lf 1135024762163740750) (lf 14832853149) (lf 14832853149)) (node (lf 1007711) (lf 8560090972305744085012) (lf 1007711) (lf 1007711))) (node (node (lf 84626873552489231146975240) (lf 10939383884) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 105565532897460) (lf 7896017206044386557996) (lf 105565532897460) (lf 105565532897460)) (node (lf 16577781959) (lf 1044956066809110620) (lf 16577781959) (lf 16577781959)) (node (lf 3473695) (lf 990893079265738788) (lf 3473695) (lf 3473695))) (node (node (lf 1237135) (lf 95662746484752) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 9298276001523035996206) (lf 1630403) (lf 1630403)) (node (lf 1657395039200706664) (lf 828737102253850632) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3162451) (lf 129753513033766) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13221666949) (lf 136350381572112) (lf 15570108476) (lf 13221666949)) (node (lf 15906218155) (lf 98961684070424) (lf 15906218155) (lf 15906218155)) (node (lf 64327135158293) (lf 105558754033728) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615731) (lf 1062926485121630220) (lf 8389615731) (lf 8389615731))) (node (node (lf 10035172900632860393480) (lf 95668451278894) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101167217918100) (lf 810733700068573212) (lf 101167217918100) (lf 101167217918100)) (node (lf 942147) (lf 990866690986729480) (lf 942147) (lf 942147)) (node (lf 8658067569) (lf 7748515297854340235284) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698127515) (lf 119857706909780) (lf 14698127515) (lf 14698127515)) (node (lf 1126004372998013082) (lf 94563637755948) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7315742763) (lf 6789068426640514777096) (lf 7315742763) (lf 7315742763)) (node (lf 3506477) (lf 1062957271447273508) (lf 3506477) (lf 3506477))) (node (node (lf 417827) (lf 864791188308672528) (lf 417827) (lf 417827)) (node (lf 12027736546106338197510) (lf 864790090139303988) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727597867123) (lf 9002893888271801679880) (lf 68727597867123) (lf 68727597867123)) (node (lf 3490139) (lf 127554758180906) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122313) (lf 5100822552) (lf 129755526299716) (lf 1122313)) (node (lf 12953444525) (lf 105558753935384) (lf 12953444525) (lf 12953444525)) (node (lf 1794139) (lf 9298122889031309770816) (lf 1794139) (lf 1794139)) (node (lf 68727732084797) (lf 129751768203276) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14161207443) (lf 1135006073083625524) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 9297996768450533867548) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990819) (lf 120952655151140) (lf 1990819) (lf 1990819)) (node (lf 3252619) (lf 134150351650836) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280084) (lf 102258473893904) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311917) (lf 1116987273641852972) (lf 68723839311917) (lf 68723839311917)) (node (lf 68727060930637) (lf 909801896485879816) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440955) (lf 1099005860212703268) (lf 3440955) (lf 3440955))) (node (node (lf 1035927981531652258) (lf 5637767184) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 50032947060747) (lf 1135006070466002996) (lf 50032947060747) (lf 50032947060747)) (node (lf 139104933028069) (lf 9003056017858387312648) (lf 139104933028069) (lf 139104933028069)) (node (lf 3457393) (lf 9002893911361545863218) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 8707746009480191049784) (lf 1335429)) (node (lf 90068884532266470469812234) (lf 963856087935844376) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59929625468941) (lf 963870381587398710) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577880247) (lf 1062926485121433612) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624500363) (lf 89620667285532) (lf 134154512400466) (lf 13624500363)) (node (lf 8929061900174174208146) (lf 136347495596056) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 68725718605909) (lf 119854284357708) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609606975724) (lf 7231871355800711905300) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 98966516703364) (lf 105558217064483) (lf 98966516703364) (lf 98966516703364)) (node (lf 66524816023605) (lf 1116978477548601372) (lf 66524816023605) (lf 66524816023605)) (node (lf 7047274567) (lf 1062957271447494724) (lf 7047274567) (lf 7047274567)) (node (lf 3473689) (lf 990885382684229668) (lf 3473689) (lf 3473689))) (node (node (lf 221207) (lf 819749693805658128) (lf 221207) (lf 221207)) (node (lf 96718788228421268288241696) (lf 1116988373153185838) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584210991) (lf 7231889363602151653384) (lf 7584210991) (lf 7584210991)) (node (lf 3211591) (lf 1098969576328626214) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 100066497314832) (lf 909834881834975292) (lf 4630585349)) (node (lf 33538124898341) (lf 95662612267032) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605092909203) (lf 102260219150394) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905775456441) (lf 828739301277106188) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 94567463469188) (lf 107213927120940) (lf 94567463469188) (lf 94567463469188)) (node (lf 31339638464533) (lf 774704905331245084) (lf 31339638464533) (lf 31339638464533)) (node (lf 778331) (lf 136347495825492) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 7231952420594004721684) (lf 2105591) (lf 2105591))) (node (node (lf 10330428900450345598984) (lf 119857706909772) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 136352328261814) (lf 9297969755648862617644) (lf 136352328261814) (lf 136352328261814)) (node (lf 1908841) (lf 6124949611188743929864) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 107756703416356) (lf 3227941) (lf 3227941))) (node (node (lf 2214830105) (lf 1116988373152940048) (lf 2214830105) (lf 2214830105)) (node (lf 55531042086981) (lf 819754095744565300) (lf 55531042086981) (lf 55531042086981)) (node (lf 7718199347) (lf 9002839845076273135624) (lf 7718199347) (lf 7718199347)) (node (lf 3375445) (lf 9003056034351061729318) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4764803079) (lf 107212852920344) (lf 1062977062656868412) (lf 4764803079)) (node (lf 1433647) (lf 1135006070465789976) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 1116998268757835840) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599027) (lf 107761535320076) (lf 16980599027) (lf 16980599027))) (node (node (lf 1224996691971784712) (lf 878301994975412276) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 134152566751380) (lf 810733702350274588) (lf 134152566751380) (lf 134152566751380)) (node (lf 1925349) (lf 76972189581324) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 8707745989688981749780) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111115) (lf 138549404860500) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026781) (lf 1116987273641558060) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906726091) (lf 7748299118475156291592) (lf 15906726091) (lf 15906726091)) (node (lf 3457327) (lf 990902974870536228) (lf 3457327) (lf 3457327))) (node (node (lf 3557138469) (lf 102259682131984) (lf 3557138469) (lf 3557138469)) (node (lf 1035945575395639430) (lf 98961281613876) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727597867061) (lf 8707773004689676255240) (lf 68727597867061) (lf 68727597867061)) (node (lf 3514795) (lf 828760191998033970) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1677860873) (lf 13087146008) (lf 8707908145663846449220) (lf 1677860873)) (node (lf 1573038) (lf 1135012667535654936) (lf 1573038) (lf 1573038)) (node (lf 104576584825608357357961242) (lf 1116998268758130752) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366077) (lf 8707908114877520871436) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1220629) (lf 107214598160438) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 8043645193033766928412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852597349) (lf 1044926379995160614) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 9003056024455457079316) (lf 3244301) (lf 3244301))) (node (node (lf 86322065875085) (lf 5637341200) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570810909) (lf 810743595539005486) (lf 68723570810909) (lf 68723570810909)) (node (lf 110016382146554406048989228) (lf 1044909887320260616) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3309885) (lf 7231889380094826070054) (lf 3309885) (lf 3309885))) (node (node (lf 3825524773) (lf 136347495530512) (lf 3825524773) (lf 3825524773)) (node (lf 99740291233316286277107722) (lf 1116991671688134708) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1135043461982863588) (lf 6789068428839538032652) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3178869) (lf 134152364916786) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 8117477220718175928376) (lf 1335431)) (node (lf 102815948431499) (lf 1134992876326060056) (lf 102815948431499) (lf 102815948431499)) (node (lf 61028197556239) (lf 100061195911222) (lf 61028197556239) (lf 61028197556239)) (node (lf 9150697582724241866934) (lf 747674507984289804) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 24740957921293) (lf 89620667564060) (lf 127558113624156) (lf 24740957921293)) (node (lf 31339638579237) (lf 1135026961187029016) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725718605853) (lf 138546787516492) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609204256988) (lf 9002758786880050085908) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 5838921751) (lf 105564055650368) (lf 5838921751) (lf 5838921751)) (node (lf 4362543129) (lf 9298275991627431346204) (lf 4362543129) (lf 4362543129)) (node (lf 7986798663) (lf 990902975072010314) (lf 7986798663) (lf 7986798663)) (node (lf 3375389) (lf 882803388063301668) (lf 3375389) (lf 3375389))) (node (node (lf 86441664369572614215221262) (lf 94563234840592) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 17248559289) (lf 1116988373153202222) (lf 17248559289) (lf 17248559289)) (node (lf 131407344877742) (lf 8560054936911655288840) (lf 131407344877742) (lf 131407344877742)) (node (lf 3244363) (lf 8560172046994641551398) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483200005) (lf 10939367440) (lf 1062957271447273532) (lf 2483200005)) (node (lf 59927477723179) (lf 95665028186136) (lf 59927477723179) (lf 59927477723179)) (node (lf 1089988771729391762) (lf 1135009369000886330) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303956185273) (lf 8117396131735627300876) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1171471) (lf 1116999921515298860) (lf 1171471) (lf 1171471)) (node (lf 64325524299813) (lf 6715398554930970476572) (lf 64325524299813) (lf 64325524299813)) (node (lf 1810593) (lf 747672311309844488) (lf 1810593) (lf 1810593)) (node (lf 2056431) (lf 8560117993903508357140) (lf 2056431) (lf 2056431))) (node (node (lf 3959660571) (lf 136350381572172) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665754) (lf 837764093791649836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8121098345) (lf 7453115184498247565320) (lf 8121098345) (lf 8121098345)) (node (lf 3162407) (lf 127550328635428) (lf 3162407) (lf 3162407))) (node (node (lf 4362346521) (lf 98961147199504) (lf 4362346521) (lf 4362346521)) (node (lf 11953940565910645915652) (lf 837768491838160948) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443662515) (lf 1044909887320457224) (lf 16443662515) (lf 16443662515)) (node (lf 3359063) (lf 882798990016872490) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208302727) (lf 98966985670680) (lf 8707773037675025088580) (lf 11208302727)) (node (lf 11745452175) (lf 1116992771199516696) (lf 11745452175) (lf 11745452175)) (node (lf 12618104422856248672278) (lf 981890277923471424) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315739) (lf 9002893890470824935436) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422724115) (lf 98961147322420) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 819740899189112860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925351) (lf 909808494965243924) (lf 1925351) (lf 1925351)) (node (lf 2105593) (lf 8707773011286746021908) (lf 2105593) (lf 2105593))) (node (node (lf 15944730714125) (lf 138549404860528) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860085) (lf 1116987273641574444) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846250187) (lf 8707529810309797806088) (lf 16846250187) (lf 16846250187)) (node (lf 3227955) (lf 1044950569250865188) (lf 3227955) (lf 3227955))) (node (node (lf 88255274414894044026257412) (lf 105558351282192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630345) (lf 98963563315252) (lf 1630345) (lf 1630345)) (node (lf 112434676557187077582389300) (lf 8707809033486695284744) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3342691) (lf 882803388063383602) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2885787659) (lf 138551552344088) (lf 127556637229126) (lf 2885787659)) (node (lf 92484965266054652776169490) (lf 119852807847960) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 121510733439131) (lf 117653516173388) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 765693303332306964) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 29138736029701) (lf 1116999922186387510) (lf 29138736029701) (lf 29138736029701)) (node (lf 35737953558581) (lf 85767142080540) (lf 35737953558581) (lf 35737953558581)) (node (lf 7315693637) (lf 101161445589048) (lf 7315693637) (lf 7315693637)) (node (lf 3408145) (lf 91263491948580) (lf 3408145) (lf 3408145))) (node (node (lf 121506840682645) (lf 136347495104528) (lf 121506840682645) (lf 121506840682645)) (node (lf 95509714830349899516968988) (lf 810743597954924590) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 139104127639725) (lf 6567788562548890320904) (lf 139104127639725) (lf 139104127639725)) (node (lf 3408193) (lf 97867675353126) (lf 3408193) (lf 3408193))) (node (node (lf 7046897703) (lf 7516880912) (lf 7046897703) (lf 7046897703)) (node (lf 119860392116362) (lf 9150566944242804670516) (lf 119860392116362) (lf 119860392116362)) (node (lf 1135041812513980596) (lf 8559955859918876213260) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3375481) (lf 909828284765143096) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 90117) (lf 3506553) (lf 1062950674377441336) (lf 90117)) (node (lf 7046897673) (lf 810733698323546136) (lf 7046897673) (lf 7046897673)) (node (lf 42336231399437) (lf 837769591349788726) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 828739301008506892) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403029131) (lf 878300893853155356) (lf 134153975529546) (lf 10403029131)) (node (lf 102816485367955) (lf 117653516173336) (lf 102816485367955) (lf 102816485367955)) (node (lf 138003407790235) (lf 117653516222540) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245789) (lf 945837291111481364) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 99516339626131) (lf 107214866595898) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558553) (lf 1134992876326453276) (lf 35737953558553) (lf 35737953558553)) (node (lf 15906709733) (lf 778300) (lf 15906709733) (lf 15906709733)) (node (lf 3178773) (lf 990883183660941348) (lf 3178773) (lf 3178773))) (node (node (lf 990879889489084556) (lf 837755296490422288) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1581247) (lf 864786791067549742) (lf 1581247) (lf 1581247)) (node (lf 138554371817644) (lf 7748380183268449107976) (lf 138554371817644) (lf 138554371817644)) (node (lf 3547567) (lf 8560118003799113007142) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 10938941456) (lf 120958627840056) (lf 1335443)) (node (lf 129204361715851) (lf 94563637493784) (lf 129204361715851) (lf 129204361715851)) (node (lf 50033618231379) (lf 864793388271534138) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445950943288) (lf 8707610877302113878028) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 81000834017453136398098442) (lf 810742501865848876) (lf 134156257230956) (lf 81000834017453136398098442)) (node (lf 64325524299827) (lf 6641602571436743295004) (lf 64325524299827) (lf 64325524299827)) (node (lf 12839492372788973043788) (lf 136347495596110) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 1056831) (lf 801722101559345172) (lf 1056831) (lf 1056831))) (node (node (lf 14429905047) (lf 107215269527616) (lf 14429905047) (lf 14429905047)) (node (lf 136901614297269) (lf 810742496027377708) (lf 136901614297269) (lf 136901614297269)) (node (lf 15638257831) (lf 15570108511) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 882806686598234148) (lf 3522845) (lf 3522845))) (node (node (lf 1269911) (lf 810743593928343568) (lf 1269911) (lf 1269911)) (node (lf 614467) (lf 1135002771931168814) (lf 614467) (lf 614467)) (node (lf 1657386792662171752) (lf 97865662087176) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3408207) (lf 8560235097389424853030) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221568645) (lf 119859854393360) (lf 1098989367538040892) (lf 13221568645)) (node (lf 59927477723149) (lf 864790088797028376) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995624981) (lf 1135009369001164858) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153058410315186360) (lf 9395732492) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11745222791) (lf 95668450983982) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025331) (lf 6862999529118679597084) (lf 134702591025331) (lf 134702591025331)) (node (lf 942181) (lf 891787499385962504) (lf 942181) (lf 942181)) (node (lf 1153058960071049406) (lf 1062930883168141332) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 10537361555) (lf 13087146062) (lf 10537361555) (lf 10537361555)) (node (lf 855786745484361882) (lf 9150449846254446313516) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7449976939) (lf 666607514057605128) (lf 7449976939) (lf 7449976939)) (node (lf 3326251) (lf 13153894436) (lf 3326251) (lf 3326251))) (node (node (lf 303139) (lf 98963563118608) (lf 303139) (lf 303139)) (node (lf 56630687883271) (lf 9297996781644673400884) (lf 56630687883271) (lf 56630687883271)) (node (lf 16309182643) (lf 107761266884616) (lf 16309182643) (lf 16309182643)) (node (lf 3391835) (lf 8707746001783609655338) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355901063) (lf 107215269134360) (lf 9002956971651933814852) (lf 13355901063)) (node (lf 96218744414351) (lf 1135009369000722456) (lf 96218744414351) (lf 96218744414351)) (node (lf 135254360342678) (lf 105560633147456) (lf 135254360342678) (lf 135254360342678)) (node (lf 9298289549712696230074) (lf 115458116829196) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013707411) (lf 981891933230809140) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 837755298235498524) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925315) (lf 107758515421220) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 120956211920916) (lf 3195139) (lf 3195139))) (node (node (lf 51131384569877) (lf 95660598820880) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221977629) (lf 1135001672419541036) (lf 35738221977629) (lf 35738221977629)) (node (lf 68727060930667) (lf 828737101985251336) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522871) (lf 1044956066809085988) (lf 3522871) (lf 3522871))) (node (node (lf 100617059360903) (lf 1116998268757737488) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 981883680853704756) (lf 1663051) (lf 1663051)) (node (lf 139104933028083) (lf 8560280116893024223240) (lf 139104933028083) (lf 139104933028083)) (node (lf 3375473) (lf 1098976173398392882) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 107764488110136) (lf 1106053)) (node (lf 1400875) (lf 85767007469592) (lf 1400875) (lf 1400875)) (node (lf 59929625468997) (lf 9150449851752004452406) (lf 59929625468997) (lf 59929625468997)) (node (lf 16712130775) (lf 9395535884) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624270987) (lf 864780749122306076) (lf 120960372670546) (lf 13624270987)) (node (lf 6863008549520194945170) (lf 138546787237912) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1126020317460381850) (lf 138546787287116) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304224653533) (lf 1098959680723779604) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 98966516703378) (lf 107214866874426) (lf 98966516703378) (lf 98966516703378)) (node (lf 66524279136281) (lf 963856087936303132) (lf 66524279136281) (lf 66524279136281)) (node (lf 15906676933) (lf 990899676537126980) (lf 15906676933) (lf 15906676933)) (node (lf 3375385) (lf 828755793682972708) (lf 3375385) (lf 3375385))) (node (node (lf 270359) (lf 1116978477548142608) (lf 270359) (lf 270359)) (node (lf 1581121) (lf 95662746730542) (lf 1581121) (lf 1581121)) (node (lf 7584211051) (lf 8707610875103090622472) (lf 7584211051) (lf 7584211051)) (node (lf 3293509) (lf 11140562982) (lf 3293509) (lf 3293509)))) (node (node (node (lf 872488965) (lf 107213926793232) (lf 8707854095871248138296) (lf 872488965)) (node (lf 8633913990596238000266) (lf 1135001672419213336) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102158438020455122562727954) (lf 9150449853951027707962) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710125199416) (lf 801717703512834060) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 95118293049477) (lf 94568939356204) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538930286629) (lf 774704903452196892) (lf 33538930286629) (lf 33538930286629)) (node (lf 139103053766813) (lf 117655261069396) (lf 139103053766813) (lf 139103053766813)) (node (lf 974959) (lf 8707664924895688933396) (lf 974959) (lf 974959))) (node (node (lf 10330320810210796666888) (lf 13086867532) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1116998273120780468) (lf 8043591158634331406380) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16577781927) (lf 1062970465587028060) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 1044936275599491108) (lf 3490079) (lf 3490079))) (node (node (lf 1564823) (lf 95663149137936) (lf 1564823) (lf 1564823)) (node (lf 1663171) (lf 7084369478396991160372) (lf 1663171) (lf 1663171)) (node (lf 1990771) (lf 101164197019656) (lf 1990771) (lf 1990771)) (node (lf 3195219) (lf 134151559610406) (lf 3195219) (lf 3195219)))) (node (node (node (lf 882786900221427845) (lf 138549404860432) (lf 15838576700) (lf 882786900221427845)) (node (lf 130303739125901) (lf 981883680853491736) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327672045637) (lf 963875879145537600) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615707) (lf 1098955282677465100) (lf 8389615707) (lf 8389615707))) (node (node (lf 10035172900632860393480) (lf 1116988376039227438) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134152768102578) (lf 810733700471226396) (lf 134152768102578) (lf 134152768102578)) (node (lf 942115) (lf 990866691188293640) (lf 942115) (lf 942115)) (node (lf 8658067521) (lf 107762072190996) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550627475) (lf 7516880931) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 963864884029259820) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7181262891) (lf 666607515668217864) (lf 7181262891) (lf 7181262891)) (node (lf 3522861) (lf 1098986069003108388) (lf 3522861) (lf 3522861))) (node (node (lf 1368227) (lf 100060658843664) (lf 1368227) (lf 1368227)) (node (lf 12027736550504384708614) (lf 864790092018352180) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528306159701) (lf 9002902895471056437256) (lf 66528306159701) (lf 66528306159701)) (node (lf 3244381) (lf 129753781469226) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13745036271623) (lf 13086851096) (lf 134153572876356) (lf 13745036271623)) (node (lf 12886327468) (lf 981890277923356696) (lf 12886327468) (lf 12886327468)) (node (lf 51133398278219) (lf 981890279399964736) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732019261) (lf 134149814779916) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12013756563) (lf 1135014320561684532) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 864776895462899740) (lf 135801968320663) (lf 135801968320663)) (node (lf 8929278100447367282850) (lf 127556167467044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 8707854076080038838292) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280076) (lf 105557411430416) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311901) (lf 1135001672419770412) (lf 68723839311901) (lf 68723839311901)) (node (lf 68727060930605) (lf 945830694041714696) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506491) (lf 1099008059235991588) (lf 3506491) (lf 3506491))) (node (node (lf 1035923583015338118) (lf 117653516156944) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385855918146) (lf 963869282075836468) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 139104933028021) (lf 666609713080860684) (lf 139104933028021) (lf 139104933028021)) (node (lf 3482023) (lf 115460666966066) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 9002893914660080746552) (lf 1597573)) (node (lf 102816082665643) (lf 981870486713761816) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249124504285601153036) (lf 100063074943030) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577781975) (lf 1098955282677268492) (lf 16577781975) (lf 16577781975))) (node (node (lf 7453250302387237781643) (lf 107212853329948) (lf 8707854110164899299410) (lf 7453250302387237781643)) (node (lf 8929061901273685835922) (lf 138546787287064) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398294557) (lf 1117012562409111628) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606975708) (lf 7748380189865518874644) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1237015) (lf 105564055633984) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 1134992876326518812) (lf 3825639449) (lf 3825639449)) (node (lf 7047274535) (lf 13288333382) (lf 7047274535) (lf 7047274535)) (node (lf 3490073) (lf 1044928579017981988) (lf 3490073) (lf 3490073))) (node (node (lf 221199) (lf 837764092583575568) (lf 221199) (lf 221199)) (node (lf 11806492703664705601568) (lf 1135002771931103278) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449731119) (lf 7453250292487068925960) (lf 7449731119) (lf 7449731119)) (node (lf 3227975) (lf 7453367402570055188518) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 102265520603152) (lf 13153894460) (lf 1409392645)) (node (lf 24741897609229) (lf 95662746484760) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605361344659) (lf 102262098198586) (lf 133605361344659) (lf 133605361344659)) (node (lf 141303956283625) (lf 7231952416195958210572) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 94568470126730) (lf 963877534184423468) (lf 94568470126730) (lf 94568470126730)) (node (lf 64325255864357) (lf 9150359765465805717532) (lf 64325255864357) (lf 64325255864357)) (node (lf 778327) (lf 138546787516500) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 7748461254658811691028) (lf 2105583) (lf 2105583))) (node (node (lf 10330428900450345582600) (lf 119859854393420) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 136352328261812) (lf 819749695416352812) (lf 136352328261812) (lf 136352328261812)) (node (lf 66528037642343) (lf 6789032397843495747592) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260709) (lf 111055640952868) (lf 3260709) (lf 3260709))) (node (node (lf 2214830097) (lf 1135002771930857488) (lf 2214830097) (lf 2214830097)) (node (lf 11953940565911115702338) (lf 9150404814656219037748) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16577896691) (lf 882780298319200264) (lf 16577896691) (lf 16577896691)) (node (lf 3391829) (lf 8560090984400371990570) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4765048839) (lf 94568939094040) (lf 111063828348996) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 864791188308672536) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12544308438262509879364) (lf 1135012667535753280) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980599019) (lf 8117450174931155845132) (lf 16980599019) (lf 16980599019))) (node (node (lf 1224996691971768328) (lf 837768497676632116) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 134152768102548) (lf 9150395794262824747036) (lf 134152768102548) (lf 134152768102548)) (node (lf 1990885) (lf 9396019212) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 9002893894868871446548) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698373275) (lf 1135024766928781398) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311931) (lf 94563637772332) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906726059) (lf 81372987424776) (lf 15906726059) (lf 15906726059)) (node (lf 3506479) (lf 1044946171204288548) (lf 3506479) (lf 3506479))) (node (node (lf 3020201989) (lf 102260219002896) (lf 3020201989) (lf 3020201989)) (node (lf 1630405) (lf 98961684267060) (lf 1630405) (lf 1630405)) (node (lf 66528306045013) (lf 9002920909869565952008) (lf 66528306045013) (lf 66528306045013)) (node (lf 3162467) (lf 101167015591986) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9195012228) (lf 136350381572120) (lf 9003056050843736145988) (lf 9195012228)) (node (lf 1573036) (lf 5235114008) (lf 1573036) (lf 1573036)) (node (lf 104576584825608357357895706) (lf 1135012667536048192) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 9003056020057410568204) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 29139004465171) (lf 100066497790006) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651826838) (lf 864776897878818844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047258181) (lf 11409285162) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 765703198936973348) (lf 3293453) (lf 3293453))) (node (node (lf 121506572230805) (lf 117653515730960) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570745373) (lf 810743595673223214) (lf 68723570745373) (lf 68723570745373)) (node (lf 110016824881924623630434348) (lf 1062924286098178056) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3326269) (lf 8560054953404329705510) (lf 3326269) (lf 3326269))) (node (node (lf 2617548809) (lf 138546787221520) (lf 2617548809) (lf 2617548809)) (node (lf 99740291233317385788735498) (lf 1135006070466052148) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9298276040563618513076) (lf 7231790286609372577804) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3277173) (lf 8707908135768241799218) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 8707773031077955321912) (lf 1597575)) (node (lf 129205167038635) (lf 810742494416699416) (lf 129205167038635) (lf 129205167038635)) (node (lf 12322848423038629232654) (lf 963870381587464246) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 2039929) (lf 7231871351402665394188) (lf 2039929) (lf 2039929))) (node (node (lf 42333143965709) (lf 107212853608476) (lf 129757136912476) (lf 42333143965709)) (node (lf 31339638579221) (lf 136347495825432) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725718556749) (lf 1135043453861691468) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056891) (lf 6567806583544469602324) (lf 1056891) (lf 1056891))) (node (node (lf 12282159251) (lf 107215269249088) (lf 12282159251) (lf 12282159251)) (node (lf 8120705081) (lf 783720900679024684) (lf 8120705081) (lf 8120705081)) (node (lf 6912794663) (lf 1044946177043005514) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 11945787428) (lf 3391773) (lf 3391773))) (node (node (lf 1319067) (lf 94563637493776) (lf 1319067) (lf 1319067)) (node (lf 1153027620231119008) (lf 1135002771931119662) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 62129856946281) (lf 8707628889501600137224) (lf 62129856946281) (lf 62129856946281)) (node (lf 3260747) (lf 8707745999584586399782) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630683653) (lf 13086851088) (lf 1098986069003108412) (lf 4630683653)) (node (lf 59926403964941) (lf 1116988373152940056) (lf 59926403964941) (lf 59926403964941)) (node (lf 1089990970752647314) (lf 102262098264122) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153058410315284712) (lf 8560117989505461846028) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3154255887) (lf 1135014320024813612) (lf 3154255887) (lf 3154255887)) (node (lf 64325524299797) (lf 783712102170083356) (lf 64325524299797) (lf 64325524299797)) (node (lf 17248788641) (lf 860285394489851912) (lf 17248788641) (lf 17248788641)) (node (lf 2056383) (lf 9002839851673342902292) (lf 2056383) (lf 2056383))) (node (node (lf 6107144219) (lf 138549404860492) (lf 6107144219) (lf 6107144219)) (node (lf 102816351084699) (lf 837764096207568940) (lf 102816351084699) (lf 102816351084699)) (node (lf 16712016103) (lf 76974940848136) (lf 16712016103) (lf 16712016103)) (node (lf 3424553) (lf 129749620326436) (lf 3424553) (lf 3424553))) (node (node (lf 4362346513) (lf 98961281417232) (lf 4362346513) (lf 4362346513)) (node (lf 97926681115943859833552900) (lf 837768491972378676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577880275) (lf 1062924286098374664) (lf 16577880275) (lf 16577880275)) (node (lf 3408215) (lf 11408998442) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13355786375) (lf 107214463729688) (lf 9002920942854914785348) (lf 13355786375)) (node (lf 16040452267) (lf 864793387331960856) (lf 16040452267) (lf 16040452267)) (node (lf 135804116164759) (lf 105560633098304) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315707) (lf 111060070252556) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570207763) (lf 107214463926324) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 819740899725983772) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990887) (lf 9932890132) (lf 1990887) (lf 1990887)) (node (lf 17249018049) (lf 115458653700116) (lf 17249018049) (lf 17249018049))) (node (node (lf 33537051025421) (lf 138551552344176) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064438813) (lf 1135001672419491884) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846250155) (lf 9002677715489687502856) (lf 16846250155) (lf 16846250155)) (node (lf 3424565) (lf 1098993765584617508) (lf 3424565) (lf 3424565))) (node (node (lf 1368103) (lf 105558753935376) (lf 1368103) (lf 1368103)) (node (lf 1908933) (lf 1116991671688069172) (lf 1908933) (lf 1908933)) (node (lf 112434676557187077582258228) (lf 9002956938666584981512) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 3178861) (lf 909824986230259762) (lf 3178861) (lf 3178861)))) (node (node (node (lf 5033271307) (lf 774708756574732316) (lf 115462277578826) (lf 5033271307)) (node (lf 92487031319405306755432466) (lf 7516815384) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003542139083) (lf 119852807864396) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 801722100888141844) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 46732801155093) (lf 1135007172595253302) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655861) (lf 85767544733724) (lf 3825655861) (lf 3825655861)) (node (lf 7315693605) (lf 882806688410271800) (lf 7315693605) (lf 7315693605)) (node (lf 3440913) (lf 882796790993436708) (lf 3440913) (lf 3440913))) (node (node (lf 121506840682637) (lf 138546786795536) (lf 121506840682637) (lf 121506840682637)) (node (lf 532543) (lf 9150395804158429397038) (lf 532543) (lf 532543)) (node (lf 139104127590573) (lf 6789149491433807593480) (lf 139104127590573) (lf 139104127590573)) (node (lf 3440961) (lf 8560090982201348735014) (lf 3440961) (lf 3440961))) (node (node (lf 7046750217) (lf 136347495596048) (lf 7046750217) (lf 7046750217)) (node (lf 128656485138570) (lf 1116991671688364084) (lf 128656485138570) (lf 128656485138570)) (node (lf 1135043461982748852) (lf 8707529812508821061644) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 3408249) (lf 945857082320977976) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 1098979471933276216) (lf 155653)) (node (lf 1333122668064718884) (lf 819740897712504856) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 59929625469003) (lf 837769591886659638) (lf 59929625469003) (lf 59929625469003)) (node (lf 7986667575) (lf 76969840771084) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476770955) (lf 819744752848519196) (lf 8707854105766852788298) (lf 11476770955)) (node (lf 133603213615283) (lf 119852807864344) (lf 133603213615283) (lf 133603213615283)) (node (lf 1126020867820241098) (lf 119852807913548) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 139105067180253) (lf 9932406804) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 99516339626117) (lf 102265520816186) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524816023607) (lf 85767544750108) (lf 66524816023607) (lf 66524816023607)) (node (lf 16443580645) (lf 120952655151164) (lf 16443580645) (lf 16443580645)) (node (lf 3277077) (lf 1044926379994693668) (lf 3277077) (lf 3277077))) (node (node (lf 990878240020267148) (lf 864776894657298448) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564859) (lf 864786791604420654) (lf 1564859) (lf 1564859)) (node (lf 1135037413930598572) (lf 91268592222216) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3178821) (lf 8707691956389057855526) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597587) (lf 13086425104) (lf 127555697705016) (lf 1597587)) (node (lf 6862972516324592599178) (lf 981879282806915096) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102158438020456222141603906) (lf 864793388674187322) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710259515448) (lf 9002758782482003574796) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 81000834017453136196747268) (lf 878300894926897196) (lf 9003074078436385194076) (lf 81000834017453136196747268)) (node (lf 29140480991253) (lf 7084324429206577840156) (lf 29140480991253) (lf 29140480991253)) (node (lf 12839352759550854397980) (lf 138546787287118) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 1007735) (lf 7231925398996240449556) (lf 1007735) (lf 1007735))) (node (node (lf 963870385950048390) (lf 1135012670153392192) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184567) (lf 810742496161595436) (lf 136902151184567) (lf 136902151184567)) (node (lf 16040911047) (lf 15838576735) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 909828284765110308) (lf 3359007) (lf 3359007))) (node (node (lf 1269903) (lf 819750793317302288) (lf 1269903) (lf 1269903)) (node (lf 680003) (lf 1116988373153480750) (lf 680003) (lf 680003)) (node (lf 1657395039200723052) (lf 8560090965708674318344) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3490127) (lf 9002956955159259398182) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10000375941) (lf 10939662352) (lf 14093533244) (lf 10000375941)) (node (lf 11068532865973856010252) (lf 98961147199512) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 64327135158341) (lf 9298276008120105762874) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410180968632) (lf 990868890009960460) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 95667109314694) (lf 95668451049518) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322573461) (lf 7084360458003596869660) (lf 134702322573461) (lf 134702322573461)) (node (lf 876647) (lf 12818907144) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 1098959680723976212) (lf 2105473) (lf 2105473))) (node (node (lf 10537361547) (lf 138549404860494) (lf 10537361547) (lf 10537361547)) (node (lf 1126004372998078634) (lf 9298023798844391161900) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8255283307) (lf 6124985639985762959368) (lf 8255283307) (lf 8255283307)) (node (lf 3375405) (lf 990899676335603748) (lf 3375405) (lf 3375405))) (node (node (lf 319523) (lf 1116991671687872528) (lf 319523) (lf 319523)) (node (lf 12027736550504854511682) (lf 864790089602433076) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9224480056519836713138) (lf 8560172030501967134728) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3440987) (lf 9002893906963499352106) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13356032135) (lf 5100560408) (lf 120959433146436) (lf 13356032135)) (node (lf 131403384971431) (lf 105558217064472) (lf 131403384971431) (lf 131403384971431)) (node (lf 135254360244374) (lf 1116998268757901376) (lf 135254360244374) (lf 135254360244374)) (node (lf 2072701) (lf 120955675049996) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 98966986162228) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 837755300114546716) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925283) (lf 1564708) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 127553281785876) (lf 3219847) (lf 3219847))) (node (node (lf 51131384569869) (lf 98959536357392) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311925) (lf 963864885774172204) (lf 68723839311925) (lf 68723839311925)) (node (lf 68726792478765) (lf 74770817515528) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359035) (lf 1062970465587003428) (lf 3359035) (lf 3359035))) (node (node (lf 127005875364007) (lf 1135012667535654928) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 98963563331636) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905641320629) (lf 8707854069482969071624) (lf 136905641320629) (lf 136905641320629)) (node (lf 3408241) (lf 107764085456946) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 8117450199120411656248) (lf 1138821)) (node (lf 90068884532267570048622626) (lf 85767141687320) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 51132458639373) (lf 100060793241654) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712130743) (lf 990868890009763852) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476885643) (lf 89620667269148) (lf 127557442535506) (lf 11476885643)) (node (lf 8929061901273753084066) (lf 119852807913496) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1810525) (lf 117655261069388) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 6567788569145960087572) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 98966046916740) (lf 1116994973108994106) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362543157) (lf 981870486714220572) (lf 4362543157) (lf 4362543157)) (node (lf 16443547845) (lf 1044942878508122180) (lf 16443547845) (lf 16443547845)) (node (lf 3408153) (lf 93462515236900) (lf 3408153) (lf 3408153))) (node (node (lf 270351) (lf 1134992876326060048) (lf 270351) (lf 270351)) (node (lf 11806208975238779568160) (lf 95663149383726) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7584211047) (lf 9002758780282980319240) (lf 7584211047) (lf 7584211047)) (node (lf 3342661) (lf 1044926379994873894) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409359877) (lf 95668450738192) (lf 9003002001051137835064) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 810743593928343576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361377491) (lf 9298023806540972556346) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775554793) (lf 97865930522636) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 774704907278172292) (lf 107213927055404) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33538930286613) (lf 7895981168451274506268) (lf 33538930286613) (lf 33538930286613)) (node (lf 16980353181) (lf 119854284357716) (lf 16980353181) (lf 16980353181)) (node (lf 115457138689183988937637950) (lf 9002812830075578630164) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10330428900450345598996) (lf 13086916684) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1116998273120780468) (lf 810742498443296812) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15503777959) (lf 5460866824533992112136) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 1062950674377408548) (lf 3522847) (lf 3522847))) (node (node (lf 855771900466610318) (lf 963865983540641808) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1728707) (lf 819754093328646196) (lf 1728707) (lf 1728707)) (node (lf 7852679251) (lf 8560117987306438590472) (lf 7852679251) (lf 7852679251)) (node (lf 3277139) (lf 8560280133385698639910) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1105927) (lf 138551552344080) (lf 16375513148) (lf 1105927)) (node (lf 15906218125) (lf 98963563118616) (lf 15906218125) (lf 15906218125)) (node (lf 51132995510293) (lf 981890277923455040) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615675) (lf 7453367388276404027404) (lf 8389615675) (lf 8389615675))) (node (node (lf 1224988445433233416) (lf 1135002774548742190) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1098979476296319124) (lf 7896017197248293535772) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 106994141370981130044981282) (lf 1044909887320743944) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 8117450179329202356244) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111123) (lf 10939662420) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026805) (lf 981879282807177260) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040960235) (lf 7231790284410349322248) (lf 16040960235) (lf 16040960235)) (node (lf 3359023) (lf 13288128548) (lf 3359023) (lf 3359023))) (node (node (lf 1400995) (lf 100061195714576) (lf 1400995) (lf 1400995)) (node (lf 15503909063) (lf 9150449850652492824628) (lf 15503909063) (lf 15503909063)) (node (lf 68727597867109) (lf 111059801817096) (lf 68727597867109) (lf 68727597867109)) (node (lf 3277149) (lf 134151828045866) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13745036271621) (lf 13086867480) (lf 8707854102468317904964) (lf 13745036271621)) (node (lf 12886327468) (lf 105560632983576) (lf 12886327468) (lf 12886327468)) (node (lf 104576584825608357357961290) (lf 9150566950839874437184) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 70926889558125) (lf 8707854071681992327180) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161240211) (lf 837769597188259894) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 864776895597117468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876069) (lf 882796792805621798) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 9003001981259928535060) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663780156267462668) (lf 5100470288) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33538661785629) (lf 9298276000423524368428) (lf 33538661785629) (lf 33538661785629)) (node (lf 62129722466349) (lf 9127100424) (lf 62129722466349) (lf 62129722466349)) (node (lf 3178813) (lf 6567806593440074252326) (lf 3178813) (lf 3178813))) (node (node (lf 1035927981061849222) (lf 119852807847952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 981883680853753908) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905641205941) (lf 6124985642184786214924) (lf 136905641205941) (lf 136905641205941)) (node (lf 3506545) (lf 127555295051826) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 108863999754296) (lf 1138823)) (node (lf 96218878664843) (lf 85769423388696) (lf 96218878664843) (lf 96218878664843)) (node (lf 12249124504285601103884) (lf 1116992771199696950) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577781943) (lf 6567788564747913576460) (lf 16577781943) (lf 16577781943))) (node (node (lf 1155085) (lf 89620667334684) (lf 9003002015344788996178) (lf 1155085)) (node (lf 1482805) (lf 119854284357656) (lf 1482805) (lf 1482805)) (node (lf 68725718605901) (lf 1135026961187029068) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606910172) (lf 91269397528596) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3691192343) (lf 105558217089088) (lf 3691192343) (lf 3691192343)) (node (lf 8120639541) (lf 9298140883638609985564) (lf 8120639541) (lf 8120639541)) (node (lf 7449927751) (lf 990900776048754758) (lf 7449927751) (lf 7449927751)) (node (lf 3522841) (lf 828760191729549348) (lf 3522841) (lf 3522841))) (node (node (lf 778267) (lf 864785690750451728) (lf 778267) (lf 778267)) (node (lf 11806492703664705568800) (lf 95663149400110) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943791) (lf 93467615510536) (lf 16040943791) (lf 16040943791)) (node (lf 3342663) (lf 7748515307749944885286) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 105564055535632) (lf 990899676335603772) (lf 2483134469)) (node (lf 59926403964965) (lf 95663149137944) (lf 59926403964965) (lf 59926403964965)) (node (lf 1089990970954113218) (lf 1116994970222952506) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 141303956283577) (lf 7453313345080875483148) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 774704907278172292) (lf 981891932693938220) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864341) (lf 9297933718055750565916) (lf 64325255864341) (lf 64325255864341)) (node (lf 778319) (lf 1135043453861691504) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 101165002326036) (lf 2105535) (lf 2105535))) (node (node (lf 1269787) (lf 10939662412) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 819749695819005996) (lf 1531963) (lf 1531963)) (node (lf 8121032807) (lf 630578718649188360) (lf 8121032807) (lf 8121032807)) (node (lf 3309861) (lf 491556) (lf 3309861) (lf 3309861))) (node (node (lf 4362346525) (lf 819754091852234768) (lf 4362346525) (lf 4362346525)) (node (lf 11953868503918561476612) (lf 9297978767246163886132) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16846332147) (lf 9127297032) (lf 16846332147) (lf 16846332147)) (node (lf 3424597) (lf 828755793951522858) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9597689991) (lf 107213926793240) (lf 8117477227315245695044) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 100060658843672) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12544308438262509879316) (lf 105558754050112) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980599003) (lf 8560172032700990390284) (lf 16980599003) (lf 16980599003))) (node (node (lf 1204243) (lf 864790095440904244) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 9297969746852769595420) (lf 1499191) (lf 1499191)) (node (lf 1876163) (lf 990868890211549196) (lf 1876163) (lf 1876163)) (node (lf 2105597) (lf 111060607123476) (lf 2105597) (lf 2105597))) (node (node (lf 8043618171440365453450) (lf 119859854573658) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504365) (lf 981879282807193644) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040943819) (lf 8117233999950018412552) (lf 16040943819) (lf 16040943819)) (node (lf 3522863) (lf 1062960569982205988) (lf 3522863) (lf 3522863))) (node (node (lf 3557072901) (lf 1135009369000722448) (lf 3557072901) (lf 3557072901)) (node (lf 15637995717) (lf 963869282075770932) (lf 15637995717) (lf 15637995717)) (node (lf 66528305913909) (lf 115457848393736) (lf 66528305913909) (lf 66528305913909)) (node (lf 3260771) (lf 8560118010396182773810) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1138699) (lf 136352529055768) (lf 9003074065242245660740) (lf 1138699)) (node (lf 1466419) (lf 5637767192) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 9298276011418640646208) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 9003074034455920082956) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 29139004497941) (lf 107214598438966) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 9150449837458353291292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047258149) (lf 1044940128319766570) (lf 7047258149) (lf 7047258149)) (node (lf 3326221) (lf 801731996492808228) (lf 3326221) (lf 3326221))) (node (node (lf 121506572230797) (lf 119852807421968) (lf 121506572230797) (lf 121506572230797)) (node (lf 95507501207548606221221916) (lf 810743596075876398) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 110016824868412175078228012) (lf 1098953083654012936) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3350935) (lf 801731997163995174) (lf 3350935) (lf 3350935))) (node (node (lf 7046750245) (lf 5637783568) (lf 7046750245) (lf 7046750245)) (node (lf 129207314768011) (lf 963869283820683316) (lf 129207314768011) (lf 129207314768011)) (node (lf 1135043461982863540) (lf 7453151215494289850380) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3309941) (lf 9003056040948131495986) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1204363) (lf 3473791) (lf 115461069619256) (lf 1204363)) (node (lf 129204227498123) (lf 864785690750451736) (lf 129204227498123) (lf 129204227498123)) (node (lf 12322920488879339945998) (lf 100063075008566) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 66528440393833) (lf 7453232280287582666764) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 42334217707533) (lf 1116982328255512604) (lf 134155183489116) (lf 42334217707533)) (node (lf 64325255864371) (lf 138546787516440) (lf 64325255864371) (lf 64325255864371)) (node (lf 51132995575837) (lf 117653516222542) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056887) (lf 7231889370199221420052) (lf 1056887) (lf 1056887))) (node (node (lf 14429642899) (lf 105564055699520) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023577) (lf 6715425585324827770924) (lf 66524816023577) (lf 66524816023577)) (node (lf 16040927463) (lf 1062960569982378058) (lf 16040927463) (lf 16040927463)) (node (lf 3440925) (lf 1044932977064558628) (lf 3440925) (lf 3440925))) (node (node (lf 1319063) (lf 94565516541968) (lf 1319063) (lf 1319063)) (node (lf 1597507) (lf 981880382318870574) (lf 1597507) (lf 1597507)) (node (lf 70926084186217) (lf 801715504489578504) (lf 70926084186217) (lf 70926084186217)) (node (lf 3293515) (lf 9002893904764476096550) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630814725) (lf 10939383824) (lf 13556596796) (lf 4630814725)) (node (lf 33538124849165) (lf 1135002771930857496) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929206034056095482002) (lf 1116994970223018042) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445854497302812360888) (lf 8707691942095406694412) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5301739535) (lf 810743601377476654) (lf 5301739535) (lf 5301739535)) (node (lf 64324987297813) (lf 783712102706954268) (lf 64324987297813) (lf 64324987297813)) (node (lf 2105505) (lf 801715506838388744) (lf 2105505) (lf 2105505)) (node (lf 2023663) (lf 882786895388966932) (lf 2023663) (lf 2023663))) (node (node (lf 6107127827) (lf 138551552344140) (lf 6107127827) (lf 6107127827)) (node (lf 138001260109995) (lf 9150422824656682041388) (lf 138001260109995) (lf 138001260109995)) (node (lf 16712016101) (lf 8117197971152999383048) (lf 16712016101) (lf 16712016101)) (node (lf 3522857) (lf 134148203708452) (lf 3522857) (lf 3522857))) (node (node (lf 12953329821) (lf 98961684070416) (lf 12953329821) (lf 12953329821)) (node (lf 15369543813) (lf 837768492375031860) (lf 15369543813) (lf 15369543813)) (node (lf 16577880243) (lf 1098953083654209544) (lf 16577880243) (lf 16577880243)) (node (lf 3424599) (lf 1062942977796046890) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208351879) (lf 100066497314840) (lf 115461874925636) (lf 11208351879)) (node (lf 11745419407) (lf 102259682131992) (lf 11745419407) (lf 11745419407)) (node (lf 135804116066455) (lf 1116998268757852224) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250203) (lf 8117477196528920117260) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570453523) (lf 107214463942708) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957927) (lf 7084387479601361141788) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892547) (lf 990873288258060308) (lf 1892547) (lf 1892547)) (node (lf 2105537) (lf 8117513229723985657876) (lf 2105537) (lf 2105537))) (node (node (lf 18143888187405) (lf 1135043458626453624) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860077) (lf 981879282807242796) (lf 68723570860077) (lf 68723570860077)) (node (lf 15772246187) (lf 747672307484622856) (lf 15772246187) (lf 15772246187)) (node (lf 3359031) (lf 15570108452) (lf 3359031) (lf 3359031))) (node (node (lf 3691372583) (lf 963875879145439248) (lf 3691372583) (lf 3691372583)) (node (lf 1613961) (lf 1135006070465986612) (lf 1613961) (lf 1613961)) (node (lf 112434528969722038816768052) (lf 127552476479496) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3244397) (lf 11945869362) (lf 3244397) (lf 3244397)))) (node (node (node (lf 5033385995) (lf 878296495806578716) (lf 120959835799626) (lf 5033385995)) (node (lf 102816619602099) (lf 136347495530520) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510733373595) (lf 7516831820) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852565098911132447113276) (lf 828743699055018004) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 46732801187861) (lf 1135014320695902262) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813337) (lf 963856087936237596) (lf 31339772813337) (lf 31339772813337)) (node (lf 7852564549) (lf 12348547128) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 909818389160312868) (lf 3457297) (lf 3457297))) (node (node (lf 121506572181645) (lf 774704900767711248) (lf 121506572181645) (lf 121506572181645)) (node (lf 516155) (lf 9297969756748374245422) (lf 516155) (lf 516155)) (node (lf 138554371817700) (lf 747672308961034248) (lf 138554371817700) (lf 138554371817700)) (node (lf 3473729) (lf 828753594928267302) (lf 3473729) (lf 3473729))) (node (node (lf 3825508361) (lf 138546787287056) (lf 3825508361) (lf 3825508361)) (node (lf 1053962173196812426) (lf 1135006070466281524) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2023543) (lf 747674506507878412) (lf 2023543) (lf 2023543)) (node (lf 3424633) (lf 12348522552) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155659) (lf 3187075) (lf 7453367412465659838520) (lf 155659)) (node (lf 1333122668064718856) (lf 837755296490422296) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 51132458688525) (lf 864791189114060854) (lf 51132458688525) (lf 51132458688525)) (node (lf 16712130803) (lf 882782497342259212) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624254603) (lf 878301993364799516) (lf 8707908148962381332554) (lf 13624254603)) (node (lf 102816619585683) (lf 7516831768) (lf 102816619585683) (lf 102816619585683)) (node (lf 1126020867820241050) (lf 7516880972) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 141304224719085) (lf 1044916484390027284) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 810733704834072708) (lf 963872585778118714) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655833) (lf 963856087936253980) (lf 3825655833) (lf 3825655833)) (node (lf 15638241477) (lf 127556167467068) (lf 15638241477) (lf 15638241477)) (node (lf 3293461) (lf 1062940778772611108) (lf 3293461) (lf 3293461))) (node (node (lf 990879889489035404) (lf 85767007469584) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564855) (lf 864786793483468846) (lf 1564855) (lf 1564855)) (node (lf 138554371768492) (lf 8117315064743311228936) (lf 138554371768492) (lf 138554371768492)) (node (lf 3227973) (lf 9002839861568947552294) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7158066364012550996100) (lf 89620666875920) (lf 129754720993336) (lf 7158066364012550996100)) (node (lf 8633913991695816810658) (lf 94565516541976) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102157552558725185994768402) (lf 8043645209526441345082) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872496543863466164280) (lf 765688906493804556) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 81000834017453136398098436) (lf 878301994438541356) (lf 9003074085033454960744) (lf 81000834017453136398098436)) (node (lf 64324987412517) (lf 774704902915325980) (lf 64324987412517) (lf 64324987412517)) (node (lf 16980353243) (lf 981902372551442510) (lf 16980353243) (lf 16980353243)) (node (lf 1007727) (lf 97866467393556) (lf 1007727) (lf 1007727))) (node (node (lf 31337759285257) (lf 1135014321366990912) (lf 31337759285257) (lf 31337759285257)) (node (lf 136902151184565) (lf 810742496564248620) (lf 136902151184565) (lf 136902151184565)) (node (lf 16040911015) (lf 16375513183) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 12348489764) (lf 3440927) (lf 3440927))) (node (node (lf 1564827) (lf 95662612267024) (lf 1564827) (lf 1564827)) (node (lf 1614019) (lf 1135002771931398190) (lf 1614019) (lf 1614019)) (node (lf 1657395039200723048) (lf 9002812823478508863496) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3539279) (lf 127554489745446) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13221601413) (lf 13087146000) (lf 14764703804) (lf 13221601413)) (node (lf 11611234445) (lf 98961281417240) (lf 11611234445) (lf 11611234445)) (node (lf 46734814781461) (lf 105558351380544) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056315) (lf 1044912086343712780) (lf 2056315) (lf 2056315))) (node (node (lf 18143082815497) (lf 963865988708352046) (lf 18143082815497) (lf 18143082815497)) (node (lf 134702591025301) (lf 810733699934355484) (lf 134702591025301) (lf 134702591025301)) (node (lf 942187) (lf 9127583752) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 7453367392674450538516) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550643867) (lf 138551552344142) (lf 12550643867) (lf 12550643867)) (node (lf 1126004372998078618) (lf 94563235102764) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315742795) (lf 6567707497755597504520) (lf 7315742795) (lf 7315742795)) (node (lf 3391789) (lf 1044942872669356068) (lf 3391789) (lf 3391789))) (node (node (lf 352291) (lf 1135006070465789968) (lf 352291) (lf 352291)) (node (lf 12027664488512300269574) (lf 864790089736650804) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2007157) (lf 8707745983091911983112) (lf 2007157) (lf 2007157)) (node (lf 3473755) (lf 8707773023381373927466) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7305658333200028598407) (lf 10939367448) (lf 127556503011396) (lf 7305658333200028598407)) (node (lf 8781505959233624260750) (lf 105558351282200) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108003719927611542) (lf 1135012667535818816) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727732084845) (lf 127552744914956) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013723795) (lf 107214464221236) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 9150422815860589019164) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990851) (lf 778276) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 129752305074196) (lf 3227907) (lf 3227907))) (node (node (lf 85837127537679366701088780) (lf 100059182202896) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35738221912093) (lf 981879284283686956) (lf 35738221912093) (lf 35738221912093)) (node (lf 68727060930661) (lf 882780298319003656) (lf 68727060930661) (lf 68727060930661)) (node (lf 3391803) (lf 1062977062656868388) (lf 3391803) (lf 3391803))) (node (node (lf 819750800901554310) (lf 5235114000) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 43435877294091) (lf 1116991671688085556) (lf 43435877294091) (lf 43435877294091)) (node (lf 139104664576181) (lf 8707908112678497615880) (lf 139104664576181) (lf 139104664576181)) (node (lf 3441009) (lf 8560172053591711318066) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 8560172056890246201400) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 85767544340504) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 100061195894838) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880279) (lf 1044912086343516172) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624369291) (lf 107212853313564) (lf 129756465823826) (lf 13624369291)) (node (lf 8929043885775664726162) (lf 7516880920) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133398294605) (lf 1117010363385823308) (lf 51133398294605) (lf 51133398294605)) (node (lf 9445872513900345131228) (lf 747678906030800916) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 810733704834072708) (lf 1135014320964337722) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953542169) (lf 85769423847452) (lf 35737953542169) (lf 35737953542169)) (node (lf 1099008067021611204) (lf 1044942872669577284) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3424537) (lf 11408850980) (lf 3424537) (lf 3424537))) (node (node (lf 778273) (lf 810742494416699408) (lf 778273) (lf 778273)) (node (lf 11806492703664705601592) (lf 95665028431918) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7584211023) (lf 765686707470549000) (lf 7584211023) (lf 7584211023)) (node (lf 3162439) (lf 1062940778772791334) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483101701) (lf 98966985670672) (lf 8707908139066776682552) (lf 2483101701)) (node (lf 1417261) (lf 864786790262095896) (lf 1417261) (lf 1417261)) (node (lf 120410953375891) (lf 102259816497210) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775554745) (lf 8560090967907697573900) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85771370446980) (lf 107213927071788) (lf 85771370446980) (lf 85771370446980)) (node (lf 64325524332597) (lf 8043555121041219354652) (lf 64325524332597) (lf 64325524332597)) (node (lf 138553297944732) (lf 1135026961187029076) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105595) (lf 828743699323617300) (lf 2105595) (lf 2105595))) (node (node (lf 10330428896601853558792) (lf 117658683621452) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 136351858475188) (lf 9150395803058917769260) (lf 136351858475188) (lf 136351858475188)) (node (lf 9076870068535266164902) (lf 630578717038575624) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178789) (lf 1098979471933243428) (lf 3178789) (lf 3178789))) (node (node (lf 1318945) (lf 95665028186128) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 819754093865517108) (lf 1613893) (lf 1613893)) (node (lf 7852679219) (lf 8707691939896383438856) (lf 7852679219) (lf 7852679219)) (node (lf 3342675) (lf 8707908129171172032550) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2617319431) (lf 89620666875928) (lf 1062970465587003452) (lf 2617319431)) (node (lf 129753983303820) (lf 1116991671687872536) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327672045589) (lf 105560633081920) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255135803) (lf 7748515293456293724172) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971784716) (lf 819754099167117364) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1098979476296319124) (lf 8043591149838238384156) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1892581) (lf 1098953083654234120) (lf 1892581) (lf 1892581)) (node (lf 8658034753) (lf 8560172037099036901396) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550627467) (lf 7516880963) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026797) (lf 94565516804140) (lf 35738222026797) (lf 35738222026797)) (node (lf 16846266603) (lf 7453151213295266594824) (lf 16846266603) (lf 16846266603)) (node (lf 3440943) (lf 13556596772) (lf 3440943) (lf 3440943))) (node (node (lf 1466531) (lf 864793387331960848) (lf 1466531) (lf 1466531)) (node (lf 14430036103) (lf 9298023803242437673012) (lf 14430036103) (lf 14430036103)) (node (lf 68727597867093) (lf 8560199052099731406856) (lf 68727597867093) (lf 68727597867093)) (node (lf 3318163) (lf 8707854088174666743850) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1140924421) (lf 10939662360) (lf 9003002007648207601732) (lf 1140924421)) (node (lf 1425580) (lf 1116998268757737496) (lf 1425580) (lf 1425580)) (node (lf 104575551798932480008470554) (lf 9298140903429819285568) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329366109) (lf 9003001976861882023948) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161436819) (lf 100066497495094) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 864776895999770652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7315726437) (lf 12819152934) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 8707908119275567382548) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663781805736230924) (lf 5234688016) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570810925) (lf 7084360467899201519662) (lf 68723570810925) (lf 68723570810925)) (node (lf 68726792233005) (lf 990866690986508296) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277117) (lf 765703200144965670) (lf 3277117) (lf 3277117))) (node (node (lf 8486322024707295297670) (lf 7516815376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 98963563380788) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104664461493) (lf 6567707499954620760076) (lf 139104664461493) (lf 139104664461493)) (node (lf 3539313) (lf 129754318340146) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 111063023042616) (lf 1204359)) (node (lf 129204361732267) (lf 1116978477548142616) (lf 129204361732267) (lf 129204361732267)) (node (lf 61028197556295) (lf 1135007169977614390) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577650871) (lf 6789149493632830849036) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944059559947) (lf 107212853379100) (lf 9003056058540317540434) (lf 15944059559947)) (node (lf 33538930286643) (lf 1117012562409111576) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398229021) (lf 136347495825484) (lf 51133398229021) (lf 51133398229021)) (node (lf 1139548161054703836) (lf 8560036929110215540756) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5838675991) (lf 107215269232704) (lf 5838675991) (lf 5838675991)) (node (lf 66524279119897) (lf 1134992876326748188) (lf 66524279119897) (lf 66524279119897)) (node (lf 7449927719) (lf 13556768842) (lf 7449927719) (lf 7449927719)) (node (lf 3244315) (lf 97860561813540) (lf 3244315) (lf 3244315))) (node (node (lf 188431) (lf 94563100622864) (lf 188431) (lf 188431)) (node (lf 12953526433) (lf 95665028448302) (lf 12953526433) (lf 12953526433)) (node (lf 16040911023) (lf 8117333079141820743688) (lf 16040911023) (lf 16040911023)) (node (lf 3162443) (lf 107763280150566) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 107215269134352) (lf 1044942872669356092) (lf 4630618117)) (node (lf 33538124898317) (lf 981880382318559256) (lf 33538124898317) (lf 33538124898317)) (node (lf 981902380672499858) (lf 1135009369000869946) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905641238713) (lf 101164465455116) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 94568470126724) (lf 107213927350316) (lf 94568470126724) (lf 94568470126724)) (node (lf 33538661720085) (lf 6641611578635998052380) (lf 33538661720085) (lf 33538661720085)) (node (lf 2105565) (lf 74773166325768) (lf 2105565) (lf 2105565)) (node (lf 2056439) (lf 8117396136133673811988) (lf 2056439) (lf 2056439))) (node (node (lf 1946378259) (lf 13087146060) (lf 1946378259) (lf 1946378259)) (node (lf 33539064487979) (lf 819749697698054188) (lf 33539064487979) (lf 33539064487979)) (node (lf 66528037642341) (lf 7231754255613330292744) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326245) (lf 120952453562404) (lf 3326245) (lf 3326245))) (node (node (lf 2214797329) (lf 864790088797028368) (lf 2214797329) (lf 2214797329)) (node (lf 11953940561512599404548) (lf 7084387492795500675124) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443662547) (lf 990866690986704904) (lf 16443662547) (lf 16443662547)) (node (lf 3539285) (lf 101166478721066) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10134560903) (lf 95668450738200) (lf 8560199085085080240196) (lf 10134560903)) (node (lf 11745452199) (lf 100061195714584) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 963875879145553984) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 8707745985290935238668) (lf 16980598971) (lf 16980598971))) (node (node (lf 1812111379) (lf 98961147199523) (lf 1812111379) (lf 1812111379)) (node (lf 93694038668630720082395158) (lf 7084369465202851627036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1876131) (lf 1062926485121916940) (lf 1876131) (lf 1876131)) (node (lf 17249050817) (lf 8117477200926966628372) (lf 17249050817) (lf 17249050817))) (node (node (lf 1286173) (lf 1135026965952036954) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 94565516820524) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040943787) (lf 8559955857719852957704) (lf 16040943787) (lf 16040943787)) (node (lf 3162419) (lf 14093533220) (lf 3162419) (lf 3162419))) (node (node (lf 6778429477) (lf 105558217064464) (lf 6778429477) (lf 6778429477)) (node (lf 1908935) (lf 981883680853688372) (lf 1908935) (lf 1908935)) (node (lf 68727329169461) (lf 8560235080896750436360) (lf 68727329169461) (lf 68727329169461)) (node (lf 3309923) (lf 9002839868166017318962) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1006739467) (lf 138549404860440) (lf 115462009143366) (lf 1006739467)) (node (lf 32439284441139) (lf 117653516156952) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003542139091) (lf 5637783628) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419772) (lf 747678904554389524) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 46731190542357) (lf 1116992774085738550) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 9298023790048298139676) (lf 1515577) (lf 1515577)) (node (lf 7852630117) (lf 1044940128856637490) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 828753594659684388) (lf 3375377) (lf 3375377))) (node (node (lf 88521223348365) (lf 7516389392) (lf 88521223348365) (lf 88521223348365)) (node (lf 95509714830349899919687724) (lf 8043591159733843034158) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 110016824881924623227781164) (lf 6272640657369000624136) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3375425) (lf 7231925408891845099558) (lf 3375425) (lf 3375425))) (node (node (lf 3825524745) (lf 117653516173328) (lf 3825524745) (lf 3825524745)) (node (lf 128657491845314) (lf 981883682330198068) (lf 128657491845314) (lf 128657491845314)) (node (lf 1117027414004498612) (lf 81373255860236) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 3252619) (lf 882806686598266936) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335435) (lf 3506559) (lf 8117513249515194957880) (lf 1335435)) (node (lf 102816082649227) (lf 94563100622872) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322920488879339913230) (lf 1135007169977679926) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528440295481) (lf 91268860657676) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 42334217805837) (lf 1116999920441557020) (lf 129757942218856) (lf 42334217805837)) (node (lf 33538661834789) (lf 1135043453861691416) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725718556701) (lf 119852807913550) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056879) (lf 8707628896098669903892) (lf 1056879) (lf 1056879))) (node (node (lf 12282159239) (lf 981891934036115520) (lf 12282159239) (lf 12282159239)) (node (lf 8120639513) (lf 6862999537914772619308) (lf 8120639513) (lf 8120639513)) (node (lf 16577798375) (lf 14093639762) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 1098976173398310948) (lf 3473693) (lf 3473693))) (node (node (lf 1319055) (lf 1116987273641295888) (lf 1319055) (lf 1319055)) (node (lf 565315) (lf 95665028497454) (lf 565315) (lf 565315)) (node (lf 13577380161132323242088) (lf 7231925392399170682888) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490125) (lf 8707773021182350671910) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9463472261) (lf 13086867472) (lf 990902974870536252) (lf 9463472261)) (node (lf 59927477723173) (lf 819754091852234776) (lf 59927477723173) (lf 59927477723173)) (node (lf 51132995625029) (lf 1135009369000935482) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058410315284664) (lf 882782497342455820) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5301985295) (lf 819750800632234030) (lf 5301985295) (lf 5301985295)) (node (lf 93091568025198314593337364) (lf 783712104586002460) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 17181671584) (lf 74773166522376) (lf 17181671584) (lf 17181671584)) (node (lf 2023615) (lf 9932603412) (lf 2023615) (lf 2023615))) (node (node (lf 6107389979) (lf 10939433038) (lf 6107389979) (lf 6107389979)) (node (lf 138001260109979) (lf 864785691555921964) (lf 138001260109979) (lf 138001260109979)) (node (lf 136355080093924) (lf 8559919828922833928200) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162411) (lf 909834881834975268) (lf 3162411) (lf 3162411))) (node (node (lf 1319069) (lf 963869282075574288) (lf 1319069) (lf 1319069)) (node (lf 125357547602052) (lf 8043618184630142189620) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846315731) (lf 7453367386077380771848) (lf 16846315731) (lf 16846315731)) (node (lf 3490135) (lf 107763548586026) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13355835527) (lf 107214597963800) (lf 8117513256112264724548) (lf 13355835527)) (node (lf 16040452263) (lf 102260219002904) (lf 16040452263) (lf 16040452263)) (node (lf 135254360342726) (lf 1135012667535769664) (lf 135254360342726) (lf 135254360342726)) (node (lf 16846250171) (lf 8707773006888699510796) (lf 16846250171) (lf 16846250171))) (node (node (lf 10134659219) (lf 963869287243235380) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 837755297698627612) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892515) (lf 6375833636) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 8560235087493820203028) (lf 3162371) (lf 3162371))) (node (node (lf 33537050976269) (lf 85763786211344) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 94565516869676) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224444023324234301610) (lf 765686706262540296) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424567) (lf 15838576676) (lf 3424567) (lf 3424567))) (node (node (lf 3691307015) (lf 981890277923356688) (lf 3691307015) (lf 3691307015)) (node (lf 1908873) (lf 98961684283444) (lf 1908873) (lf 1908873)) (node (lf 112434676543674628493180980) (lf 129751499767816) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3260781) (lf 1044932977064640562) (lf 3260781) (lf 3260781)))) (node (node (node (lf 5033517067) (lf 783715955829489692) (lf 127556905664586) (lf 5033517067)) (node (lf 100617462112403) (lf 138546787221528) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003407855819) (lf 136347495546956) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792886373586534460) (lf 81367887282196) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 83418980840614172431630340) (lf 102265520750650) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279136309) (lf 85769423781916) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852564517) (lf 12348809272) (lf 7852564517) (lf 7852564517)) (node (lf 3490065) (lf 945847186716147748) (lf 3490065) (lf 3490065))) (node (node (lf 720662262378037388) (lf 783712100156669968) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 516151) (lf 819750797209681966) (lf 516151) (lf 516151)) (node (lf 1135037413930598572) (lf 7231871349203642138632) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3506497) (lf 7231952430489609371686) (lf 3506497) (lf 3506497))) (node (node (lf 7046897701) (lf 774704900767711256) (lf 7046897701) (lf 7046897701)) (node (lf 51132458688581) (lf 9298276004821570879540) (lf 51132458688581) (lf 51132458688581)) (node (lf 8121147507) (lf 765688905285795852) (lf 8121147507) (lf 8121147507)) (node (lf 3449251) (lf 990893079265771576) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p31754 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48c30b83d908c9446e1188ffca21b1eb486e90290a2616b480e84c9098e01d400e84ed09aa134c88687850dc21e5c88ac3f108d210ea887d0dd2052144c2639027221e08e47fe510f89da4452885c3af21ba14c420190e30a1d144e3d6910b204e142c8058513221e3edc04280912285444620683ff224d443e289910b204e3c9c0e1850b201644e43d68075003a003486e902909da135c2698ffd046244f439787350dc21bb439f878b221e38dc043824d202e02dc1ff854b204608440be8335066e0b4c888510f8a26442c813850b20160e7c89c87ad003a437481484ed0806103480b90230772440e26a84d3088a446a289d10b204e142c805839f1e4e070c3d68075003a005486e902909da1354267910d0f0a1b843cb87d321c638dc0438085202e3edc2a584cd07e2144c2348f810a2240541e884d709aa134c26781ed08764412871c4ed21ba40a43d6850b201644343c586ed0e6a1e1c37486f11e4e44e400a90e3202e44ac3c286e10e7e3c9c0e18075002a135c26782330a9607d410791031f01438e0e18075003a00340488fb70466029488381d902ae438c75a510b8ac2437429883dd0a1d440e12881ea8f5b44c486e9029225e135c26a8f272216440c8058043004e451c8a08eb50072142c81381c309da1344267910f03d63edc1288549046a076439787330dc21bac39f820f00fe1eb480b51478b5a16bc80e80ef1fa54516337844f0bbd1eb63d683fca28344bc896513f838600d412081d8a217135c26a82bd054e3ad47e9804101c6009a881d10b21ba40a426a84d1227e1cbc37087a9228200fc0208e371d6a100c2068451202e408c88183fca28344fc39a86ed0f163c9c01e839f225e437481484ed09ae135401391411d6a11441dc51439c6e100c80b51418e6a1bb43c5839f21ba40a427680e5203a11141dc513f9e4e00f40e1912f09da0764887822f1f6e08cc71b913b807e02c2885cf27007a0e7c0e1912f21ba40a489d803f008238dc75a910b0f161bb439a9107046644aa89dcf27007a44bc86e902909da135c26a802722761e2c3768735225600f47fe913d83860ae411881d8a2770e7c88583bb1d6a1114072901ca273142c793803d201544c68988f80a26f02b40b88177035944be8978f26a26b0edc2ba878722671fdc3ee513183ea3c9a897c05903ea3e02890c2b90ce2177a889c15702114376284902721ba4484793850d201600f40e184ed222607640fa82011f0236ac02c912d1d6a0adc7fe5117a22e1cfa896c04100e5444e79385092226409a895d10f1f6d444e11f8ffca21f135c26781f522254376793850d201600f41cf8509204e13b489483b71e4e1424813910f00ea00540e184d7099e1e14370873f03ea3e040f5825704a243747db51298802103c893d017010e38da890c7350dda1e2c793850d201600f41cf84ed22423ad41db840b081e408c71b912582fa448e02280aea2431cd4376878b1e4e1434805803d073e13b4890901708020eda890c50d20161354268912322420ff2891cf270a1a402c01e839f09da0ee2890c447089a44823d6c7ad089e1124890d02308ea40723d6c7ad0fe6440c2ef866f2045447e15c8ffca23b185c09182f0a237407423a843aa2331e5c88bc8070f0944562ba86711ff9444e7c0825703d544461488fd2a21f08d41208fb7010a38da886c39f22163ad400e800d07660edc2258037204638dc0be8108a21713f401d845107750efe27384d3077d442622480db0201441e27f82bd03b1441630b812308c5440e2348475203a0e942d680db0855440639987058fc21c1287fc62d0c661b0a87ec1170c0204c431490fb8e261f4440150f786fe045430182db0c521d7440b87f882231954243410b8222003c0854577875643da2b9c52305c601840f644c18aee13042b950f9a162041a87bc55d01220fea87ac65f068943ce27585990b6a1b0a878c08504ae08a2858c0e101be06b2788c2391e211a660b88177015206b406f90b08d2f1a5c3578698a163072c057802702e205dc85850c5839e0b1486250ef8d5a169c40a90ed902e1f8a875c8070f2d1e3e370878ea1d3038c08650e7849a3d7a872c8070e7d438e14a810ea1c3007408750df8a160efa86ec549041d436e37587aca1b314441e450d781ca04223c8c01d02111b963728790a1ab0e9c1df50d38d92169a868c3a70a1a0efa867c0e3021d1e76376879c8e73201c39c47598eb21d063fb87408dfb1fac37e4587823a048401345838b0e13442c150cd823e046c01350cb80ca07b21c9c37b072543260448259045917ee16080e3051d17d62fd84d30be90bfe86490cb062e0bfc52950cba192302c17e8a6ea1930c4417c830f14b1431e805843f2039431607185b9051d430e0ce81a303054306860900d08064062860c407081a401a85fc40f206142f635a90b782e605e40d650b5a16a3924206904ea16b103c2058e449faf3f5c85b90b4a17738ac70282a71c9542de85b8f3d05323f8a85cc6b50d5e08641a44fd79fae0abc14b82ab1e3d42de14e82b31e2d42d685a8fd79fae0a8c15c8f149faf3cbc14f8fd6a16b3c847e882a7200942ce02e90b180c206b2857c047077d42b6022810ea15742ac856802b005e37aa856d0ab1a8600d469650ab805a00cc01c8d2ea15342a4734840d213542a6207840b1cc9) (ReplayFast.packedGroup 6 0xe8c1f643f187460fc21f5c3a307d510ae1d2842aa35b07348d650df874e437a6dbc3851b6d0e6e1c1839aa313072c8c450af874e42ba8bec38522f9464e1d69192a28314b48a051698a9645a289cc3ab227144f61d5913c887b170c21e50e38756438a89fc4fb227d1eb61be87aca24f0eac89344cb8742132a1dfc047077d43d61c290f484cf0e241334225839a0892114c1cd0451089e0e6822687f30eac1fc43f787560fda2fdc1cf0bf50bbe1c382ee85e70e1c17942f5870e0bd221ac3ad08690d2e1c2834a868b0e141a24343870a0d0a0f6c1cb03d907a60e581e883df072c0f7422b839a08aa864c1cd21910a2e0e7828a851f073c1474437875a10da0f3c1cb03cd0bb61c382ec85e30e1c1784293839e0a4a146c1cf05190a460e78290845b073411643d187520f421fdc3ab07f50ff61d583fc88770eb421d51a5875246920e2c1cd03891bae0e786eaa23b0e1c88e4573839615ca8dec04921a146ee020918d020d1c3e3ff870ea373432c0f6852307c107ae29681ea9d2b3a547d551b780760ee2384c1010e120ee28dac4db0be51cee3ff873a8f7f1f443df475f8ffe1d7a8d9c213068546c60a3817ea35f0ee474cc78b0fe93a4e7498e98a35b09640448228a3571c1c3fa51a982a204428d3c05900ca0f828d2c0650a5a0f428d1c1cf0cae194414951a18186030401343b9873e0ee28cfc4dd003644a285cc14f217146768ce8449088a3b2a8cecedb08a2417221cc3ad08713a567cb84511d293a4e8ce8e9308a23e528cec449088a3a428cdc1b506a2466609c8168a0bf112482f506188a2112483047238f061c8a8cbc13f0c9e108c2384db78cae0d123fec7ff0ff9355618f83090636294a69ecdb71a7a058c0b28d2c9a7b35540af8d3ca32b148c29f4db79a9634d40b08db6a12b01648964e618802103c730506f9dda41bc223909481ff0e7c01d80ff0e120ee221cc5c30871302e6059194967b2cf457a8ae7069e2aca7d2c613079a119274cce991f4a111c7ce443981de10e28c0c35114c12cf68c08b4306a22cf21a3c385068d1d0e3ba874298170c641838c0aa32b29641808a6ea327039421d51918026006c039518f808204248c6c01700e5462e0a78348a31301640f651878a56149c361518584260d128c1c4471b8546061ad8367185530f65888c3d06a231928bfc3ad01ca10e28bec657068d45ee6288b0106a230d21cdc6d7073545e61d68438a2ef21ac18c8916a2eb072c29181e8a1db169c3a6d0ed0e9945ce05d825486930e141a45171870a195c1a441e1828e060a0e2c55d012208aa027c1c5009e07828b7c5970b2a13aa1dac39f076939760e38079042139361e883e097672ecc7268e53080239b2726cbb31c9a0ffc72b4e4d880a2ece72f8e5d0816393217fc2ff22de45c45d5831d176545c6181830b179945be17f8a4f147e0c14521516d8d6e1abc321506d880e100c836516b806e459a8b4c1c700fe08428b3c4f907751e2e3e7878aa203440407f47078f9e1c1a384c78d0eea1c228b2c4d909b6198a865c52d2195458e07e8168a2c3140c29180b68d771aec35c86b703ca0bd40d48266a2bf0e0c36e81c1073545762c883810176094a8adc6c90c9615a424a867b0b4a4566404880b0fc9455e36583908d3302a434c805d004d455627d8549038e01e489f820f22a743943975151816e1b4c361514f8c6218e4361514d84ce022c1fd514b80fe083a3abc8070ead45268a484ff09f641d28a4cf4909ee3d2a21ec0ef08790b661bf82d8a28f00c41db51438752017c1e841eb8396019412f81eaa2830b74865513d810e0fe289cc149028a0fe2897c8170e991c6e405871a8f73180c3dc512ba1da1e8205bc6530ca213aa059c0b3001a02da894c1cb03d5449e04383faa197072c865511f8ab20fec1fb801f0cb213aa88dc3830735445628286370a7d44460c980cea21f19542558694a21b04ec239510b8b22169a881c59103ba0952871c08707f943762a885808fbb1b6c32885e30d211ee61bf81dd0b2209540cb82da8f5b193c09f83388ddb0e1433086c28dd7170c077828e830f16cc27586090bed06160c2819b030d1ba618c8307180d132e28d8053079501d62768075204a3c9c28190270a0a40a4283900b007a132c7fe81c3057208fc0ec44cb9ffa1cd4376878b0e661bac3f987310dd21f7403a90250a0e402c1cf8f27007a14148148503204e13b4338823f0f5a0eec2ba84cb0a8e405a3d6c075204a141481485072016140c8138f2709da135426884012252102c80b902309960ff489084750b5a40723cbc03f015d1326793911f205101d603a84c91b551b860ab84690c8b199425746418c8a1ac432045138f72205c38544cb88a2112c2228eb520464074072910289930804793407580ea0ece1ee900a80eb437481485130b5a407426484c70f5a01d400e84ed09aa134c2659023089644441d987850dc21e5c8718e37010e445480b50e38a26132486e90290996408c22584ed0f5a44441d987870dd21f7488590e3202e443c0488fb68997144c265901721ba40a42d6901d08ea135426883f68e7f1e3c3c244cba1ba40a428985af1fa616b480e84cb098e1eb403a801d09da135c269910b1c6e02147db910d0802409c89c8f2722363ff489e872f0dc21cfc10883350526007426a84d30872)) (q (ReplayFast.packedGroup 6 0x495c5bd8269179a2f6c5fd8ad3037e27145f3858f245602540f08bc122d62ffc36a84be97f3495c5bd8269179a0e245ed8bfb15a606fc24684a9095a2fe45ff85690c9648bc1a98bc1028e208410983490d72196c92f80b9035a099c07382e7051d497e56984ad17fe12a45fc8bdb17f615a492f8be6a4c306b41738266a4bf163c1f29260a4af495c4e28ad3037e2fec5ed8be70b2202ec915809524be104420392618b4a44ac20e522ba29a033c2b486f724562ffa92fc1e103062f0409a814917f2481490f925d8f861e8a92bcbfb138a02ec5ed8ad324ae2f9a92dc07124b3045c92952578b2212a42568bf917fe48142b487a124ab1f8c2d24a4f836e293a929c131244e0342928c14722e1493e28685f6a49b1ac435b8694a497194c116824ea4931b5432b8694a48f1b2c1a9920ca48b0394086516b8da215a43268353245e123424a916aa487183c361520587ca47de2c9841ca3af196c1a385bd8b7a1b0a8eac59304a51e760de81e08e530fbc3ce8728a3a3156c11651858cbe0d228b5d16b03052fc632a84a70d292b4e5698bdb23a22fec4e28ad317b6026c8c28bff17e2475c5e686d10366475437e877d23ee0e528eac1b323a9475e4e28ad317b6026c0d98269165e02cc8eb8bc123aa2f9c37b858f017a1e849025241a29a163c5f351d786b6475c7224bf196f62fec4e28ad317b646145ff81b3013602ec06786f70b221be438d87a117e2293a91fc6df0e5e07625f8cbe717e2481407b8bc10272059a8c2cbfb138a2b4c5ed809b03661b242b4923b16f648fc1348bcd06d646148f7523f97b62fec2b48665138a2b4c04d8b2f0166160c91ec3731c9148ee05d8591229947be1b591eea4734714067523783c60bcc91ac6bd04cd48ce885881903f60342918c6cb245f0e4c33d922d8fe61de2915c7a1083a0f8c1f28bf90caa47b2902c657240948263689208a40b10741f183e517f2129c90252298262489e38786faa44b064c90652238e6e1e32910d12f0ded487e32783e508e5487610b855ea4370e4490cd1cb0261485e86682f2a42b02fc20f5213a296033a908c6610915483e07b812c826f04dc0b451db8b1e476a906c39323ba033a905c5912411461690487790d4e4612904d1e1240f474c2d251e58ad21b24250813b0c960f9433d91e508e548160a98488a40719ec391c7231025480671482411f9547fe0b591fda372033a8fdc13f08e547e60c980c8a3ef0c6452751f580b244a28f9c523225147c608b8130a3df1b2c1c951ed829212228f5c58f083947a609d849923cf192c23951e58eea20428f1c1530cc2122234fc0f702d116a635e84648b4716a434f85a2a3c306d48efc6d10725477637f877ea3b702f420e51d98fd2169a8ebc1b3094e2f6c5fc809b027605ac38f86fd23ab45cc06751d38f021fba8e8c49d17e1473e04f856d0489473638d870ca3971c4c3bf51c9884611c28e3c58f0b4d47163d086f6a387164c12a51c181a2452c2d351b98dfa1c7a8d9d0db0f11465e3258470a30b1fcc33d5173817a2f9a3a1c7430e5545ae0a48bf8a2cf01c404c80d2a2c3015402b81ac8e971d2c40951578a424556281853ea22344440b547d783321f5a8a6c0cf0b4a452e38087eea28f00fc0569145802a01ca89bc64b0f9d44d605e80d0a24303bc2e18290a23f1c3c0984699808a1a62886c045226d441e1d58e4ca1ef0e7c89a50f1839646e286cc3ab22991ee618487b8a0db0c2c87b4d5589ee4512605c4ff224120861c291b2903f12c48cb481d881241b240dc40f22d520661c09172902f0e248c2480b9aaa302a404c1cb22c1201e1bd91568fff0e7c8b347f7848245523f5c39f228d1f462a5914a8f9f12c488643a1874243623e4c039220d1e0e1d5911e84f3073487841c9839209e21cac37b0729094e1c08252841b071c1064211838e0842107c1c7041d0fce1d183f2878b0e841e243cb87420f2a16dc37f05b509561c0825487df0e8c1f742d786fe0b5a0ecc1c303b109ee0e4827a87230dec1c8438f86f60e3a1c6c37b07190ede1cf83b687770e7c1dd4429874a10a21e3c3a1078d0f261d083c8884b0e942124427874a109a237c4b108dd11ce2588472883b12d420e446d896211b2392c7830e491e063c187808ec71e0c3b147558f061d523a5c7830e951cf63c1873c8e2b1e0c38a47018f061c020ccc7d103311c863e887208f3f1f443cf47a58fa21e923bac7d10f911bfe3e886fe8e271f4438947738eea1dca39bc7750e6d1bd63ba86f48de71f3c37947e98fd61fa23a8c7eb0ea11ed63ff87b48eb71ffc3ad47bd8ffe1ef23f9c80b10111f0e40587c28f67202c3d9476790161d9a3a3c80b0e8d1f4e40b87d28dcf205c37347c1902e1f023d0c8170f411d9640b87648ebb205c3ae47e18fc21fca3e6c7e10f991dbe3f0876e82831fdc0a047cb8fee1f2a3ccc7f70f311bc63fb86f08e5b201c39646df900e1b7a3d4c8070f511ab640e86ac902b208435647d990321ab23ebc81f0d591f5640d86ac8fa7205435644cd8faa1332396c7d309991cae3ec84cc8e531f5c26641998e560662393c72903311c9639681988e2f1c9c0cc46e78e4a06620a0c7170281002637380088dc71b8c00446df8dbe00228dfc04921a90ce61be833888e312c423844598966116220dc4b50835107e25a841e87db) (ReplayFast.packedGroup 6 0x296a1dec6cb0c9648ba1d2c0e922f105660ac80430092354a0acc15926920e9422485ad01b60ef4021802903860af427f85dd0cda442438187050e0e1ea439987f508561f242ef822f046619942c285530aa2365c2358d928cdb17740238043009234f22eec1c3077a010c01485dd0f9208bc11e82331b1e19162a985808c3b095c94d45dd89fe0af422485ad01b61772266c4db03d911a62a883fa82b30f6c0218029001a002c9a48159074b010c6b64159889216b406d82bd09fe05646f3913f0e5e1cd439987a90e0e1f8421591091aaa177c23481570c8a378a0acc4ff057a11242d680db02b20e946f284cd0bbb1cbc39a87330f521c1c3f0842b22121b842ef44cd83861f24117823303ea366c6c582570452106626c9128874b0af40e184490b5a036c0b091090e061c143d4873308561f24234846b046637446cd815d8aba0ff20acc4ff057a11242d680db074a44fc88084cd0e5e1cd43998429085643ac38387e10966045c23491091aaa177c2ee815702ba0564332866d0cce188430e8131095e1c2c66487c10fa61b9c239841907dd4d260218de08acb095c89440a180f61024050453584023a221f7c07b0a8e0fba266c2bd03861ebc86d87a90e6e1fc43e485df0bba14d42b284cc9cbb152411d8e5ca68f0b740f653458cae1a421f7c40907dd4406880913ea687103c1db53418d6e1ac42f78690a557185c955533f807a076299ec035005e34da99dc219029e0d0a999c0dd053e09ec99981d8a52b0b1494a5339803a02d299bc5b708ea464a99ac01d01614cce3ab872ea66306d45fc532f88ea44f2996c4010a8e15d2995c00704f54ca63c08804a64f1b3c31288050f020e52992c6cf07294c8e268932189c217c2601cad9180e0d4460152478376491a983c24d01614c0e1af8c249a371b7c3814d0d8a9215c2683c015016133de3c583b899eb15a48a64cef8ebe1bea675c5b722f132ee6779303197533962db84ea99c313841164cc5a22e0eda65dd3071976331427a84f319c13316686850119d532ee9838cef197633946628cf48e2f1d7c38b4cf59a1a00f41c383890706079c0f49311002a136467b826d070a0e241168cf5045e0764683872f066e43948b483fb1a3533166628ce4a5ab13642be4cc599de4b541008cc4a63f14242f8931d89c215f298dc0e305254c6608b9085262f43ec0965315a5a21d3440c53138a121a342f84d0189c217ca65dcce5052a32ec14f8d00a61f002c00b810c99774c3c67b820125aa32ea988c385070e0e240f380170526136c0f4530f870a0e1c1c4828d0516136c00b81eea61b1574048822ca60f33bc1c38389260e133c0f4530b852a0ca2984c00f21a94c1e9838cee8dc71b943715307870e0e2486a800b03cd4c161c383890a5a01940f75303870e0e248ba5301802a02ba97fcbe702d10f1628883c4a5fb01ec05252fb801e007405752f986a20dac61f52f78a1a42ba97ac7610e2604b22ecc7330fc21762979c5b70be14bc607785c305254bbe2a8857c8eab1d5440a52ed8ea21c9a5e1c35117854bae19b85491cb94ba63788730a5cf16dc91552e582fa42b2561cac515860d4c56a43cb8a2201441e552e387120e0c13552e18a0e46fa96fc30117914b761c492db870609c296cc5b723254b5e1c3838306514b561c3838925a701640f352d18b221692967c37d0c9a1f4a906c6d103764832966c43108cd16f62e085bc8cf7193433d52cb813606cc0b552778a6249dc1f051f7817e47da243c1530cc2121a964c6d90c7d4b1e36c92c0a58b47741ca52c38272193419c52c1837e12fa95fc60502320b6a95ec1170c02116295dc4a124051cae39b872aa57309d42e382d0a4070d7c90152b7a19a009c13f82f0a56b163c2d252b38c060c2c31152b18616045430182daa55f058c0b28df6a38f14e48e352ad8ad619fa955c12308cd42163008624a0ab050c0bf40ed9766207482a840f210903a607680e903594aa68408e69080641a2953c56d0ad22db2952c18303c2051411550a9a1524192951c04102111ec622a87b10f6e1f0438a8471032204aa950c385028e06b294fc14706914a76024810c8ecf1d9c3bc529b8aa608a294cc64f23f54a5e0a3917ca52b16e42fb52938276124c8b1529183661b2404d8bc0a4ab1f4c92a52338b2202ec38c871f225e1bf43f49232a22306cc37f872122214a3e1098348a51b00fc056528b8e2e1c3c09452898c9619ea943c2770f594a1613b8338a507048c23247638ec62052940c147030149fe36481b30ad649f604c914ca4f70a4417852798e4205a293bc06901a149d68e280d0a37303448dc8168a4e71c8c0b5476b8e421daa901c1390c9a480c0b552718e4619e209bc0f3026d49be353867aa4db197c10d8348a3af0e148eb526b808245840135269a09a3afc2289032a4cf0104932d16100e5498e387877b0729497e0a484a90305495e26884e10bed4906329822aa477082c1a4522b8a0a17da8b9c7e90b4545ae07b816697ff09741794bfb836e01c40684bf9872605ac5f3c7210efd2f6e05e80ce979b488c1dc4bc18ad248ea5bdc1e3050e009a597c59122061d342d24ad3828605140134a4f8292060a4e2c9c5149e2cbc3628ad3037e2fec3648bff095a12fa597c9c522e627145fd8bdb16f62cbc04e856d24812dee4e2917317f2))) (q (q (ReplayFast.packedGroup 6 0x14941f0544f89a21662620c13b02723102a26c363069a2b9aa25c55507f5020e041808103595126005800d0189511e2ab8228a88b09d43d6544384fa45f4a20c1a305e150fe2aa9126a817048ca0582f4a87b01143c880b4a8670c2ca19543b863a201aa15d42b0e154e869d08626844f155c113543989323132a19c6c7286550de07a80fb15b550d62b5856d17b950ce0d880f70b9e509aa18c285274550be1b19292a57f077495f542d83ba3622972c0e325c950ae09d86e6a853136c2708598a43f12d490f864f0fb106460d881910721201e07b81b906d6127c40381918ef61dfc38787210321509e08a8603262d509618789c491670eb41d492ab11654b3e9678776a8470bc4177811f2251508635c86bd0512508417a4723893e1c8a8b1c13906ae458aa10c1a306954f7e9ef812ca83f09f41a3541d8396073c1774191832204b2a0dc6b90d661a423ecc7c30fb1506628e853ea82f2ac41b58b6aa82b1b1c2e78624a11341048449038a8270dc45525411a04e402c2078e36a81f0114084540d875a0ea422f540b839e0eb42e184ea90a7214c42a84eaa8130a04178540785763d82a02c64f027e11c2a01c0fb0a721b342ea81328d3b2aac50d8a2301fa27fa315c58708c9189e315869d0c4d50062e78678a7ff03140d653fd882239429e9c46527a6117a9fdcc9b0baa2f729fcd21f24ba48129fbc0fb01ee2ada9fac5cf0ba22922391c6790e4605a29f9c5d713894f2636385cf27911d8e3348762a7e303dc0b653ef895647b28e6d1cd02514c5e98b8624a7db007400b80c4a7d709f488e53e982460bd29f3c11908b14f969f393e515a14f9e07a80f717dd4f9607d8b0ea7c71acc35e863a95574f8c5558aa2a7c703d407b8b26a7c32b0407b8baea7bf1c4c40193a4a7bb0dfc3028763257d4f6e07a9374a7b309f416853d7884611629eac115061643ec9d253d3823a10ea9e8c27d22f94f3e13e93cf22f9104e1f28412a79f068c17a5387822a4e1a9e6c115025912262538488a79742c409253c9893619fa9e3c0eb035943ee87d81308ccf199c3e947ff88021ffa9e2c153029610ea9e1c13121f618929e0c12305e5421e8438e71080641c29dfc1b506d6201a9ded09f1cce103c83352738f861de20c5c0e90875062609d9273251105be07a812882db05b40c4816e826718ac4018713025f04cc0c5812e832306440b4400180020eda9ddc31f14d94ee603081eca43706e490d53b7a2420bd27aacf491c22100c7aa53b1990e15ac645534b8ad6314a0a0c1530695029e0538f551e920ffc7b240f980ca44a206bc061276101f62e8908480d717449a540098ba21b1c05e84b5036e189440187f90e261e940cc92cf0fa604b4098841d01ae01f432580f501f201ac0a08008a76b15b404f83e51cbd4ece02c805705e94ec617181eca75f102420e402d805a359a9d6cb310ad22c8a9d5cb3f0ad22d129d4c3c107c14e9e071828e955703ec55553a58c0618a2053c0a71e8a101479f40a78802102c7a840a3814e000c05153a3828e0d1a9d0c7fd0fcd4e7e13285989c8339042008e3ea73b4e7479f84091c0d4e7620784011c1142262018e489a37021405841019a36040283ad0752112100c73a539b81ce0a3a9ccc2c70215001e080800701494e5e3fc8624a72b0054114539389a6133c16e9347002e0a4a34cc1cb0d3137962248de4a66716c49994b7b839e2dea8b3c1b322cd43de27c90f6a71b183c9c653158b224c52956c6c92559482e368920aa1b30e2486c537f8a3a4dfa8dbc4f3236d4cb627c932ca5d708e49755205817e481290fc13f243d440e1c09102a72314049c8420f8476083a99ec03d26794b3630792cca5870d7c96151ef836a47ba92fc1bf24bd206e1cf881a8fa3071c3e847c983861f2213cc24704f14e4601e83b6a71f3c2473b84511df5083e03c8549041d4e3627484e70b0e009c1e78464a717010408652838c2e4a0a9c4c51d0a3e1b0a2b2c5230ac94e1e30182d8a70b084c2ee5383803a003c0bd80aea70315541fe537f8a9a140c275537d80be06b220dc0bd08353a9e9be8ea7053e3a129bec2b705423c6a9bdc5bd05214de60dc812ca6ef072c1d4852d016d40fe0da81bb0372257a818d0310816100481f5031a06a10148185375942e03ec5885373a6e64dd45e480f514d14dd607e80f714854dce5048ac501f62bba9b8cd6d1b460a7c6da536f8846124c76e42bf84ee0afa9b6c56b0d9216929b5c0bd0b1e107a9b4c1c10dba12fa9b3c08f08fa0ff29b2c08504554d8e369863aa6c301c44cd535f837a446a9aec43709a64c22125c24b01614d6e161828ea5bf4b7c5d7515383861f248a987d0899b005c266432b85ba0caa9acc05926af00fc039535585ba0a3c9a9c017268d4d4616090e8a69f0b049a6c0e3008a04329a5c5d5196546e60d991b8a69301048c6810ca67f038c148529b89ea00d40ec522f8b72038c1628290a44b140499f51098ffa1f52029c0530a360f226f2c5ad1bca44228ecc31f21f9475628591bea35716e4148510189a243526f2d1ab0bbd365e2dc85f89b2702fc8ea4d558da2163c0dd8cc9872a47643be4bf9a45a19e23fac2dd06511c160728436887b0eb421e47038aa20fda370c6d5095a4b02336c4a1013606cc364836b244a2fe22eec66102a60d22235c36b06be) (ReplayFast.packedGroup 6 0x164e2c991f729d209523aac4b50702164c3aa8254a9fb4b1406753218a124c842bf54fb8b6e10d2778cef120e553e62c79224a40f163c90354f78a723552a7ac5b9052553ce8af8272a9070c6ca4154f18ab20fda9dbc1232506441407c93b6a9df0ccc88e54ed871609c2a75cd9323ee53a63d28752a40f1b44903838ea9cf140c26c854f229e14faa72c2490c89538e1f2858f0d9215a424a864b0b3e1fb43ba87a508e653860c9841ca9bf142c2be54dd95da308c1af8c5e962f0d4c58b54bd88a22f328c5c21923154e7e2ab939ea013140480454a582fa52f2a43c561294951c60db94708913195424454098c2250229c3c30b270d48562c99214a863196ca1853ef8caa4fba9e0c617278103e629680f8a59b04749664b2f87022cba930c38924c13936a438e4ca9b75374a6d8c50a9bb0c0418d8c14a9b70c246035131a2624092a6cd4d903fe07e478054d99eba07c47d354d786320c6c54854d3a9ae534c62854d786360c7c53254d5a0ca3994201907ca9a70c6453e4fbd84763ef2a4dc47902a937fe39d877a9867313c619835115fd08ee6ff823a9c4f2cfca4d8aa69bff090c11c823f1bfd08ee11d8e05046a389a11dc2410475502ea059104a9a3023419d80eb02a9533e0fa8ef08a3b14742cc4f8ba0923e2c0fa8f34a1bf010c86f51cb8262472c1c654cd80b235ea3e5c7cb0f0d425e72a815f1c493bc684b84471de1378e6f18e049d0711142288e8303ea3b7aa59ce2503ea41848394f5b9d063d6c7454e83888a11447414e919f123cc40fa90369ce741cc0fa8f9c9c4b3a0474881f51d9d384e7128e1303ea39ca72ace1b1c0e07d472a51af89fa00ec22891af0bc1480611991529f5b4804a594f03836a488a6b7cd6f1e0608040f98fac8a4f149c0f454cb9f1636d40f98f34a9933df46d481f31e411d0e2a587430fa1488e9119492a98f09f46db539f8a4e4e7a0c8c0f70321531624686949b5f36bc79694c51ae536be6d794c503e2362a6d7cdaf03e63e12a62c1fd03ee3c1aa61cddd1b0a07d46b6423b8476090c78654c1881e43da6cac7f71b2948069008f0f0476382aa5fcddf1f5207cc7af54b39f9639a41198f5e9bcf52cc7d78f6703e6379aa59d4b31ae607d46c554b384023aca9c8cfa703e63d72912d1df2447474ca4851a9a9122d02853c01129653cce7218f3504663eea6f1cf3108063cca6c3d1a908d135be6c38d6f03ea378a810ce0f03e638827c3c1fd03e63e1a69fc1f71e1134c669881f51a7d3d8e70781fb1bf93c0e7b181fb1e052f369128501007a2f32809c1e3066136b66d683309ea713f47b44efd9ea607ec77e4eb39e0e07ec7b34eb19d623aec2228eb281ff036c22380fe9f07489491193909e0b0b4ca4782ca9def0b4c6d6c2dd05a1357627a90a69ab73bdc6ad8d711aba07e46b14d5b9ab607fc0f88d889ab7356c6d64ef79dee080c0fb81fd1e093bde7c18ef703f63caa7c1c20103e63e0a6e2cdc503ea35fa804c4f909e63d9a6edc4f509f614048384d7b8a4e44a26adc1f51af535466a88451088e40826a8d013089240226a6cddb1a9a35442228d5a9bb752fc22884471bb552fe6e484491b813d6e2238f5aa97b011486b5339801e4ce2a5dcf471df607ec6b354b99b3207d46bb54b7a96e36e46b281f51af952dea5b8f3903f63be2a5bc1f304023e32a5acf411d0211247a554838a72520aa59c023039e52c608482d0a95f36ac79381f31f013c4e2f593629de73c4c0fd82011de53c4e78981f31ee5480611a920084cb0994a2354ad8d661af4a4554ab9d0a049c79354a98462412aa35d0692146111484745c38b8651aaa53c0391a99529627c9148a94717bc28754a18d721acc34a549f81ee06c4a13c30b284d52760dc831d2925391e72382411e713ef67248fbd04663ceaa4dc35106ce2ce2a41c6cf29060e52a4cc35b18411b06360949781d210daa44d48915620d3c57240b58022007c05a54958d82062a76ecedd088a3b32a49c6d10729524636885a4a91f038c084548d836245aaa45c5eb0c7d52261b383511675521e1d483a707c14a4e109929e88e3192c09d849908e1311614982d095cf31141a9836b15cd311658c835118891dae292859888a71004229475b86ae1eb43b59292857f1d6c15f54859306279282cc6b3097e2ece253881d8aaa0fda076cbb301da2074208840d20b1520e9948626a90327941b889b680130c5c3008117001151fe20e83e328ed43ee08b90fb21091a7e24f869e9307260c4c2835f139d51f62b4867aa8f7179c168547986ae0d6457b5477895247b2a3acff7200610047fc5439a872314aa39c4a1092e1274657498386a60dac4c15471837206c44c2546f8a9a15f27e8ceaf1fa20a94790546d8af613aaa35c0ef087551a6a34946b13c60c5c4b5546b861e0c444bc5469938a26dc18e8964a88309f4a208346a8cf519c1b2836b1301519e4c68363138d5196008801f015d4c060059300a7c350dc9f05463833a0bcaa30c10302fd517e74280351bed51762f382810595516e1a98ade98730d4461c54599c8640f4201903285af045416b545788063b429edc5b9051d4dd69ed9374a8ab15a462854538aae08b2a27c4cf289d51466398af306be30a2a06d0051d5e0aa47e853dba7b603f4548462ba81a18aa574c34d06c60d945744e4d9c9a)) (q (ReplayFast.packedGroup 6 0x571615382b9057a3a8a756cead054a0adc7f14ead9d8a0a7c75651dda3ba033238bc1150e2e4e1a876c59121da4572ae1c3710ba219faae0c35123c156fe1819222ab7b04e41af816a831312640c455bb89a213842fc4adda5ee05fa561cac315d251e456e55b9810e02ba975d2eb053e4394397913eab6f0114043817d015d55ae2de829299eb1b2467a550d893a458aa3ec4d30af9106612e9128831b11741e840d384ae106413c40cd819a063406953ef8d9a1dec3be87fd0fd21c96a8686288b9b0dfc08a87248acf17342b38674a74b1b2c09d849926614e5605e920ca4eb02f493a936aa427184417982f505020cca122c245151d473e3528338848b473c5119213152209145078971036609a451a915f01760c9452b91030ea61bfc9ca80cea39f0914507921315221b6c0e0957514920db40e88a75038225c41228a0f0132484c54886db239e1d2425f848d2221484e54789712426288c1228a0f013206cc53a856d0a72168c3f686ff019e02f45405213951e1b3429c8971048a283c0d98269146a02ec53a809b2426442a9cac09b14e94d36364947ca21f1b6caba4745899e136c2fc4245848a2a3a1f6c1e903ce13649ca42458e8a2a44a8d8a49048a2a4c53a83ed0ad209a4511858306de074479d4a8d8db64d7a3a2d15f151a1d145118a8f0a720914549856b0642295c17b86c70b461f9c3fe93a4951b1d145118245152629241b793f50c3617d43a3c1d11e791d161348a7507db28d41228a9312e22a3c05d86c90ad22cbc9688a570fce1ff412a8a910a72457c17b832127ea189a12ac6db2ad509164b881bd0dae0fb4546839b151e091451a82550b22295c1928a9115021b3429c8a750b4e12ae8959204848b29d4adb8a4904d2288c0de86d707da2a341cd809d0ada091452f84ad269909160e88355048a1d143a387650fca4a1c2d18a570a720c9454843ed82924fbc255910f03020fb40c14255837a2a3c36b8a3504de077405d859104aa29d43a987a52b722a340a484ab221e09340c155b9a40a2a020c5d537031556de0de839b05ee0c84a8d8a571522180cadb826914462a3c36685390c5220043f485a30ada29d2adbd51b152206f41cd832114ae28d44b8950f151d48860ee80bb0b22206491080d0ab6b4e2488a55b3864a56c630686429d6311dc21a4d519aa23ac2ad7c4d909c20a44a11553386260c7c4e253fbaa664fcc9fd55ad85820ccaad5c9171226009a435c86b10ce009aad4d5a9284a29f2ad4c311063a2912ad3c12f24c706e493155a5a89e51baad1c55107f94af60dc92bca7974f2c0d655a1839a093a7a9c4f31ea5567e28195990af94eee18d93baab3b2a6c18c8c70ab3715b42b78cb2a54f4a9c5b4856f1969566626c84d10a7d565e26e84d50a7d565626f84d70a7d564e27284d70af9564627184d50af92cfe59f8b51063a287aa81c1cd2a05563e88290caab1b4a0c07c93c0ab171834178558995a605faac3c03302be0292ac2c35f1841560e1c2838705820a2aac0cee720d2111c847557f8a9215d2abec0872275407603a9029203a1114224900b237e3ad2215c0db089216b4215557b8a164bba3b4c047015d0afe13b92c301fa0afc3b45579829206fc2548180a69b4a5c0a381e1269a0602abbc60b08bd1eee3e187baaaeb0c9c88d542ba85604b25f3c3890b2e1b0a0a8c15117cd554601f9550aae7022c1fd55718a1a17c2ab7d11d0b864412ab6c5090af955ae192935eaad30bdc8af55678642457aab2c1532ac719841a3481390261e041c9527186d649c2ab0d3290c45557e26b84e90be149c624f92710d3d557628285f097cf0534013439197ce0e42908c1532421556e32c865d09d546ce27e91b2aab3004401181088f2300343c84003896a12c40015557889634822a5c0372a9e44641db43f3896a12c403f854b07e5555626c8580aaa7182c31d5307802e04221f6c087008a4c1a001c7930f1e1e643c283ed00060edaaa7c4b50962553a251c4b1094546ce22283b9236612c425985ad084955460438026894719bc25143eb896a12c42a383ea878b12d425983c4aa9f01ec1f6554d8076111c1da91b32a91552e0b084a4aa9312c425980db084d551e02883c68b2702fc2c94743838e1d0aaa2c3870c1a1b0a8ecc1b700e247620aec09102b94cd60079334aa87004400f80b0aa8306dc07a809b02da1c7438f870f0dfa54fe09480cb832e032aa9ec61308c954ee2de828caa733bac76883ff1db14fce2e793f2aa6f16fc2dd86c2aa6b183c36185bf08cd54ce6458bd30ba23222a98c52303d954be13b875aaa5b06c40d9896caa5716d42d986c2aa5306cc1b9809902d5124632584910ce9549e1b48392a4fb06cc93e55258632548e3689514aa43040c08291a0a38702fc8e1451383ba206222cc0f7025a144c22c551f8e361de41c6551d8c12181c275546d8af251b2a8dc6db064e4d7a962c1bb2589546680e9029088a402aa8bc6010c5154560dd8071258b4b1406852bd822e180436783950ef61c3c3de87fd26f24af42248624aa2314eca8855138caa194435b93630bd24f4c1e680b6aa2314f405b550f8a721b3405d910b0e9a440aa86c6ab0b4d542e2f19362aa13074412255078c161192219c4330915541629486c2aa07072c1335235a46a0bd2a80c35906ca3092a7fc1bb0725) (q (ReplayFast.packedGroup 6 0x10042018ddf049a34ea414d4632235138e0dc83192925135645684d509c6160445b8021074e004c1d580b1105603b4954885b117612b4414887c882f08bc01084e3082e247c7d68229001216161c58272882f008400980b0831346748358ee9088e4242056c6b70d21002624296150b0a06240048417015a214446e88e710a61fb413488e711ba163c452936d095a23aa429c0bd0f4a47ac254891b11b5214627384d500420e9c00983ab095a17e4ac88269016221440e88f55126e24f4496856b0bae3daa428d591074e0eb445d88b71162216ca354843ab8a3ab2056c4170042004c441826910fa02b40e884d509c60e9c1d5888f0b023d5220bc2d51086161442881b710a6224c450889b0d9201c48af8417064e227a429c58505aa006c26e951b04d246440f688532b2e1354271857f036e01c46f3885b128e0e744ae485b8ad615a44564853ab2e006c16a84dd03da1354271857f12b622dc6f3856f126d214642188512a3621c443c84e70036135427184dd04d215fc429919103da565cad54855ac2205fa421c4ad10a216140db86d7095a224c44d81c12aea01c444f839d8d9a105a004c189090a58542c28009073a210c36b88970642070488d4843aace06dc44388f111fa546c47c86c700e223d420bc0bd0b1e14e48e0439d890a58540c4800910be559c242400980120e7420b915e8e8f0b940f6441789ce1354134885510be0c9443c885b10ea17cc1b785d10e8d0e7600484ad10a100262c28009073a464420b8843064a225e25688869087004c012960f1106041c03883131a92358c15b8da8882f12b444f439d801216142568883062e01c444d9403112d00262c284e709aa09a442188b90c3617cc46883170c36464400488a7065e01c40e88d62801301c42e883a90756333c6e98dcb1aea070c004836f1b7900261ce88af1166105c00448d1862e06dc1d483ad128e23f405e92ab24b6254a45cc84304d216148c888b9117623f44ae81d100e20c4c1928d629173210c1348585232201c4468887d114e095445c48d183a20dbc6b248438b0a0ea41d6888311ba234495588e1108609544e2484380e2045c05e81b7063e494a0c4c4852c2a210c13485850312238c04d88ac91c722bc05e88bb036622dc2c78cf51159062626a84e30afe161404c81570042004c05681b3091a0eac1d681891286256c05e80cf0df21c6ca9495bd0276242c90889548313161404c81b3091a06244718947121e02f409c835b23fd238e04c81b30d9215ac9018917120506261d683ab2422161404c81b30312238c1b9894712ae02f406786f70f4247ac1f2893c91c7161404c8fbd1c0a095c8af8e19064e07cc8c895971a61062604c81b324ba23ac47186c90ad60dcc0c44843890a210cb0a48b59ec60804810486d80e221b2426c07110e1210e0ab85850042004c05782691053129c26a84e30756160441488af116a22b41f2809b1cb520a625383ab013220a44aa8943126e0f9472d48298132129c0d9848d004a006c01080131cd215b44968933125604ec05e80cf0df21c6c8b5886a8b0b135401084e300260eac41f884704d220ac2c28829015a2134253883b0b024ed4421484d9056211c26a84e3109a15fc2b5883b013e39a22c2c82b0b1e135401084e3074e004c1d584ad095220ec2c280b1109a210c2b48f5522b60f9411e8e5eac2f066c88d5615a6d21212b09cde71ade19cca5b5611828e0a4ab07c1bd073556ae2b58de68b9b04ec2e6525d86da07447024d3d864e457a493c6cd0a724762491c0711a79247e26a84e30b01246e1f288e2922f02f42c7927e90c747ac92e87ce906f09f416547a781fa175c3914485923620dc8c884852c1e248c49386c9074e0eacac889170ad2371c6e892b508061fb437f80cc8cf70d7c33d448587560eb43d3891f0caa129c24247a7906e583c491891b017a56ac8f587a70e0203440db8862ab57009400d802100260f94ad5560f906e01c44314fcf833e099a7b2d08b20ca111484e4f119f9e3c447b24fcf846208fc7e7560d84fa562ab05c2b91e354e760a1810303013d569ce8f5497870dac5614ae995862ba45e15609863e0c6c53853eb86464faab03c65508753c7e78f82b91d593c7e78f8e8b054639ea78fc2a105763c7ab02c6c308fe573ab01c68b0d0a1b0ab00c27d066557fe1a9867a99cb0ea41e68ce52bbd57f62a6854f0d854ffe04193feabf70f34a05c617281557e62db85f8abef0acc155904cabeb4f9450a80fd14995146163833298871b4c3214b178bda143a572d451162e2b941b58c42962f0d4458b4d0189a23402af9cf431eae111c74255f1823a577aaf7c5b708754026044808b0abd376e35e86b30c8513be6ed90091e9213bc7a355ed8bc617a427555b38db656caaf5ca7106b2296aaf4c3711859579e3058617065d4d1636b9344abcb3b9c22890a2abc7398c2228e6aabc314a430583d0abbf182c23155dd866e3deaaedc03b076d10c61d483cd023a118c21884eaabb302a43c84a69848a29a2995c33726560842aebc68d2ad95756890911caba7084c13353e98c2e4fa2ae8c21b0cbe0d2aac7d58f234911ee2ac847b07f9573ea9b843aab9b022c1fc55c9a6be09c26d1cda3081e3f92a78c47b29e1368e1ee83db1b4657247f655cb8a1a17e2ae4c2011e35571e2db84750875) (ReplayFast.packedGroup 6 0x6cc0e682691266244c47f8351244a158412743059252163c05e81cd0cca49fcac98304827f20e409f84ad127624d4ac986c910d61f5c433486b839a550c40fcfad11551f5e49480bd04d2244c362c3192a290c1612788aa827f24d441c801f09ca0fec49484b50b1e02f4182813f103e540a09fc1cf03964fa449780230032007c0e68011034a06a417a85fd0d6e1834a3b834b127221ac49888ff0d9a045c0db837d0c9e04fc3eb43059252163c25a81bf1072073c0e581cd11de207c13381a5097e1b8496393690d8a1abc49d893912260d2c30181bb060a0e5496788fe903f1acc96047bb8f76207a431c3e510c521fe07a885780e204ba416c6550d251a7e27484d70bf119de0e781cd10490afe13882bf12ae22fc4638953126e23040e78fe304ee22f44aa895a857f070415f88cd118e00640e584df00220e6c88a862580e652da15fc957117e231c4a98937118213a40e784d70cca0afc45e82770bf23f8a15fc8c7057e21fc46486c912a624dc460864d0d3e19dc4068857105a06dc4ae8957117e546c31288ca8d3f15a446142bf926e23044ae8857118e04e40d882bf0e361a7c462495d92ae22fc1838856857f1fec4ab88bf10ae231c4a98019039600444ae82bf117a0c9c46586c7256601cc29894b6857f255c45f88c712a624dc46082bf1189257642b88c700320044416807300e236a24abc8570396255c1928321118e254c2748019002220b40398071296e48ac6de4957839e072c17782ed0d6222ea463c857119220b44ae82f712a6073c0e581b700e2255c45f93e9064a231c4658601022e1b349e14957926e23045e188bd00320044039882d00e225744a981cf03960b5413b832f1b4e255c6bc863703ea36925e1c95d10ae0c9c46589371182073c00c81cd002220b403988c92b2a01c429c8ae99b320cdc6d2495d926e23040e7895d117a0b2c1648ae9119a0d7c43f951b2abd2ba6b07955892bb24dc460835706b221fcb0788cc92a7073c2e389531fae0b2c45e495385ee254c2e381cf12ba22f41688327064203c445f8857022a232c49b88c10032135c26f81cd002220b4039807102521c2c3ae938725620cdc6af81f50a7e3662094c1b700e204a24aec95305720a8c4abc82d039e0064008885700e601c46b0495392a622f40e78019039600444ab82a71eea07cc0398d9c92af20b400c801110ae01cc0388d6492a7254c43f801909ae072c26f80112a36255a4a9c95312b7006426b81cb09be00444abc0730a7e52da4a9c8c50b8e255445e89371182215c4a981b12a1a230a4a9c7190eca1c743af88bd126e230409c81570046004442b810712a60bdc19288bf022a09dc8e782d892ab073c19382ca92a7073c0e5883b059e22fc45e82fd04ee03d47504943836247344434937839e0734412887f126e0d0c0cd83450d5e446c42b81cb03461adc17a88bf1266233419388cb2866231249bc1cf039a209443f84e909ae22f46db8343119a066c0d28371126e250c2fc8947839e3ab479e49438706004487c493d9f223cf40f98dbc926f21fc45e8371039e008c0088857020e03d4ae28e7e9267073c0e68db6925b23b4ae088848cff1654133467d8cfe1a6c33e492b86424d7a48fc6b70d62585c1a3491b81ee03ec56346258c060454387875f0ffa04b49c3862501e24ae248bc1b72a7d243e2c788e284db095c136490b810e448a481c055221923f6304852e871f1b2c5fc838e91f30d9458148f583f63bfa478c03121ed23ae1af8bce91cf239c1b283631625239e5f9836b1595238e3688cc891c3140c2be48dd8da2569a46dc4fd077123467939027046a3eda44bc605112d12ae2c884ab292122ee0ce911a91731ae434948b78c1a0bca459c4b101ee50aa458c6570daa12b494b81bf028e1a4c94a8180915f430471c48ada0ea398482d84091cb1229e17b935e91370df4366889a914b0d441c948a1a062410481c83ff209d1f6630087d9103d227e0dc949283231b3c18e81909137163c90f489788464f9a449c27d0591223e3d2877507ca53848f342cd84fa0b32443c35f2331220e0cd834890fb1b6425f487985f64afa43ac6570d2521c61b593a4905716c4415486d8806410a42fc1b700e2488242dd2ff29fd214e1f2913690a3183431f4169836a04ec0b4484d8c961b2c33c47678ece4b0a423c2411e6920feaf18e5090771834177482b81ba0cdc13d875922d120960a383428e57070c01a807b247d139e0e184fb0a8e1cac0ec44dd85720adc77444d597862ba21d5d2a90756414c2048e50875b53541d69053080e3942242d07b088e3b521d5c401075500268c88008882f3d3c2018e0a875b0ffc2068e5a8757103c72d43a98a8e10042b843a7a72208040fd8f00804b3e5c0f98f42804339ac201908280371adc357863e80271b4ca45400987520e9c1f0841709aa209424295970012467cab484e7004a13741d694af064e0c9488a828f002620ac1d581f31f2e3e847d58f79088a0a9c5e640139076139c012801b0042004ca578327064a236c435828f00e24dc2412c84707520e9c1f08531082e135442688251aaa2144415892a904b1b4441f88250b1e06e466448519aaa21b2426c38b082e13548bb882b03fa0eae1d383ab1e863d3c201840121ce382a423c41709aa24dc423884d10570e9c1d58dc31b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x20e4442885d109d00660e781cd0be636dc09f81cb003220cc4228277109620e444a8357105e559c44e88311092077429c95dd1ee500460118011021d09de00c82d7105e09dc27481cf0046135c0088841021e03f47518e7f054e0a644a38fd10c6e17da16bc13f04a209c426b84df111909de00c81cf039a17cc6db883309ae137c41a8357111a20ba00cc6771096457c1c180190be604fc12884e509be22ac41c889522aa18c49b485992c05066636a8bf08193067417a4019909604fc05d915f05ee03240cc835711ca09dc45e91030e9e1d7c09f81dd0032004403988590e2e0cdc16b427791ca0064008875100e62164aca89c500e21a7a0ccc5f3039e07346db80c922be0bdc0d98023039600444698909033223b49f48751120e041c430890d0c02045c78f80f50d9a171c98b41998be6073c0e68db711a604fc01181cb00220774482810f01fa39dc14f8e8c8193457c17b81b3027e02ec0e781cd0be636dc1c0801903960044ab3889d00e609dc476890d10c2180c0ee8071022a0b6c65c87610dfe06640ad80c884ef00640088073113a559c0d9813f039e072c09c827711ee21cc42ec1dd00e21c5c19b8d7884ef00640088073113a559c13b885d00e223ccaca869f8a72230213bc89d0d3e0cdc13b4717827e072c0e681dd00e235da13bc019002201cc09f81cb039a09dc0ee8d768d3f00640088073027e073c0e5869f03ba565443785391ef51a7e09f80bb0702073c38b8071197909de09f81cf09ae072c26f81cd0d3e3bcc29f889d0ea222f40ee8f6d04ee20bc0388858917b22141ab88ce91570734461488d913a14fa43bcd691b0207d46e745f38be6212e09f882384a209c23a8c1cf03961d423d3c1390f4d1d8e0de8a4e8ea30c9441d469f839607347b781f31e1917ce09f825104de17cc42584d709ca073400889590afa093c04a883921aa1a7c03888768d3f254409f80bb09d2073c01181cb0022033437b912f220623ec9f4956722f21a7c0868d4c8be719dc2f981c122be0e0c09f825109d2008c00c84d709ca137c0e6857d118a093c41c88950a7e0c943189369095205d41eb93d3024a4ffa33bc13f04a209ba2f9c6770be6227445e8071115621622f9c6772b2a17ccab3955f027e0e040e58751108a208c42488310b221b2429c81dd0c064ac47d88cf10ec51d4609f8381039602ec038886f10e621742c886c90a72077430191031f6233c43a886690d5917ce33b84e909ae17cc45e807110b2073c0118011111919de8af813f0cee227419288bd1156216447288cf036e4882455c1cf0046004445548bd839e0734417835906e220cc41288268cef00640088073027e073c0e59595117a19dc42288490a7235c46c48da503ba0a7c4189567105d22f609f81cf039621bc43985391ae236246d281dd053e2174ab388588cef565400c801100e6457c27481cf0046135c0e581b70cee0cbc2f993e9111a23944e286c90a72476446f4677aace19dc45e48c589ae13940e6857d1187519412748bdaabe429a33bc13f039e072c0e68677117a230446188f303ba35e419b8d76918704fc29c922111ed23060e781cd15d122f609f81cb121224344768539285922a6a6c9130914707dc780489daa3622722d3c5390b4d22760e783272ab20b221aac89d06aa22a41b6888886ab0d541ab887a913b228c469835b110122560e594b6912302f49624835906a20cc1a88826907b3e1481781f51e5918967c081f520490c160dd9492857f45cc400423b863614e4471413f857e04fc1828269039e135c27281cb039a18942b0824d0afa36dc370823b107a22444138899111606ec2c7922305ee0c6c180889d10762212448c09b108a20d4419858f06a2482241ec83d0136224211dc1cf039a135c272857d1b6e158444a883d1282224448c823b120122560e684d709ca15f436a81cb09be22f417b8839112a230488a8693097e1ae47e748c1839622fe45a8d311a5d225626b84e50afa1584274802300221a3425390d508762254af181cb1c3634dc0f98e06912b253444a891d0b1e3c0a45ec4d709ca15f40e781cd1b6e158400c801100e6073c26b81cb09be356c298853f107622f445f8921060223ca45fc5a30fda1fbc37f8781117e20d444580bd0366033a45fc301125922f60e58e171c0607cc699423b86a208ea312c30504d2568404a94650cee1b843128845128224844848959017a491a312d465039e189445e82cb059205f4963955e917b51940e780190396137c00882f7117e0b4488a8073117a15a46f348bf85ee06fc1c484d709be05f40b89267117a22fc963853e917f072cb0948bd909625144928877017a548a435c1a904cd18960e780230022189443588ab8d3e22360868f1e90d72354474835311a51896a3284e5003e0fec274802309ae072c31288391ab636bc1ed90310ad205f425489510bf210ec0c44839803200440394625a8ca00640e580110c4a135c26f80110a6214fc88a86d921aa4b040be84a924d2252449f94e312a1207e326849507ca47ea3ebc1bb29f108ee0dd823b24190c1627284d70b02550c00f83fb09ae004486a83aa847702e491285892a0504fe41c82bf027e519449a82bf09ae13940e6823b0da2244c1348581103d08ee4468305127624a42c780bd039a1f5c455823b24f91f5e15f89290b1e) (ReplayFast.packedGroup 6 0x479e18f831b14851a7e34f8e028ea3045c3a84fc19ee207d47e051c1870a06b26cdcd732382366a8e7c2f32c020bd26c7cd8f1abe08e46b24d8f846a08fc6c751cda162503a77ec835066135a677e8d68997b382c65e8e42a397133c26d85f0a38308c46dd4fcba9523f2a8cec31f06322bd285fc587106a467265cd04b19723d7a720d0bf1c8141d61c2833b20e942fe20490bea007400c718840f1fed46867ae82031ad922d6a5b8de7047e090c45a8d2ea33f048c30b827d05e9467628f8618a33711ac50c5199aa5616f4168519786c20db41b78af6a323182c0925177822a4bd4958516f9e1a0bd28b5c08d045510c69c68431259945a632f865b11a5456e2818580a2a31b343145145a7ee280407e8a2ca26f13f428094871ed54436a9585f6a1e70624122508187fe4202873c6bd0d6618fa866c6bf03561192853c8610c7515feafe857ea0eb06b40738cf0828319840a0505b8a5e13aa76ec0151db9410ea9b9178a0834f94afa8a8ea0635754882502da166079a810cf0d0d85407e36995449ff74ce48564fcfa30e07b27dec2e50d853eae226895a9f43256c228906e9f0b153c32d84ea9ef3490c30984ea9ee726dc4b2830313693dbe270822a9edb0f342974f63871222548a14ed9a8ae3b626facdf31bf610046fa4f5388a2113c8324f3d9d6e40b4224901e9e1b185430884ea9e0708ac27082929dff1b4c128813f0c5e3bce5f380088ab315643614eedabca41a2770c62f0c6a1b0a76ec01d02493b2607d812e9d6316f42fd4ead95e60d6c6144ea19ffa4124310904c9cd7411c2268ebe8c7b218431e4e61899e07b23a3c52b0e8d397e6da81271d7d39460ed8cbb0b7a0ba4afe84ea9c2f17ac702c6d30d21373e0f68881106a06b26e6c17b02ea06b26e5cdad066536f64f889e90b9e27ca68dc0471a3536be09281ac9b3b401415e8eae9b3321844204d89aa5613aa6bcd42910a535de15a8f3c9a93021c05847078a1a57e2379c6f30e0e259407e895e8e0f03dc07d89808de725c44de80f51311001e01987070de6001a699c0e7024934c62c384609a0f0af48264cf18b7a0a3a677c55907f90d061a0822a999f0d041164cc98caa055265ec23f197308f47344bf98296009a5f8c08f07f92f0e28192ee978317742e142a990860aa473f4b7b80e206dc18c9219060922ee13e88ba95d31b5425384be95a71b1c35286690c452a4e4258a4f84ee099a2aec2570ab9240e02b890292bb0074086495b92b62574770844b1d91257621f84411da5256e76e8eec92b306f48d84957857a52f24aac60b0c85254ea558d6c92a31b1ca004391836a0d441c8919a803306d41b1951f00312536430863e92931b64aa945b194d22a4c1a98a5e84f716c413d494784ae093a4a2c4d30a7d250603889bc927f465417a493b89b617da49cc01d045524de282922b09b614fa49ac96705f225aa498d1a703d924be0208106925b002c9834929817a163c2b5914c924b56a46288a65062e2f12490c4e109a6160248fc50b0b0124760058d06923310ec2db86510d2511ae2358a0706a6282245dc321123e510417886af1175244e36d88bb2b1524360069144921300fc93249078bda1794275490581f24a0a480c1b7256233bc06748ff81c60b1408648fb8b5e13dc33885490bbe1fc48728757265523de2ee829291e71bac90848ef8d9215a496848ed8c1618fa474c64b09320e3a472c569244522f624c88bc91bf14142fc48d580c64df2469c53d0a7613aa467c09b222123360a98661283d232e0a98661090e10e41a3455d8122157411448c99ffe3fec21f8ff6918f0b9430c42a99e7a0aa478b48c5911a086c9a084ea8f4f19343d348c3815602a42c348c18b6e4f148be48bd8276465c93993be8497021412548ab8caa1a42447c4950b1e223a44ec6c90ad24a2244cc5230396141431990ff2a56156c27548958a4a54123d9c62708aa1ecc3fd47bb8f76225a004c0092bd92236004946c91170024aa848898012556a0a8c00902a12216004958891030024569487380125442437c0092a252186004951c90bb0024a9048598012485a429c00926fd213e00492b6909700248b7484980122dea422c00924d51a660048698901300244044841801245420c3c009030d02de00480b6907300248794835801243322c3c0090b0d009e004802689d70024275467d86d64efc916867c906712542c785690d92192c44788110ce920c62549368905f10242078f92904f3bcca5c8d5e8ea306e48e54717a7d20cc234fce1703ea38ea0d3c1a70d8519de3648bc08c3b125442945f38d9657fa26ac38b09a9152e201854a89cb0c8cb06418d8a52063226fc5bf1d61135e2808f528867021c3b44355849218720a6c14d08650b5e303950a8533038cac142778012094409f91a0828712cc9ee410f863e500a05ac34d28f1008e0a19460803306d4a1740118be6004442584ad26d1004609f825104e202d40878019039e137c8af80230022220488a8f1e816b02d4455813f0032226441380bb021e14c42b085a30fda1bfc5fd884e816b006443d84d709ca073405a85811f79043e08781cb107252da087c1cf039a17cc6db80191112043c1aa801111023c7c13b868d118509de440834d26d2222a087c13f04a209c4011c019104e073c0e685f31b6e222409f81cb2ace)) (q (ReplayFast.packedGroup 6 0x11247b048478486211aa67c63b2a6e234a741ce83299d30e61b58c38aab7556c42055839892322c1b28bd2a97303f407d8a0a91f323e45e28ac706d62f72a54c6631dc14b360fa8f9a8a4b52e429292cc9fd352a415c829f1fd152a67a582a31e313c7e2bc94a885533c7c15448f991f2314c1b88aea91f30d8c47c4fe59fca4174829882b1f7d394eac18e5302c637caac4cae715e9560e0b2815f1d9955d601a81d8a8f70a04a3d54e18d0e1a0481053a583464e92a44c15109154f1e36691d8a36b00fc48680b08d6b1afc35a863aa353133c8da50b1a9c22712384c03b0e11039e07393c69d5b522475691a89f5722243614d7da16204324a1cac7148a2f744a18bb892b735f44ad844f1f55557e36c86d50be9536636c95b0a1830ccc19486d91c6b183431d4e1f881e387a457d0c1115e53641ff8e34a9c30c7ca704ed9833612226facdf51db210242078ec6aab7079447e5523aa46556a1fbc55507ed556e5228319178955569ed85b9238303ac07391c10519554e2aa83fcaaa326f45f781b7175e26f49108b74aa8744d4a9fd14b25693406aeb868d1a0154f61948387292253e2a9ac9e9190e312463b86d11121294e189830d05f6294aa94d5c708ea0074add83fcaa470c4c1868a64a4d71b5c9354559a85254aa2aac5550ab1548621795dea957512ca55551f9a0255b2a8ed5bb2ad9509618e9424aa2b407c19455138d06515aa88d5451f9d543616b884b2599542e0088840aa0b0dcc1b38bceaa07156c2ab8ee0a9f34f8c36c864128ae551419454e7861a0c4c53454e1861228fa96ac3870c1a57f28f3c4cf25a916a62d491e6a9b343047194035807a00d2918c6a72461535636c863aa9871b4c34950cda19a2c82810c387204152f6ab2815ca9730b5c44654ab8f061b0aa54c57b25995246a2583fb07f21974770548b95b62bbc5078b0f25ea2af2a43ce6502be3b8aa3ed44b08f61b0aa3cd37d22b5338619d8ce10525213e306884ea8db0c6451353bba7765672a32c90721cd250e07b8942a8c7419c7728451214137ae01b8dea806b00d401c8df2a8c3051c7bc54578d6e1abc31d530d82ba5594986544188ca117c08e95c6800f057c003494589b62512a1ac43f212150be8198f831e694b3636992cca85b2b8c589835315dd50ae5c68c871892303c97a8a74a45b18d4916541f8d6e473aa09d165230d500e6448539190d50060d9839ca7ff133caaa53f7a20a170c48253e7993631441b58b00a7bb2bfc64c836b189d4efe270947ca31b003c8c64fdf8a7227c27a8d04d1d7e113c8234ec1a2f614e46194ea99d820adc14f8ea89d833f7c1528ec09e8b2f3420b4f3fa8be00cc7054e0d9eba2f348334e099c1238347a284071c0d38361ff84031c1938267048f3f081a3d429d9c27d06894eb6486804100e62164ad693b2a74b06740bf4903802a240a47dc2a311f51e9e1ac87a6a6b71944b0352f583724e92442c011110911660d88458a32f50d49d64b45a32e2d12764c3171d91227624a889ca43f16e447b486f90e621ba32dc65b25e9244e2dc935a90eb1b5c43a4659864a244a0c6c5c1243d018e031818c829b19640a653b7802213aa8c3c1db230d4ed629586c290b706cc42d48b3836222ca672cce52a0d49c636592708e570e8c39553a58b2256fa22cc11708b1471e36691c6a72357ec94145678d9a159a9c6c6c72b851d0e1d18742a6ff185c9db537d8a9a539a427d41d109d05ee0bd817512113aee15b82b91d754dc69588b42a5a34194835844f1d951ba637492d0a6730c341898a70a0c74acc562831515e93eae2218fab20c54c5e633837115dd2166a0e8858a60f0c5c63252ff86220c3c548501988024062598c31908d62cc297ac28506894b46532830114a92cc618c8b3114c54b3e1418342a0df40f482584012065417e7538ebf1e6a0a947ee4fa1a0923cd41008db4976f382c2048f4e91d723ac5db40b5816a57a22c3c58708c534e67d08d39080235027d0c40f080637427bcc08d045935f68378fa120be256a598c35123352c867bc86c295472cc45518b20968b35f4a098b44a59b218485386810d854afe04783f8a52b16dc1684b61a52a2d8295bc1b5072948aea95922aa5670c3418d89c4a5632acc1b58b6ca55303e46ad4aa386d62a8a935c6550d85483e0d8920ea43303e41d34f8d8206041401343a7874e530a6bec36506c62ad20fbcd7d03fa07dc77c4d7d9aca07c46be4db9a432080e1018f3903fa36e2101c1ff04063592747ce8f1e423be40fc8f389d1f49ac0ff81f11f19352e6a58e8f03e639fa94aca2901ee2aca93ecf27204a08046d54a1d943a2d0c18c8a28943b0c6c18f8a1c9b0b07f40f88d84a30f32ec8c344e78746139a482c90527d149ae7be81f5200149760088183030a0104440525b8346024c41a5253847a399c0fa8e1ea48f465c562836915a90d3e1a7836715bd490e168923f88720622916c62f2419487e19f80eb052548666d48f210402400290bc349029633c41a24f339e66485c71482311c15485e11b823d1e1d3b7676e81ac8eab02fc3aa485590aa0b42906d5fd120d482685881089b5f45846d7520383ba470a8fdc31d2579479ea9a953d09d537ae01d8dea9edb54cc7b6830d062a29ba7b6d1e71389184e3098f6c9eff3dfc79181f5201d3bee0fc81ff1df5) (ReplayFast.packedGroup 6 0x2dd45658bef137a4a445e952958b864a5421d5061a7c633c41544fe38636285a778c65f27652dbe4e28a47063a2f1a517cb6f17120c5c5174cc983d2461c32b81db197607a40f3902d230e005400b8cc89dbf3bc48308edf088a3b3a1a0c08d068124e62ad833d127255aa751c88909150d3e1a7949915d50ad67f182b5053a3a8a7f1cec505363f8aaffc56f0bbd57ee05b8690ab570e148219210a3af475cad555f981c64dea548ca9114d20c445244935926a3dca41dc5b9107557de06280e69b3745e46a84663867a198a6c7cd8f1b3552062aa90e2a8cf354c2288de0a057519ca4089849c7b06a492d408b811606b2208c4111c7a1034207902a9c7b38f42058e38a03354cc522831514f940468b885dd257d379615d8de49f5740447d5840b2031406e35b852ea023404481583ff2035358e018803d1ac557d653992151461019e0d28066a01b4bec8565007815602a442c4faba01a10148034e33810602ba208d011201a104471941ab8c16541c9e981ab1f5557c657d8c4906a230c2a6bd4d714d20c7c63255edaa6e10d2af4d52b2ab957968269033088a4112aeec21d015d4c6e165931b05a5466e0818698843b021c10e855e9bcb19c46f2446b88d6466c538835114c53bf65738efcab53005cad455d5969e17845a355c5ab8a027c04e8988ab8b2bec04c89e8ab870c2452a55c188ee1b0a331c55b0cc556fe22d83a4ab6305f405955af81ce0a3a91ad23509914bce28692f2ab5b0f5c03342238446099aa70c1b724e952be7958f83201d3d8e8d28f630cfd49f67938f83201546869c484eaa0fb228ca5745078a0e46527e5c40120f93eee93e91a103fe53826c2cd85046b3f2c11f82351f7536166c28f5eab5746142754307860e30521f6c25707d9526e00a801729362352ad4c01502aa42caad3cf0d05dd5686a1191748aa7154c36d911b25aa220cab5502f89e613e48175597833e19faac4c8d30aae156c87f534ba696313aac3c1a504cd560e0738292aab71e44115401380261b4c2f580ac8bc301c40db839c8bb7178426185daaa7b489c09454f9a56a44ac9b554e183fa3772a59d1a507c152a628489210bed511e99f8fd6a2b756648ad5239a6d602f491c53ad810a2eae12d944694a7294c5d58a43060228fa5d5c319060e2eaa6c2cf0f04723cd250dca1b00e2263a451cd8511454e2e425826ea62f3e1c7975303a3e6005cad748df8c6618b446f52f98166211a974d1052196117c230852b27713df60f98f7c91bf2104a9588de9147228c6b652c581d60d2291ad5f71e6a0abc7b04d9d9b3a3c82909c0e7052147662ee90e2a12f0a3c37595f0a0b7425c7485057aad60a4c269946e9cef37f40af8e76a0a30d141a3821f17f13fae57290570a723bf27c9d16906893bf6ac48c2b06be31d2473c8e7262e2f22749c0d901b63faa70bcc89189227a453a8c830d9e47620bdc17b11fb0e24138417b82f609ca0d7c2a51fb105ee11783d907ba4634486801107be0bdc034817b06620ccc941829504e206bca2882c319d63bf43a8824f04ae15dc70b88fd2a69385e27783ab1f163e4caf947519d26179c98f41af87ba0ccc1ec8331250609c43a89243052a00441ef82f71dee0b441408e170a1e484c0d74e1780d254d411783dd121a0f7c126846912873d147cb48fd875615dc1274485890a414a3a8c33306620f741ef8271275a565c124850e835f416c127417b87b2463400883df02f6182c94183291e261b6431d82710bda23f48f3922c82f70f6400883df20a205ec16b8197065218349b185e904e2183491a41978bd6515c70b417b832e4ba482883dd121a0f7c17b80692a7a1d441d5803f02f64b1c0574197a31a414497492f919d618d49c583dd05ee01a44a192c7097e4c0c0d793730de657d418286d10ef61dfc96288910e1e1bfc0cb8131019a29cc04d8a0c928709c448683df2a7a46349c583dd0c6a0ca430682f700d212340bd8942a85b18d4a9594a882f7243401f817b015d250e1d5824f2b42084c08993a5128623e4a5c8ebea6073b2c76d843f1dc539ae7359032a5f30f7ca7c52e9a5d2463cac892c6a5d30f741ef9051162e0f648c6801125d223f413852e9864641441ef82d127c6463413892e904261b64ab54f979f2e3d0c0fa906691fb17944258ee125d2156c12b88fd120d4ba6a5a824ea0a300441ef827120a215e42bd950ca0a341441ef951d29f14146138824920a246341ef8041058e425413b93e304cd414619182710492463400883df23ce48b48c486d927c6515c16882672ad606941a44e479c8e414291ac84b2ab53a0e61b8c5306a22c0a65ed2f9285a4c0c6334cb99d063d6a423ccb9108e32f282bcae50a722b9a77ec331007e4d641238efd24693e4e7c1957525d23954712958700f6415c0fa8f929d27142442585f10af253823a8d5830ea13a0e7498e8329655686109825b04ae4dec17a505b84b2416aa5ac03f26b2293a97cd2f928593d6e7ad94b4a4274d641388273231a2434008803f048e20d413b92131096099aa59d4b31d254eb613882730662004484a93ad2b2e085c786505b9096099c10b8f0d20b55676446884b0a5d565e8c6890d0022010484a82c1106a48d613b9234ab2b57f44704c1b822a306aac9d18f2b2301040bc817324c91d466418a750ea23122ac5cf571d0a))) (q (q (ReplayFast.packedGroup 6 0x218478988d30d0a171407285ab0a763e74332861b052a0f5c13882510712542c25c86e120b204240148020876313fc2ec4021804a0084b058f8309fa3d347808f0f1e9e146c3a140218042105c1d885d98bb2076281aca6f153e0dac50b502185a22f040c4488582f222127cec1db1976580c12f8270910b05cc81981ac8e2f3f947c545219f3a567c7ce8521075a38340088249049a0f848f38717248605e40b9810520660cc41c388d5035a441c92d4717a3ce4efc1f083cf20421c5c02581bf11091c5e1608716a0434504974930501f2097406b82d1217a49a48c94f9d8a420eb470680110af615e4342868b204250647ce502180220f8482e9035248605e40b98331070e408446a8e4c8a433834124852105a206249218bc11dee0b7c7d296248a430eb470685212b3e0f848f384af096e09c49c8892d07a14e461c482c10e2e49a686582e525d207acae04521875a38342bd85790d0a1a2c290926922aa4d4e96e9388a4d31a2c3428011219b0cc44968e4d2041417686581eb204114861d6868b0d0a15e42bd801120ba4554a0c8521219941760088579075a1a2c2bd96111c1a0f8413883892c0607ac81ad391066140ce42e82709fb312b41d64fa1a71245527ced021066138264de8bc916ea2fbc0dd96208d2700442bd80b70d2530c67988fd9054e40ea2e0c5c1253d1ad65f98bc9177a0d4c35a433f835a0cfc90947d7961e2bbc4c487d71609248e41a82f48f772b2c5e9849717d91c16a159473124516a626b84ff09ea41ca1d6c5a926d21b8470490c10b524b043588e0d0dc238249639369049a06fc0c1814503c2430c92f818500220b04082888106620bd40f189050e0a568c7d08f65075a30c2247c48f0f752026a0991288b5309249b485a91c121b543498809097e1ae482e4e09ab3e1b6431884bf034256522d4d3690b52430235acbc917de481c5ef45a98b523834124824d1c120b040258f9d26d2092436c832328ae18ec35a93e3097e530c304819b033e09c41a4903304cd3e769b483311f3a0b7413f86d50d261ae481a4e09852a0b449b482490f2224b470486d928ae1ad49f184bf2a2241760cf96289c13092489093690b52093411782f70662417465e8e08a2430d141a186af206f066c25f4e09a6d2411c2b084692242455c70484a1179a2c3c5888539206d455ea9a89e900e229d2890cc671966481c652505da6d20044124857b0daa1a4ca1a80b6a06b293c1385033a6a6415a491c92315793e761608f9d0661248e5778b0f15f62c142558b0c8b534da412495010b52248c7b48f65a0ba3d92491c2c1224209f492183232066455c94145a9aa02383412685a906661b6425f810b033609c49348821158611ac491902aa06740d48198feb2c5d40d68238feb213116a61689501049258b482e90330b7e16a482e83311fd60e1c81a962fa142112c833562d9eca411c2df962d0b531b6425f819d0b52182ca8383d70c7558b61988feb070e426481ac50326fa25148ca939122fd2c5624d849d091e2c5249fcf0d127d3cde79b8f832069540636a86930caa54042e1895b2c570b0408555018daa1a4c2bd8011016e0924a8094350651540636a86930caa1944168919320ba1b5434986510caa0b448c98f64a86b1aec1384c3faa02319c1a68c3ea0bb50d4225905ca86b50d4835562984ce09c28e9d1d32925589e29c91d29863322c6248353186158968aa83a6a06741342259032ac470794138561f8d62587a9e2ca4114a20d4c52145a9a77e45fa232c1db219632ec23286b10b5116fe2ee85c3068a0d0c2df93c4ac43164491155878a72168a988c5392215237603888dc8cb7004432d83431096561a0c6d31103192a4e32d828315253e769ec8ef7197a52da6e4cf4b1b9207cc7ce4025804a370aa58c00b002e52c2b0fc6b70d7a2c82890c2c11782256a7b4c5c30bba44820c6c1e9205a06348c34f099aea3da40fd8f089feb0a7c15c8ff50402369a98ecd7505463582706ce0d0a1205ec1cb83992bae12fc989868d2639575e1c1862f26d257f4aeb5607813603325d6c9b917ba2f645b88bad165f1b2405d8b2e99eb163c67a540193722f645e89401158d58065ee8ac706be2ee28e9d1d30b4554ee5e48bd3137a2fbc565830501364772a2cd4590d0a5266a4c828d285254eaa4cc349242e0694a1495aea8b34efc25785dd05193c6e7ab8f0f1e9e20ac78d4e0d82f624348c6826907320e0c126822f2932559c192934926d20f7c1ec928308d258040c494591c1a2712a2cc32528b1580621b9043094e5692a2cd601048a516464150fd948a26e45ea8bd9036e14e436690fc99073224a018c8713d24f1c6415593a77e581c257549982f609a41cc838304920934117936907be564c486846925a646340bd80692aa20a54b0b82d117820624a4c89438312250aaa8c383065e18ec83086070c1645e487981892aa158761c1905712b2586e2ee84aeac331dbc1bc5617864e05eab0ad37d11c13a360fa8e8cac173d847c1906a9fbb3f74b0a82a32c1558567f8829f1ec13f768268fdd054e3cd2b08c6b70d7a1afc5904bf18aa22fc28e0d1c1051d3836706853917dd5166a2c84dd1c163d0c2018f4eac1b0c840bd56078bba0a4282ec44120b92f065e092f0ac0348fc1545499971a4ece4f48c0f1912543c643529197e6) (ReplayFast.packedGroup 6 0x1cac83d498d8a36093412480210a1647540c284ad0afa0ccc5318dad0cfe09c24c1d485130627541a8898c9f6306cc04d914c8a37422c010850b0afa146c7d886d925aa0ca2845c0210a1615e40088fb107b6378a7d8c51b06653e768a191a504cd3d460078049188931be7428ee50402354a395c0510e551c16a1c8aea8b9b31bc7ce8af68a3700842858fb10afa09248df90d5001e146c2e685bf230a068c1e984608b9b0b449df8f890525146e010850b237e0b447d8857d049209342b082f70872422c2ee93d9230a12bc0cd81a5097e1b646d6867f095e1734a4587050a3639922e6c5a91ea22c542e6508b8042142c86a800f237e0b447d893bf05260c8c77b959f20bb142c86a8fdb80860e9a7d8c0211fb60f4c1ed80210a1646fc00880210a1609c47d88330828b05140494ff59fea0a3282cd309052540ee2a7838521ea485c7fac38705c257f2683cebf1a0e3cd27f2d1d500413f6e28580110af21b4c7ecc3db214d31be24b84a118dd3ec62bc8f0d1dee51ecace4f9d892a2bc2566cacd14064af45624f8987a64a0a64ac493192916a6771909d0892422a131c26303cd13c694f933e89af16a426b8f4b09e23d1a7b4cebd057a40ea2e6c5cd27cd3d3e301811527853d361c2828a8b0f1e4486b85869e8b06fc0bf4f1f80224bec4454f1d81c202d278dc27d283e0d1278cd5a9225126fe4df89bc91e723cc1464f0fa2d20d1a780c6cd21d93bd66f084451ba9392e42e8a62910b01c4a00439d80e20e721acc88506b1383621a81888a37146ca154de9858255926f1c6d9214d36ce78d8f349b0f454c8294d79806200ec6a14d4ba16e24b26a2d1e7245a4c7a629c0a90156009a07cc6810d0e179c07c4b9383b632ec8cd40e1808a42b486780e106852e0e5e48c2506ae2bba4adc8e7016a16fc4ad4a63834a067c0bf47ef8bba4cec1fe433f85be0b8419f81a703591d0e5318d44857f1b3429c82bf0c4517369ee86cd1726314c25a858f0e8616945c18aeb13ae29946268c070fde02ec0d985cc98a7311c1b58af89727314c5c98a7f25ea305a44fc7ed0fde1e943c0889f07c25374a4283c126d5351615c8ac39bd207cc7d84a638572250610081f51b19231e97488c691d757ac1a6836514c513560fa8d44816b23ac56184d5016923ae26a88eb15850d66581835915bd22e60f39175234d1a2e6f190bb1862100c34582a71fb522161b88357186d2156011885490db3c043614853978a2bac1ab8c2090733e240f98db28ea31acc45c455981ce55aa1d6d42f1e363e0c7f241a182be3a1a010c75100420eb431a86371c1a0684a8e4525870609a42ac41a187c2142400885790d1a14940d084be8ea30eb401085eb0c5e18d4ab692dd2bf91d0e81f92228b8b361c38143ad804214241d685f70bea16cc26d86870af214240088333070609a441c43ad8042004498f868d26d2017e02f833081f3461c446405f8ea209c2010c05f004203e41348328829b3d5c2228f60821b053414540f980be00841d68e0d049212dc25c8271070603e425486e12c2a56941f0832f28ae18eca4c860b2bc257b40058017021a554415490f30312250207cc27107060eb425c84b700be00847068011049251642e2810b055203e400883e128ae4f8c31d83451e3e5784948949b03111a2e4368e4a8bb352dc7fa8f09054607ee78e8ef503f635822e2c05f00420cba02fc05f04d20e1c01083ad1c1a0044124824d045e158417b84b90d16140c9be83d72c2a3c3494186850dc2129cb0187030b12097c13088530d8250842e2810b247e455c3a18d791a96378c44282bd0bb2026c7254d798a4217641b1835718491a2e010805f04d2430202fc05f064a09c207cc50326fa14ecb0a8d791b31017e01083ad1c1a0924126822f0d16479c8aa83e101f212e402f47179ed2441202fd1e7277e0e1c1388f0f09521c0c78c83d1086a002c00b805f023e043487992a12426062464182a90e2d3c669bf85bf22093c3e8f38387095e042c2ee937f07a2005ca4d959303120aa4948468b870e3834008857b0af21a143458f0d0d861daca0c83e09da70adc15c8ed2937f25944db92bd137d2576006895c9e03461c2cc4d9f9b3e3ddc0f98f1891fb1c0c47e8468804300841938383075a3c0428191552832585428f96029e0300841348e0d24320f8270bc3210582385c00b961c9c2f0c841c182c12c3a0074afb48fda4be1e4228dc09b0a3625c238bcf450e2d146e4ed89f9139a4bd44d540218a3600841d68e0d049209341178271071223f49df961507c206fc25480230e0610ecac78e1706464f8c42a8105149d385e1988f01220a500c70b4f01ab1e0a543a148fd9fb2146a442c9db13f2481c4fa451b80420eb470682490a3612bc25b85dd04e232f41c4961507c252dc93491a48a37008414a83ad1c1a0044126822f05ee15ec2bc86850d1609c41c4851b271245546cc825f097241648ab87439e8a009228dc3ad04e20e2434586850af215ec706801107c2543482e88950a3622322eccb0f15de06ec911452193b626241a889d28a370044198947b28164332010c52106460eb470680210a3618c431c851b11fa565228dc011049240841d381db21e232ec03088851259105e0f98d9081cb479c9778ea28043148419183ad1c1a0924126822f0af615e481082c10022)) (q (ReplayFast.packedGroup 6 0x3c34179884b10d5215e18f8856905b135c0b281631be11dce1b6837116c51c0e5938acb06e62fca2e0c00d21c113c614792c50519135e7578fff02c238c2247c0e3274e1704145434f869e389a011c4d709e2008c9ff882d091e559c8c7892d03da5892322c09b1335135e01185830dc220b40e084f12ace0e0c25687030daa456c43693ff12420b442e184d70a160f4c48f90d50c8a57f47a891710c32068c23044d785a202cc1c58383052a199426b8189113e46348c483d905260cd4457833b0ee64992457c18901660a548b881a308c2320c7998942913f0f848a083a688bb11740d6477380523e5c7c583b90f1a1dcc1bb92532b8a382a442d33501664944149488392721b0a436c2d309e10cb6a77832c89e313c4247810a905b008c13947519dbe3d6c1008d4c89e3008c4908583095a123c8ad898d04e60e0c0e0915f065e09bc41689c50daa1d44285858121aa13c4afe475183121d42416c5c3086a10ec9f4825d01d11d4656589bd14922fbc5ef81b307391a66147828d01d645c2256c6d5094e20b2045cbf10116568a247c023050f1b842c14145963e2ca45918b271656123c58e4023849a008c7f2828702f2061428d81bd0642215425693be804709340a2828702f20b2c16981bf0046457c0088249206609c41c486990af622c436a84ad0ea255aa34cc2d3020a479c9df931b253e4a8435c93b9149d0516126828702f20b4c08281bf0046457c0088249206609c447e8e3d028a48dc0134179910605e4010850b0afa153c28d83830dba57f47d0832f21aa13c61728fda8567076c65d869882f3457c1268249110a13c41598883277e0a1c1178271037e227c436817924be06fcacf89c503062fc48ea88af17b214e4a574179ab3e0e248f3817302f121b69df933f223a239c88e925f037e27140c18bf123aa26fc457886c91cf06fcacf838923ce47540b995911b5a23541f0489f904a051c94f93a70d6e1ae444f417982f256446ad90b303d922161438883277e0acc7eb933f028e4e9c124929f0d6e1ae444281bf113f49840d48bfe910b220c9df82b31fae4cfc1438249253e1abcae444f18566220c143888509e209a47b644f184924efc8f38f6d26be1ac435790b109e2508a442c28711064efc1598fd7267e092494f86af26be3db2159c2af11064efc1438561049a0acc1348f6d037e55e48d890550876407435a42b3850e09349d282af11064efc2b081bf22be55e48d89055052210ec159901d1c110ace4e282ff28d2360c17686cd03b64c5451742af910a0acc1578d771cfd0abe15782ad1d1522166ce8ebb1e5e0aec73e48838dc20a1a436c9c51b662912424c6b12c211c5e8c78685a5520f822dfd19520f91326109933e88d33c845e68ff685670ac415582b31d890a1e26491e7050e0e0c36e915f00424554285857d2bfa11a419782e520b911a636e915f0382093412482691fca0b4470b9368856b02d447385bf1aa10a1e43686851eda1324234851b050e24348c68797049209c44418251277e0a449c295a3097623e415a850b008651bc4248a4e856b12bc45742878d0a3db4264959f08d2146c1248287056a01d42be4287899211a4342827104a20934124886d1eda146c00887170a1655ec2be946f097623e405a9385230a069413382871f1210e44738b151e7912ee7908e311d5e3ed480292011ff10a1e285946f04920e1c9df91e71ca2097425d828724251c5e1388f6d2b3e01d41f091e728de1c5c7ce486d8d0a3db4264959f08d2146c9df886d121a46343cb828f055227147508e37110a40aa436c6851eda1324234851b049a21b4441c2a91f9921b6124959f277e0a3c14680eb230a15f42858efc8d0b11a428d82d2856b43d405a8ea1138a0ad4a064287850e564a072c0e5095d11a628d84c92b3e21b4441900d1eda1a1407190cf125e00340248469115e23e46dc46858a363f5c12489c522421a12441c51b0992092413882cb01c6220c13e889f121a010484a88590d7a293a44fd59f0ac2475444f48838a360b2c0718271049221b426493bf263641640209095149e1acc35c8883097d4166264851b2b3e475477ec3e12196356a436c86d021536b61e883e090db463c8ea84c92b3e146c2b082490596038c436827d113f36e47f58efd08d62b942d1831f113d21b616593bf2c360a4a349c0bd1f611a1605a8ea08993004436a85790af613241c1915f26d2008413486851f420f743498f0d10da0e9a2cfc6cd0b3d132626486d504e20e2428d82cb05a6038c6d691d5125a463c8d190f11f42356a264c51b049a3db42648fcd938a042c71b8e93110b3f3404d888514893f365628ad129ee2b22566c10b137e2b3452480712a753a4e3798eb48e2f1c5c88e4acd959a38dc7fe815f1d69320e64182449b6701c487e4dad8a3615ec2bc80111e1a0924a2e888d04e2212c0f2886b05e528be517831d1459360e5e5831d14991a4e349915e9a0f039c145498d9a0e1374a038e848d271a4c1974159808605646eb8d6b10eb07d46c146939fca263428d86d70d26136c43a83210042142c82c82d0931b008428590d50d0a146c19086d70706008400580431f9e3e841d3451b8a3606fc12680210a16263436c86e1237e537c9df92d510aa0ca24eacfcd2122420c4158ff08e5736cc63784ff08923a4c83b8dd51cc6) (q (ReplayFast.packedGroup 6 0x392714c05501891c1673193331c5917362e687049c4f0b940f44e17a24644949604e13837e4a921d8c5af0761059e0d9809b02cd36669a5856f1b31382e85987469c13100c7cd4df9834e08047aa4df1a42a53a46c94dcf822a06c436693de8453156c1144dbf9b7e4abca434dbf9d7e390c0b090469b6710148294da79ed23cc258ccb1918ea0dcc57a495192a21a94a0a4d9dab364ec26ccc56d18e5362616e91c099730b7c65c81ac9b074a9c64d856b192d35de558849d16bd3596a0b8b408cc716f433186c286b30d64b004d5182be395a69cd41b1759333e5f78bf30ad22f4a0a6c14d1e85310e32b8c098daa1a42566c641188617e21fec50d0c6a540c6c441a79a722b32047c08f07fa069a17dd2df061a0bec604408d811a069c2ad8cce9a9b10e41674d459d2e3e8c2238f989a0344dc8a445358a6a3562241c2431ac90ff624183fc9277133c49d4cf1811a039c19d8f0299c3039c19d956a9977097c7de4cb9811a0cec7b792129863039c6184c83846208fc7e14b45a63a0a7c15c8da690d72d1443541af835e3cc2551c40b210121ae4358aa2986356bca14857e97ff07c47cc45d98bb22c8a23ec47d257d2fe65f888ad05723d525f8ce4121112c66958836906ce2c6245ac2431c1d0fb67d683ed1169199e0d680e71265122e2cd866680cf122c033948897cf56448dd4bc38dda0b84ab24bad8d22406cafd4b2b88023b52594c4011ad12c9e777840f1bf12c7e20584011dad2b366e38dbf13ab102469b48f59fba17ec4c6486d9fd230c2435d505248d1a160dc81bb12e115fe7a68cf081cb002413980e500120e0ca3c40e58d0a15fc072800904e618bc31a850900220e0cafe950d04dd15fe00480e50d0a09cc31786350a120e0c2bf468581ca20ac9b186090da638d4498872b0652182c16b866525ae002430d82f710d601a4486918d269244ec8bc906121e606243428bd3175e26f408a809d1c26395406691af2a7921ae072882b26c618243698e3512620e9a415c0090b051cae07280090e2f0c9c13946b59eb223d46b5468599722c9a072c0e50a9f002413940e58a9e039401145538c2a2f9a2a7c0092642008a28fcbef0bc22f7a28dd03f141107be8c381ee89e3179446944bb8d8e19d20d5c34326762fe20cfc1e90a4e45949da41599056390a02fc22d1ef2022476e404388d601c44c140098012017c1cc80432bae4c7c072c68d26d1010e004805f0042142c1cc80110046010c2bc8fd88087017c011800907320e0cb0a863b0c164efc12483270042142ca37857d20763fd4192826923ce07a4977824d045e15848ea90d5001e410c15483d3175a010c1228bef17e62dd44de81b70cee01c40ac404380860aa439589d52099017e00480e5033e004402f419f81ca002431786370c6a004413881ab07123c4c6a24187a09a41142248ebe80bf017c19940e58a36002607280090046567c8aa86810d0e147c5f392db1f4100260728009002214ec0c383830db612ec0c386db223606740cd80092a3609a41c180e50a76140c124801105a60b2c49680e323e622dc0cf946f23ae415a0c3c0e50a76002400882710712061c31984bb8c5a48320c3c0e504e20e2429d8503001200440c3819f8af252b46cc418780120b4c16580e301ca09c41c4853b0a060924008857d0db24b5482b85dd230a21ac257903681f31b6432140e581ca05e428480090492004498f868d0d0e03e42f3915f04e2212c133819f097d039600481790bd6142412682492ada153c0c384bb0712039427890d500161b6425f94d91f9e565a278c249049a00240bc8187097603942f5956d23ce1b6425f94d9033e24c433f40e58bd60e24164956d23ce142400880e521aa003c36c94d920ae487c43584ae81cb0b248f38011125e536421c89310cfe069453180e489770b242f5956d0a9e1424a3782710706154c007918d21aa1a120c3c00902f246f40c382692a361c5a0c3c00902f217acab68249237a479ca6c8271002224c433f892f018640cc8c78dac82f319040114009a2be00240bc8509049a3404a8f85790d0e4b0408584bf033a4b047b680110bee061c2db85b908c612ec7b68acd138912ee7538fd0801305e4284801109760e0c36d951d0af21a0400488612712310a25dc1790a12004425d85790d0e21840d544bbaa3a05e20d5c0112a3a09c42bc86811de505e68af8179002206ac2bc857b0da625320d5c24d035612ec0c293bf04e20e2412881790492004432090e7003614f446992ef0db24b5490b8a5310d912ee0d58179258e042a0d5c17900364efc138824d04922c7c15a84f1102e06aa15ac60d259106ae1578641178600449df88d30a7a439c8f382510ac20f6c1eb86d909724b540d58a530d6a12ec6cd905505692c7e0bc801b277e09c40859293267e3f5c08591d50c8200449df88d30ac21b6425492d52326294ca8c86b4905738b47148e631056396a088c79121ae0444ad14b1d80923c1258ad447055d24a63648928945f4c0478f49bf8022392a07cc1cb01f1250e2bb901092670234670484f8646213a47dc23911f5098e02e8262925f1b644aa4921870649aa47ec6cb2a4d239e12680b284470304111411d823a5482462c1cb1b9d10c62698430916306cc8ff48af9266231244fc1b924e121b605a84ba90d73e1494f42818502) (ReplayFast.packedGroup 6 0xe1490b4b318a1a4432274c38b166110c6274843098070044787487f862621fa5ffc30b22ed1fbe87a87ee92731ae449c4bb980224142465c0111f251f3e25488ca8d5b0dfc36386030d591a9e05e813b07ca059c38c87a10f82107435387ce96f744243114adf836206cc0da896a94b705e4a72482d83ee532226bc82d09ae38e40af8eb693a30c9c1384915848e46b2488cbff1e8d1b8e12686e292130a5419948f38dc202ca473d14f29e51b8e2c186e111cd043637588f3242204321e5c0510dc60f2a481c4091da922ce47593c48c9f102c61b4249a31e0104039824925c6240c488424984920024127817702e20bb696e890884933b7448688b30492091c3ce8269045909261388247049222cc1098edd2186425491782ed121a0f7c1ee83fb01da4b1c92f86e925b2398ca01864e9167085c459827092230104486918d212a3b7448a89d104d6296c110891094b7384c48a49d18f3a22cc115491584e64d7c3598b7a922308ac13988b389c21344b078a8d0be1193e8078fd5200238ec3278f2a8de313e43784853a6ca45ac0bf4343828e123c1a148519df63dfa3ecc25b0a39117622e86c2882f105c7b847d59aa23b423e2c1f50e5116f630590d10c750cfe2de833e8e531ca4120823f1c311ca67c7823d1c45193e11e829f1f0518f631e8319063e30aa31eca610636296a314c49b2699172e275884b0445162e3048615065d15e635b86b1230e389a1c3c6b105c215fa1a7c3e523b644ac8e340778db60c9442840138af201dc1a8801314c901de52e80139e223a0c2c5801300ee3c4c19840778026162c191917b0b9601dc1c3834f0ef50e1e00982f70af206c41ca434f8b16004c191917b00ee15e41a8870f13a2215c07b95f080ef30cc2c58013064645ec4eb85e1188d004e1a78009002645ec2e5857900ee171caf8949f070e300a2c6c37d092616322e5c6cd18650e1e009857922f6171c0d88387290630ca1c3c01329a615e47888e830b1657c407b85ef0b8e45ec0d88c331d821b3498c8c4b223a4f0491791951d7101de2bc807706a2172a03bc0131e223a0ca0d917b0b16275c619892700ee312c1c3911d278209fc36a84ad2b9e4ba22e5c01322f6274461985e1185d004e2c58f111d060d3c00480128af315e44c3458d8c9e12c43ec457995d630cc2bc917b0b1a06ec505831d1d82238a2bcc34f001215e47888e830b16172c00945799e223a0c2c585eb069e00442e986d30bd615ec2bc872b0c79174e05694d48b972bac29882f71866355457c458d8c361aac3688ec1063618a499483048b17214c2c58adf069a2b1a2c5c35106c62ee203bcc03022a3c7c8bd860329b62bac610837d122224547888e830d9a3c940cc8c4d2be2527c2e985cb241e22cc38784930c9e12c409c837d0e3a1f143ea948d2532163c2c5858d00ee1ca2792c009069d3c7e7888e8315d630841ab8bc51e2717ac1a78f130012065a789c00910e53c46788945b15d53c461b595849e1b45b46ed951088bf587c22f421f803a003410f8a4e9c83057c16b4741ac1a4622378c40b1c81092e01f824a814b2e4ca07407980f21d0437891331cba02941af957e9e07554c00e95ce9dfb47741824ef3a00e430c1794edf9f96426a548ca911dbe4bfc9834edf938a0c745e4446388c6004446193a49dbb4b74ac84ed39096514a766c2472c5102b635880ac90e700444394ec78d121a0ca9591a09d8b02ac86a4e0da7a6383275dcf2508023cb26d3ced31b4d0ffe1ff88a0991327144dc8bd10bc22f62641c245190e31dc64485e113d12c7ea9c8b1f1d9a101476343ff814e320c7888231047e0ffc7e34b7b949e09ba1ddcdeb07751a3e96c91930ca21a3a3e5c7cb07752ad612b8d5a9567163c75d41798a1603940bc46458c8a2d22153cf911df20a9c7ba4aa99e662aa2558d5bf035905e6284850302f12abe082804a867f0cfc8e04aad89a6133c9aa4aa9830a36fc16b4aa78bc231621c1c1a3037a0e0c553890902fd2a9e0d181bd0706499a552c13b23912a86aa2919093ff11dc0c5497da26a21ee1f286f70f42476a437c3e523b50b5e4ff897d10de2a9416b8aad022e2dec558486f95522ac44be81c1036e01c405e80d10dee1bfc3d087ed23b62a9c1f28aaf15d22ad41c4c6c90ad24ad216bc2d710f63b1455986d90c162ac44be8aa9017a2a841c486c310de2ad43648aa71daf15a4a9f8bfa95432ac47628ab312fa2aa405e8aa11dae54945524ed785ae2aa44be860b0db221ec1c193690d862a9c4378ab50ad21b2447794f90fda0f04447845f08ee2aba762cec5156123962c788e49d8b25f42f08aa88d83098436042d792fa27fc55482d70bc22ac275dc0bd036e0c74a4e89d5a4461dfc37f87a5275e033a16bcab113aa2ac4559887b13fe4f8c4be8aa9017a0b5c55a8ebb154d0b5e16b85e927153aee2c486c91d5f15a42d287ed0dfe2fea4eacaa913fe25f403881b70a62162405e91350dee1bfc3d087ed083a168c1ef83db01662a9c20089d49d4f1b840854e05864a05ea439c8731c0908462a482109d1743fcaf44e599cb219c471f4deb806a37aa3b3c76723dd387e70f8fa89cb7396c8544e7fa4fa39f611794f29cc7431c8114e5b9cb64ff48344e5b881a102c7344e5181d2571a725c4a92581390633985749c7b0f6c0724e2da1be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b2476b4ba1973e2e544d589d51719244685783e090a32e7c51a8b95135617845d0483d87c6478a3e8c7d114ae0be452447d1861e0c0c5d747ad8d924aea2d4d12725ee2c7a035cbef00d632c22afc3e51da914be36795610fb5110e926852f078507be8c381ef09d6212c2af423384661f4219cc7ad067204e45864441888616a477484411db51a7e7bf8851122107e634f8e21107a103c7b381f91e0d20f670781f91bf91a7e41e840f0d3d38860f881ff1c42103c7d74f779fce07d47bb4f39943e2d44aea89968343383c0d08f388f5f4b743d745a7a5ba169a321d2dd0c850f0e96e83c29aa34b746a84fa9a5ba560a22ed2dd08b935f696e8d7c9f474b749044ab1a5ba2ac24ffd2dd13fd3b1e96e8ec688bf4b7422f4f0da5ba3c32745d2dd1d1532e696e8cb8867f4b7419f4e51a5ba39427d0d2dd2399338696e8ce099e34b746784c31a5ba30c21fed2dd07f932ee96e8cba9a0f4b746834be7a5ba2f9a333d2dd0ccd022e96e808a91074b74441419fa5ba067a02fd2dd00bd38ce96e8e329e334b7478c4d4ba5ba352a7ced2dd216d0a0696e82808ab34b742ac4f93a5ba56d27c8d2dd2bd93e3e96e94809f0b4b74af44dcda5ba3732455d2dd11552cc696e8b3091bf4b7446f4f79a5ba410a7bad2dd24253dc696e95a89edf4b74aa940e7a5ba039a7b4d2dd2a050e9696e83a49ebb4b74a554555a5ba15527add2dd28f90fde96e83f69eb34b74a484f53a5ba54427a8d2dd299d062e96e818a96434b745904dafa5ba36ba7a6d2dd23313d1e96e8fce9dc34b747704f3da5ba40b2798d2dd2165231696e88c491ab4b7446a4899a5ba226244ad2dd11293cbe96e96049e574b74ae74f25a5ba4f2a78fd2dd2ad53c4e96e94969e234b749bd4083a5ba020a787d2dd2a6d3c0e96e952a81d34b740744845a5ba211277dd2dd24cd3bae96e91609da74b748a74841a5ba2102768d2dd21fd3b3e96e90f88d874b7436141ada5ba06b2761c25928913b0612f94cc9d7b4b740e695888e3b113438e4eb9a5ba50a4a9b4eb785623b3a74fc3571d7d147e4e2851f13793a7634c8db693ab06ec2c780bd13aa0c122cac59528c92f0e96e930f018a35f2473d2dd11cd1f660388a648cc724343cb451d83624f32264c4c90fb24b7431c82c1229e57e432b92dd0582038c1c382992bf22f0c33144c9a5ba0b0407183871d623a7475b84c91d3e2514acc933f067a147436144c985823ac474e8eb70732251426482709d6f4b7465c959923593ac61cb83329d3f4b74109825b2bf13a764a285fa9d3306dc0d886e1130d3a261b68e8381ea3afa73dc35314b939e60da8a649cdf179c2f784ea9cc7055c0858add27f617d47744add82ae2b7453a94b914892b7607a80f717a522064408adc9c774b74a1685f49c4f13e42008cc50fa11c7e96e922a8e3b112c77442ad82f2437214bc25f23e505b61558297055a39ea065c1b302da1c7438f870f0dfa032c095407d862e01f2322d5c50c8a0b5a4adcc4918ce15a46314863892e218a47cd2dd008e38ca359d2dd12b602d44358e270bba1ae41a4814f27021acc35e88f92b2a0f6c25780ec9c730f7cad6495b90d602d471386b9069206940d1819b068a1af44ad84d30a7a513c8e0825f239d256e1ed886b016a389c2ee86b90692066c00882711096097ca1084af12b5389e109821b0a3938668ec824e92b74bec05a886b224212fc9ed90b92246256a310c6211dd12b7e93193788a372b7ca38851a9c271a0c34491869c17148cad04643a712190a6f5c6d1256d08c66f5823f04623a7a6f5ce89047239e260dc5b92b95059660d8ec31bf605947754de1940601c44c04d5182f60e5c93241c5a97a0712108d11700ff08e419b807f0421306e60d816302be39b260dce4902c2413a584c15f18352b86584835315c131366da8de10ce2377a60dce6d0ce239ba40dc11718351fc66da815f1a75137e26f8188889f06f40bf44438b52113c22190908fb706d499247c9a5a23d4c226909c8f733f7c4f742379d7a08dc74e47af88ea207478141e984a207a22efc4f70bbe3a6440d45af8ce213dc2a4957f0fb643943ab85af26551ea61c092ed2205169e171902c89cf1f8c241d12f0eba1ee2215cd2f090635ca214ce71047a3d9a202c6cd0b4d0f9e19188b6878713ac05b95fd0d290e8e16e891281ab41fc2048e6720fe100406a906684f34beca0740d5880a011c06a87af1dc903567ae842925ee428402381c320fe0e8c01c87c90e5e1e3c1e1908d21aa0f741df84d107a6377483c805101aa1b7c03f83e71f92014c13c8fa681ab377406a80d922f210ec0f98fed25063e9c13c88f687873d7483f842b08920fa41e14429847e41221e1c5ad01b60af401c81c307461f24273872f0f521b7c21483c307a641e2202d07f080a42622edc6710bb51ebe0be85cba5f60422215c2bd09ee16b4224842b0f5e1ea439b87f12bfe1f22218c4e108610a6614c8eb0803f007c2e547d98aae1f62552c1cd1da50ea627c83a89273124c55246bf8d7e382a455c6af1271106636a88aa870f1af41c3405d80ba1062499c3af1bd5052e0a592ce81d703ac49942238b2a088a140c29520c1073e0e782809867577405948df8a0a237a610d30322e92a4e0e78a928a9b153481d4587aab2161a232c1cb08c9231e29588c6870b) (ReplayFast.packedGroup 6 0x6001818f000a044468f8d23078a128c3c9844d0f32058400083f31a4a092c679418f831e34943718110831f0f7c0018cc7000213e46d9878f0f0a1fac20580051a3e05860888fbd1a41000e7d78d08800312d425984f908020fac00190eb078e1e1400040058222041c97b8d0902220014223843f19b63ed46904005800a1e143c78160800b12c4259818f084e109400284c30771063e3d586e502c336cc1e28cc707be348a088c107031e058425c81951a3e041c0b08795022213f46698cdb1a4a103caa6419588ea573472841618222336c66984fd02c2103c0ca854a82c334946908107031e15442be92c1032a13f4669840d02c22bea0cac4fd032a113469041958222336a0c7c195031e044466984fd006e12c41a58d1919b2058422684a50f9a1e241da434b832a063c669954f0f361f3408884fd19a6348466d844d080d065608884fd19a6065466d8d170806553c3cd90db0696347c22395488697334c27e84032a9e43ac3c284a7096e11dc22e834b1a4511760888cdb09fa13ccaed434b99a613f4201954f21d61e1401b81070a0a3a2ca378e211a49065666984fd096a12c468b840318f5063e27e8cd30806103468c4111822213f466984b50962117463d89e7031e478c92f936902162be4009829501320d2a0c7c4b518ee12c463d8a73020e171c3548195094e12a4640810b031e2be222ec4fd19a6041c201840f081a34743ca8d1886973e0c66f418f858e227c8af8ba2822304441a5925f031d0d2e25a84b102ba3eb41278b54831f044422e8107058e457c24384b50332559423f911d031e2a0462a8cbd18320c0c67c418f890e041c22e956502220664163915f01e2171c35484b5032a063c350846b06962bb462f94dd0e4511ae08385c70d5212d40ca818f0d422834545846b0e450d2e1a581110ffe066425a8c81020e0d2c08887ff0b8e1aa425a8195113e2be223fc1070b8e1aa425a8195096632745838c571506227c654445d8216041c37095bb12ba0fea088c1070aa215f4284834b08ba16dc8bf92d908fe12040088b21289651bc00686e102211176083834b08b915f628486870af9142e0088b2088bb154428485c50af90d2e0788487020e4cdc1a5850b0aee1f2c2e384b5031e1a84a2095770b664c4c7d6824f16662d64a138a208697142ca78847d097212dc1a595cd103a11721a5c10708fa15dca78834b09fa334c2e386a9096a06540c786a10952129c4158d25081e31dc57c8c2f19020d7c39147cb820e4cdc882850b99a612d425884b3194e12a42854487820e0b14917848721d2003423e83fb0aee4612243c107218a48bc47f800d058a16e4243917f0c2e1f2a3ffc4fd19a6103c2068d2a890f121c25a84b10966441465347cb87f6557c2aa47958d1a20aa27ec4fd1a11142e25a84b3160e31e404d89f689fb13f4285473789520fe2285ccdb07b60f4c66987cb19ce344c6698db30f2a1cdc691850b1a051f2e1ed83d307ba333465b8cc3078a1e5439b8cbf0a1708f415b929a89fb142c27e87cb07be33023e5c4fd020e338c0fe81f319f633b429191148a1713f42858d0f19c607d484a8cec8a173c1c27ed1bd020d128e76d91b6889753c4156c4b70d85041e7d78d09055a041caab8d26855b041c27e844b00620ab469384a31a4113f669382ad1a22041c685866f096a12c464f84191949112e68481071a4e555c2258011020e0ab469384fd1a56332c2858cdd19d200f43ff8d19010e242c0b881770d2e341442286710572040c5f9450b820e349c01d83d91a2a3b7c1ef8d2889fb339c1568d27007a128e2518d248897349c083850b19aa112c3e5803d19a1128e27e84a28f97349c27e850b055a335c66a84a388161f2c2514107820e34227e1c24701653ed60be8278820f3ed46938107198e00c47e38fc323664cbc68f4fc7998e00c469391b3294a347a7e1c2ad1a4e349466d8d17007611443ff41079f6a349c083844508a2347ca528cda820f0ab46928fb51a4e041c66d803b23661ffc68f8fbda65e345a083c03f02fa56c497d810719ce08bc14a8bcc9f6b142c66947ff87d644643ff450b8a163ebe1ed83dd1eff348c46d8cc68a17142c6844f679dba463a46dc20119cd152e25a8c768a17142c69384fd0a96236c1568d27096a12c4aab8d251a2e11d42078c7a91b7349c27e854b006e0ab425a84b111b61e246928d170f9a103c2518d2108ea31ea285cd27006e46cc68f42ad8dc6334c00482ad1a4e142c68484fd0a96345a285c50b00123d9c86e8d169ecf0f6c1e98d1307ba12d42598f67078a0f1c0288ccc9ecf1e4c3cc83f314b633ca783cd0f1982080467144078962101caa54edf91b63b6e39f83c491db1b644764ed78cc251da71dc0371c4313e49a14db3896a12ccaa343eb88020faa551caa31b6641a2707cedf20c92e8e25a8c46860f0c1c18f95c2860f0c1c53e4ba19a5e359c2078d72973f465c5968bd90ade2ff2195c32b04be3b4a5cecf23081e3cb25cad35d08692e3635c943f28ed2e16123946102fd2dd60dd94fc957b457c1384a35ab7638ea0fcc1f90d3d26ae37085f490a328d44d5885106322e124d5cba1170a214651a8851135607045ca8b9f1746443c3708b75157a2e3407a936915d212343538b9c973f2e7c5ca4dfd8782044ca834b9f935602f451a8b8d173e)) (q (ReplayFast.packedGroup 6 0x1ea2126c6cf0d9a2d02119c6cb10262132107c5ef078507de09c9284838f585cb06861883873afc7e882b105363c5a09ece4701e710a411f88b4818f2ab48ca40a19c26472a03dc1f71efa36a203ac269045a1b9a034c09b013a0b5a029c5a32296581a028c10b26e63ad2026c5f527e63ba2017c02f1b560f740349027201600bc6d5804d00a63c9c01e826f04a2095c7db88d100a200fc6a48e27202d0146034804d00a609bc12b8fb704a2409c8058f270a0200f471b8051198a083a034c053005e36ac03a900b009a3c9c280803d21ba0d54371826f202e3edc71b8251080633141194053805e36ac79383df0c4901460178dab07ba5042026c06900a2402c03d822f005e36ac0bc83df204e40bc02683b70a8e1e3487b86f500a63edc123927d1c6e3ff41b892fc80a7402c03d822f1c4e094455e404d80d2014480580a109f201ec1db878722661e143c7839f045e00bc6d58cfd202e15dc1ef83d91f6e409480a81c70a9255fc288859d0b361cb4125804d018e014c36c86dd0f72224462840c78aee00bc6d5800b002a005c02c944b149e2af2029d025005e44c40ed8f0d0b261ee45c8889104d23142026d0250742014c63f804d1f021b6478640a189f201ec1db8787226608bc68683a91f6e15dc80b407b807a3c9a034c02f1b560ecc0348009204d01a61d7802f1b561584200840b2822405c81180870e6e28ba028c02f07ba36aa017c2cf204a0144793806900ea01ec81394f3045e091c7db85490142402c83e802f018e4652017d00b1ffa3c9c01780511cfe43dc14a829f056e19cc7e98eb525ca408a063c051059e4094200840b202e408c043943f2b6e11ec75a8ed112ae40a2050c2cf07b6409203dc24d00a353cc00482cf204a0f6c8138f2700d2402ca08907d03e6004473f8e37005638843c391330f1a1bd43c2878f21ca0b3c81285231e4e13ec73e81c300ea33f429f83d7202a014403d80a10792131428c851511e215c436483eb0cd63ff2050c2950a46164c1078fb7273e237c91a407ba1d60e7c015854700f602841d4932d07de4bf41f886df018e163c869837101e604f424c92790fd90b3e29880691f75092e2ff86490b921b1c125939680070184001953081bf25c45478a691aaa2a02001c2e70236048c422800301be20642b985310a0e25146cd82cf17de29244de8beb278e2712422c00300c215cc29181ed05d64b22001c0612a62018414b8505000618cc8ca40038006072c08d884501be018462993a480070bac36185230396000c0d182e7108a574428280b701be15cc8ca8659059202d47fe48458ae653ca06fc57329e601842b280df035206740e58009049e314c7d04819852a01848f9825f102a148c0f682e70ae63f5a40ac5230396237c49b417fa27206fcabc913d02fd00ee01e8d78805b00ec01c802c8f071e0c95f83f9103a40240d647ff94ca29fc4748a788fd7299453f88bd14f11f369f2810b1d7d1e5636786cb1969001614a8005055d039e16982d101ce0b7c1494581aa2a0cca2a6d353112a0f82143cb1926e105e60bc8e2d001253ca0bcc00929e600240bc882b27fe1b542c0828714b61fac395854d04e64da40e08795094e0c943e683a68fd7002471e94f28f2b1e5401147d386fe0dec1be8c008f9b3dc40f6419f9e7a05240cf47cb949a15a452847c9817603448e291f6842f09cc10b8270849b0934a794355921a0d523d5c1bd25011ea60858ee88f370fec0d342db83ba206435582da806300dc018803d1a5d135e26b86ee8f330c5c62e47938c1a294a3c4c11727ad1c9e34186890d851c8e24f8a748ddf282c3778af915fe17844c3471da28e211a377cb0114162bfc3778aeb0632261c038898715fe1b444488af88ddf282c0e086ef1606443c57d891b158e0c4c38e8afd130e3a640388af9226a1bec37b870f0f4204a46fe936a8e3b07043778b0315f6282c08b910f158e0c4c48d89871d3201c409487110dfa44d457c46ef8dde1c7416b46ef8d9215ac3938723101e1fa4377472786de1c9a391c72315f6175c393cd3d158d1c8e956871f891a4da238ed15f130e0c941348a0b15b2217c55d46efa56a2be221ecd532306375217ac437087a3e4400b811b1af60bd2373c009049d039600480e48dcb589ca4940e58c3609cc8af80e50e56247c92b80228d5b1584ac343a5874a0622354d5770b6e4f4a142c28505a11a8612e83a68d0f1b3c5ba45c5965252ea2d9d1c5242915f66a08d2f047e34d2228ce8508a23d822a5c155035914ae36188891edd14265db8f5e89fb3aec79144f3805e529a261c0ab009512d637792fc89670114258c0e30566523a252c657068a096c36144a38bd2178c425901e8917170c4604487a15e093a240c3d908c111fe8c3912888d7096411242e985d214ac0f6845d802e3c7a226d0d1001e33aa21fc8d52bc1109e128813f1095089e12d822680030004356442580021ea2206c00116f5101e000848a87e7000492a43eb800243ba1e3c00125150f160008726876b0004373434b80022052125c0010fa5063e768871e82c3029c58f82b71141044696887c90e3a3b8a083caa31c1d001619f82a88007141478184ea800300041eb8003198e0f64000cd13031e00047bf400391b6348a000c001022200fc0c78005020e347c6918cdb19ce491416381ff19fd) (ReplayFast.packedGroup 6 0x166c2be801102fa05dc02280b126d212fc19983310d624d445c989228b3b01c4066459b82fa4b1a2c9c4cf01ae0e9a2bec0a902fa15c69b48272891f132424745619dea370a2abd1cb03d90086010824e8a5f19c41bc45199c4a0adc74843fb87c244041fd42a3854616ba28ac2431c8114462e182d08a0f097479888c486c30d8c1b082d689f30c6446e41f786ae07da252c6d709490ba635882e889e7068c2d344938c12190a1e4c6af07910e7e0d2839e811f155404744318c1e10c2019c933006511ae368879481130224235403d807a13ca1adc1a506b510ae0088bac850338d4140441f9d9a09ca20cc0111a71101e45d8f1a87770ebc1dd440595421b0a03cc23900f10ff647a923487d741d42ac43cb892e1a9a1e4c6b913fd0e862828ec6873f066c67041cd839a0ff20d5c01103550e3e2dd8ab086b7066c678434b9f520b4215ac069133e027c4c542339b062d420cbc569093605a691892248287510ca6386150c2222ba09bc25b0456194c36140f38dde0f2464a8c8a812f3bac039406f81562e4c0bb8d7c803301bc17b915f04e6006453f81430dde29948f787790fe61ddc897836b12da03cc03782f714f61b2415a85c7073e19e453c864d012e2972079c01914fe050c39186ee80df29d400c8a7f02861bbc0378a6523de1dfc390836b093e03cc53c87eb0ffe11240b440f3803229fc0a186ef093e01bc53291ef0eee44bc3bf87212a5a25b407995bd14ba025c13940f3803229fc0a186ef093e01bc53291ef0ef21fcc3bb912f06d60dec0cb896d0db229ec04c8a1f012e297432685f3071e03cc6aa8a7281e7171c364835a812f29ec2ee938501e501be0a186ef032e54b44b68a7b003229fc364886510d24da4539848d0b1e02f493f8a1f1a7a29141b8915f064a09a452a8a31220648cc910874f0ea644bc09b806f0ebe1e9488887e310f24dac04b83cb21a5065e0a186ef0032398c0cb8a7d02861bbc00c8a7f14f629cc4b6858f017a49fc50f956704d22954a878a30832f050c377801914ea29fc53e85cf093e29ec53291ef06d619f43bb838f0ffe15ac897864d143e29742ee9385041628c46c98a72828729d41f58a7b0286065c11941438286299400c8a7f10ce0bdca6995230dd20e844b686d90bca53649638e4b11a63af42468a791de239ec1cf4233803229fc53d83eb028629940df86c9069625b40dd83050476238c3bf877914fa1bfc3d287f30db208cc9638e4b148a123453c8a730bda213405e841f06a62dd41e08a5d012a49dc8df91b08697050c532834b037625b21a5c14314ca0dec53d801914fe1b2411d949311c629f43c085310db218ec72585fd14f2192c1a543eb828629941bd8a7b003229fc36485c70b9e29f436c896d037629cc2c783a1060a238c911877706b714c41ad840687430bdc15a4143803229fc53a81430bae173c522951b14f9050e5398019028628c41348a1f14f629fc364856b256a1f943f98a75092220c453c414392da02ec53d859104a2006453f86c914e60e844188a790c96457c17b832514aa440c0ee8753225e1d540a187a50fc617f453b95f522160f0429886a912910e8653d859104a21b7400c8a7f0d9229f429c84052a1e1f9c3f68a550ffa1e9449595f520320f04a8b928314ed08ce00c8a7f06ca1b649638e4b14ea123453c85d704650df60a3827d10410d6e2fe863a80ef0e84377401986b6171c53d801914fa14e403b94d314ca1b843778e790a5e1aac11d435b86b60df434b848d00ee0064a698a7b14ca1b44370841918861bbc53c8a5d002637ac1c8877701e21d94a2282d086b7006403b94d306660d6a1bec07714ca29ec00c94d30dc21bbc6f5877d0fd21ab453e435b8dc20a76377810b085503ce105915d146101de53d80770a7203ca03bc07701e7006453e407780ee13e41348a3122be0bdc07987e70ffa291453a85d50c4d03ce53d80e58d9a4c4203bc6e101ca457c1908a550dde066453c8a750276124c03b86ef2a5a29ec4b680e50c061b348af82f70dae171c31188030ff21c842418a3104d2287c059809902d60d6c0798a5d0cae3e4a03bca7b003229f40728697091a1b5c3488647268a29741be85390dc21bbc3668a7500ee29cc2c783ea80ef54b403b41978b1e29ca03bca7b0d56180c2028a550fda559c390916314890066370801914ba01dc08cc179188501de377952d12da17ac522810b15ba3afc1b68363143e29941348a310176006452e85eb148a1bbc0858add1d7e0d8c532836d143e09a451885e90bc629ec4338179033229e409d915f064a295474e84251ed2044c08c8ce514ed00660bc8507083229e4377952d003229144398196803329d4377829529721d6ca97810b1dd2295414e807700322992283c6ef0bd629140858add1d3d13e65228a1f0dc21bbc1b684f88a031b5c9a292410d2113e60ab83a182160e82262c0491f4510ee2138d7a88572b7475a44299b7e1bba201c57d0856090411e8dba87e315a43d643ef837606dc536408b8116057412743c9893e126464243c38aae156c76942b5a9a60ad437443b3816a00c6109824e805700c499e8d670056381a1d4c10b0dc256ea01cc4cf09b618245664035a8be00e479f4033806a381c0198e8087432b7475f439f837608ca1aaceb908750b3e9f680e88497092c396429b8d3a))) (q (q (ReplayFast.packedGroup 6 0x2746598d9d06de54243a486ff13f216745474101845e1b842c189f90d3602746598d9d020239241ae8c3b12b21e747b38a8f00e23502080c22f236a36744fc81011ae601c4547410183a608bc99a8d9d052a09bc34d815713f2252c4a7915f2ace2a3c2be8c1d00e255e46ac8d8f195a4a540ae82571bb237446c580db07d2077c080472b8216410475a4719951e0e361c68b0f13f20c640dd86e119661b2c1ca877f0dfe1c621c6c69b13f2026c1c6471993f21c64650472381361a6a38cc071037644d21c6c31913f206ec38c86fd0efa47bc1c687db19660d441b18cb118762fbc2f581188e3316744fc470d93f244d465044698e1a11a4ab382728e1b53b4371d56718c511a6234826918c511a60a18c3b151e0c644fc86e1161e08bc547829506a201c46d483dd08d110764ed869b18c614c462a858f017a1b8c3708aef013606cc06786f70f42107443783e318c23b6457446e3817a318c2c7869b18ce256c36494e321a63ec463087ed15de392c3d286af28fd1b7e9b08a228d9f093c13746ad8afa3fea355c57d02150136332804c8d4f0dc474146a582163a4a34dc0190d36312435289e88d3727a400c81b700e21a6ca738295190e320c63b858f226a1bec37f870f0fda1a9c64586e10dde0a740b78325022a303a353d36d21a62d2429882692b66214442f8c0e8d372f4c34d89e918920064352c0710372321c271877f0dfe44d463b469b9a7a320a33ed4b7047e379a33ccfe314110cfe1cb833e83c306f43d5857d03c11936192915e8c9302ac054884e88e704ec04d92cb26621c6434d87c108e5180618e8c548b0b27ec4b8831d13b51476005801503c62162144c4e1051208b21a0c55b0681129642393651b0911b66758d4c88a713ec6ae44499cbe3ff2166d31b051909b614a8b14829f14ec46f412d81c64a7203ec273025a34f403e8a2716be03dc0ab810b133a02cc3248df6825b289c5af814f16ca2da4300807d01ee055c0968b2d02160c5c2ea8ee908b252a42fa842303322d9a096ca2716be053c5b291fb1682180403e80f70362045c1368459025a108c3898b67100650545b5915f0e560662136c31f144d01f616b807d0dc22daa03ec2cd144e0b5c03e8b6904da2d04a8d8b2d16be03ec0a78b650bae1b6c725899d16ce06dc325842300e21ec2166c51d169d09b6a368a2703720b5c5a7814f16ca045c1668b6b0d9609b41ca877b0efe1de43da87750fe62d7c24d8adf01e255e45b3864b08461244229846c859b1b8416b426d8b8e289c0dc807d16d20b5c0a78b65022e1b2c1ca877b0efe1ef43ba826d16be123425485d715be2d9c59680f10892501444b8b3b166e0c8c166426d80fa2da496382d680fb053c5b28a2704da0b5c252807c8a3b126c5af44a58dba229a03ec2d710620b5c3708b6b16ce01f42e78b5e80fb0b5c03e86dd12562cdc3708b6b0d8e053c5b2908510061efc44b8b5e80fb1b845b586c7029e2d945138601165a01f440187bf0f122d7a20dc31f005d09b65a091fb16bd093625088ce829f289c0a7824d0dba20c45ab8b4f16ce0f94136860b07ee106c28e863b0d52432c1ec84a510ed14760a7824d0dba2d7c3708b6b04da546c59685d71062182c1fb8b67169e2d5c1f283d707be1aa42528dd288374a0c1eb95b284db09340a7883116ce1b745a78b5707ca26745af86e116d62da42e7826d166e185c49583f70bea420a136c5cf0d8e06dc038826586163d3a126cb410372053c3708b6b16be09341b28353165a2cec1328b69063a173c9938603166e09f48cf826d104909960a786e116d62d7c1268365165a0d4c59d94310d9606e430586d927d62d3c7258b3716ce4f4c18183c1072a1dfc3d28b57133a0f9420d424d829e1b845b586cb03720e4c3bd87790ffa1fcc126826516d21b647258b67109a171c2eb88ed165a0bdc1918b37022a486c252c0711339099618e8950849b053c3708b6b09362d3a0a7c2d7029e2dac1268b4104ca2cdc181880716bd09961328b69029e2dac16b824d168247bc3bc87f30eee1d943bf87211aca2d7c32693eb0f9909960a78b6b05ae09345a0943b16bd093616b814f16d6093459683710f9909368af814f16d60b5c1908327166e2da4a198b5e829f19e4596814f0b0a34f45a0414f96be2da433e82d7036203dc0a78b3706162ffc28e870b0e1a1c3c3ae871b0ef64e1c3ed827516822d3c6bb81dd163612944ce86a71675053e36a8b690cfa19e459682d70362053cab38b41049a3ab41c9877b0e1e1a920a7c65727a24f3ca6386c3029e0992352cb6905ae03dc35246a785ae04e4324948c8d4b215c4ce451d8616147233ec617166e182c5b4830b022a0b5c0d88b4f16be35dc07b920f0e1a1c4438d86fd133a01c432491f902cd19e616b80f5169e05e40cc8b57133a0f2c5b3467383c215f4940464d85ae2dac24f8b410d9635940da8b3b0c9a221c3d392c30cf203c495c8b2c8cd701c4aa0464980d202645a7464395863c22312cd9d0c4908ce95382328c4b2d7c311cd9d16c615a45a442cf859e0d521f8c1b301360fc230cd14510a1185672d8f8f020d184618d853904760e5435595608c1f06f40a487630afa06022ffc39902f517ce8b488e68b9347bc93991e88b7724e435287888b5f385471781f51c01169e4058331005d166eacc893e8afb) (ReplayFast.packedGroup 6 0xfa40bc8873173e3bb21f4c2a90dd60e860c480be873700f40ec436fa2be0c9c085857d064a123c4ae83df02f202941cd826f06de09441d08fad1fba0db650d836c87430f0c115439ba2be0c9c0858325091e15f44ae82690dce0f0c116946118050e3669f931686df00442f98bab11950d762be90ac8697096c44142f98f960062178c2f1158a280c1818ac085e30bc450482f914090bc618782fd15ad0bbe7ad83aa85b72e7470140a583a60f7c05285050b7d053e0858448827f392c08540a587be029409f917506b904fe052862d03a6507429d94230b72234c09f82710c5a074c31988290c5a18cc0e98c2129e6446c0cd926c827f18cc31681d3283a029429d94230b72234c2aa8ebd2b1a14142f58ef104fe0b14236813f151a446c137819b033a1b9c75188b72602202209fc0a504e103ce1d58012814b0f6c28281d3014a03cc213825f107503ce05282ef03a618b428e94f304d208bc319850504a204fc29d82db05e23b440688889029e0a5432484af0c2a004c0798f3685df0bbc05242f1a5aa2382177c1d329e60bbc00485b91d7a093a177c1d329e6002431682ef04be226412740a584a204fc0e980a522d23b44130825f06960bc413494f285e3294c17840a587be074c31994f306ba097c44c95311e06005c14988150dce0294164436d9ada377c6ca8d3a86bb228c178434b84a204fc2f284f11d7a19fa178c1d3005d0b9e3ea903885b7178c213884083a700440e986370a0a0f6ca0c959905ce0b6c0bc93691cb6514421442e78a0a18dc8ca941900220b9c9b483330662107c16181a90b350b9e28286372b32506400882db896e0e847c24231845e4be20efc011008e22020e9c6370a0a14fc37091ca82ab08c475f402d805a3a02041c41109ad000e281869703a6134c370800302aa0b2c98d82d305ce020c0aa80030dc247cc0058f0482ab000c16d80030a061a5c0e986e127260b442b982710107095c1278045097238ca001c503015a506c0e984d305e2000c04182708007134c0e985030a46017434b800305223dd400b85652706093a001c1d309a6140ca0d80ad05e21b847058257049e000c98095308107140c34b84b90ae6140c12b824f09a6074ca0d80ad05e2148c02e86e103be020c0d6941b02aa19542c042f18a461b84134892123e645d478c801700c20e5c93d42db84d2095619091748007134c26881cb05e2000c4698f6c83bf140c007801d002e1594057824e83a7140c621416f94d2297c1a88a0e82b70b44073827f0106152a097c321069503468b4916c817f0e2c534806b017e034409789fd036e01c434d8831194a25f4657412f81a20e2c534806b0d9204bc134825510a2164434d85690b4a1fb43f186ff225e056c05d8bfa82b7273490189f4825f04bc03586c901a202fc34d862302b620c45a98b5d02d7223c3f692b482b71a6c1c58a69036e0274494951b10622f7c64f836f2a121d2c44e412f81a2546c03589bd133615ac1b7810182f2412a068cd3d017e0e2c534806b01a21bcc08086c9025e2c1434d858f017a3aba097c06b071629a405f80d102021b2437980f500d62f7c34d8ccf0b1e1a4a080cb1301ea2fca068d15f021602fc1c58a6900d60bdc0688ebf022a04045898bf313fa1dcc09482690e16214489785910a25040675f8115020204a4385912f0eba0b6c42882690e061a9c1b782d6820326241b889bc81a30c9456d8c1f0d4e2eba05fc1c1071629a436d806b0dc2443c085869b01a20bdc0bc8325020204bc3ee826910a233240b78ebf02d602fc56d809b139902fe08a885f131206c40ad8425017e27d20b7c6f310be4f820b5cebf02d626244de89cd06ae07744e98ded048e3a720b5c1b70176033c37b912f22ba082c34c8db710be2b6c6028357175d04be322899b0dbe2aac59a80cd022a54f2080c0d102f21a6c37081c1221e042c1c58a690db601ac11795c50ada02cc6fd826f0de601c46a083df121a12fc7d695130a023da477f40d183820e6a035c1df00d604bc5f789f901a22c3c0d98a8f29ce1cac0388325183a04540b787110dfa1c32035c101025e01ac0bc8198820304bc5f781d319620c540ef816b0dae03445878cad027627e40d98a8f20821cac0388179065e04043e683571876195c9a2826924ae122c428838101760f1c08b8cab2bce4aac3b586c2820304bc08041d381a22c3c656813b03be04bc5f789f903662a3c82094e70e5601c41928c1d022a0dfc1e380bb10a209a43e6836d00f905ae0688b0f025e2fbc65983710f9a2a3a097ca8f01a22c3c4fc8723071a318c1ae812f196227e40b5826910a202ec0ee890082d7034458781d3196601f41b9838d18c60d740978cb113f206cc9b4848d22ce444437c87610e364e1cade816b04ea30ec09a9563095d0d7660e8a8f071a1b8a0e9c12f151e0e3463181d3183a0454658831f13f201c40688b0f03661a6c914960683a70c84234412f951e0e3469e8c62820301f40688b0f17de0db408590411d7d01ae068806b0bea042c8208ee881a32a3c0e989f9036e04045af915f04d201c417b88510176034437d870f026204bc08a9567183904be4fc81b70dba01c40808b5f04d2214405d80d10df61c3c8af82f7037e04bc8f880f1195655e4af382cf08c5077e38c8c6283a70e3463141018dc204045f789f90d36)) (q (ReplayFast.packedGroup 6 0x1a6c5f6829790f60ab210dd5450d860e1410d8580816f02fc2f586e10cae195405b8acb137a2ef45e4806b0da20a5c3bf87210f760d4409c92cb0d3507de467869a816f02dc3b287770cae02fc2f586e10a361c2c035873723bd02de2f480b70ca6195432b86830c8e02fc2f586e10da6042c38587371d7e1d240fb833904ea1d2c25f819d2c461a4a3a5d43714ad1c2e085870a8e93297c07a8ae28e6f0d341b18ae283ef07dc9438b0c892f0d341b1830f140d0a5e5658297177906d624b81b4855b06cc156472d81562aba395c17910e50ba635e82e88e33091c9d643b3876621aa2a8c5510f0519e6340924a86170c2c6e744e582c62c220e7c1cf0cf1101e272840689ef13dc6f2470d8fb2275a32fc56914d908de11b8ebe8b2f108c4ee42fda8d21a9211bce531be608dc16b42b5952200ba04cc2b50dde2d4404c89f0844b3dcc49a830f05fa2722008c597002104de09b82248ac7182c2b145b5884e09c2266c6d30d290eb682f83ac81cf039c0d6428d8b6a197c9db428b8516133414646218c423ad2041d4d301051b5e00c8071132d14a62b4889d0a274564ac344a39e8a12ba23fcdad11aa0f820f3c32104d2079a221d4a10885083e37086630dc202cc117820f0bce05e40cc843526021b5497b82c3052a074c89e83e11b5a22542948683048e18541d6420f8dc200f633183450daa4c0416381d3041e1a0c1d3847f007732ec7a3402d807600f4016420f868a179c0bc86d501663f0c107869509b24da416185eb0a2609c21a2c4a3068a1b8497d85b9051e02cc12385dd2bde44121a2c657068a4a5c7e144a389461b5c138470ba6e62e0c75f46d78dae128c37092fb235640340e983970cc62414664832f017e4bdc21e8ae92bdd10f621e95f30e0708040f98d448947128c194826911e51bae14f8ea4894723cc37092fb235609a4091832d2bbe4d6c25146e3a0d63efc7a18d871d95165606a909e802300442ca45138022144a25bc011096d07be00881ee841f004410740d18022034236fc0111cdd1b6e008894c8a57004429544a38022128a35dc01118a5110e00884428d5300447c64693802245ba33fc0111245117e008845e80cf004403346798022569a31bc011109118d60088de28c670044698462d80223d42315c011217d188e00891688c03004448345f38022234a2e4c011118516fe008888a8b3700444444151802205422c0c01110c115ee008885c8ac7004431540b7802202da2aac0111069009e008802685f32dbc18782f884f7011413d4003814a000a281cca30c022a021c6cd5b014a0e346d885031ae90e367c3838c877b0ef4476454b8f8a04f229fcee10e4e11dc257453582f2098c367452d84ae098c2bc8271138a0e5c36d832505433cf4293808c84c7095c2bc827106420e5c1cc82630a4e0a8223fc47f03ce1a0c77b442b8a1e10aa289c33306621aec73742b39d9221420c0c18303024e741598ef2877b029449741b5836a21c42e4836b08120ef224fc49f27e108fe11f823d1cad13fe116801d0f223112151cb1d05a508e611c82a28497158c12544f380e20062275c57d1215137e2be827881a73cc4069422984ae15e411444db9eda294c8b6954488a70b1c35643b1a33a19e217ac67107610ab604d8bda854313cc04681ac852f06d4452420f911a493436a820f0d2d070e4ae8bc282db070c0b68eb5056e0a8478a41ef8c5e18d428687271e0656ec3a284ea83d713fc22941cb803a0034527821504e5005e0e5850508a23a54156820128c607ac00b81ef22ea095c81041ef9dee005e0c4811109b6005c172928303de097c14b82f508f23cc41cb8270802f136c0c491752a62097c00b81ef2bce3de20f5d0cb08a20ab4100946303d63bdc26dc63907320cca0f5c52d00ba07ac03287472196062408886c307923bdc1cb833307ae515a156d4671b85072e1ec85051d2a0f7c0bc850f039507be0c481111e1e1b0c23b8e0c839701643a381cb031204440bc8ec1055a4b4c8c4825709b6383423a84770bfe07ba156c1112506137c156450588a214140f98dc303ea0f7ca31450588a207d40f9946307be519a228c4511e85140e0f88d8c816b02d475f450185be5552278c69b003203dc37744d78af6528a269d45518e913462b48018896f18e431883c31ea1123eaf28bf10d350fb611783ec88fb14d47774473803203d4377446d8c161aa2234d4d90c1a029496444639bf21172202d4f108fa0fe440e95cd035a005400e840488bb03548434241a8d620fc120814c889315a40b442c58dc20b142fa44258afa457a13dcf050215037606e827a88230f942394229810a08a21f4c4fb03b109ae16e845d268d08a612393ad04d608a41cc86c2831b0b741cb839903190dbe1888a8885f31e645b7414184260502066d15f082205e4212824f082205e4193826907b602941b78873064a14c404a83e90892033451f8a4d145a294417c8b2e8893271c4e189b5134626ec22481dd0e9a470a066c327064a0bdc0db8071019a1bec37f873b0fda081c2318449176a48845be446396f207745d844498d92434c885858f16e510961ed80a5082200441e188d306de11240bc8873084911261348410884b0c9c192839708922e142124449822202fa212c0bf031212bc3759565085a017a208c0bf07b602941b78325064e) (q (ReplayFast.packedGroup 6 0x461c36f83f90aa20034175806321a246241f04131816e495c5d987270d121a0c8c384b902620bac9dc455fa75601f2256c4ad0abe1602256c1790a1e1b5434886e10cc64ddc25686d502f21a4432880ad27a652ca2c0c1790dc2198c6f3941b0daa1b840cc8c0925f63cac329875121c6035434d403f807e198c0ba8d508abf3ed42be817927321a5a145c2dd0515153e32f8a708a4f4eec2b49609153d136e14f8ff083c700540f1822c88df11bc6f344cd83e61ca2237c67108cf3c244a0864288b308744cd444d905e38247cf44339c0a46a2200ce1d1c46100470d439f85a258341cf44239e9a04ba1dacf1f06423c4201dc03b04cd07de2be90cf03ed03562e280d5040207d46c084011afd0e4e6da820120910e166fb89031dcd0e06781957086df08fc70342f985f22dbc1b78a6686c309cc9c28270869308bc1394339849e0334139430f8d9a14e418f88570e221c4c3f488030e490bc62f08c0c851b14e436693d4844b2d146da41b184023e620cdc19b18fa30349108b8a833749d489a85b3171d04c69b3957303590446368885a816b02dc3204051803202d44eb8c47017a01c40db805124b2312a05ac2f70dd211a4a69405180a2275c00c81b725060f043868c4724ea313a028cc0713ae006438686e9036e045409887110dfa44d4623403981fa00e443e819b02164dcc0d881790db20a5c02881111dd211041ed85d70842252431d864115ee29c463485fd05ee1162028c0b52b761d142d48e5b0a1a365c14683468073042c9b981b10db20d24187833929b2014407c86410072376c11282f10c0e02dc04d95cb095e02d46fb930125f636b42df95aa86730c3c1a4810b26e606c436c829705ee0ce425780b50cc20d843a2862f1dc20e041c2844d21a21434908800d1eb90e160bc8df502f636b400a944a87031d1498092f70cc636b21b0c63b1dd217f42eb89e515ee29c4634809b08b210846fb81890866484219cc30f016e4302189c79325910c3e29d853d091a042c9b981b1052e0ce4253859b061e01440e98ed31dd21acc2eb89e515ee19ac538430f8a364ce4189896b1412299c1878a6c8693042c9b981b1069214f429d83390c161b64253859b0d861acc75f434982161b644aa8949016e56ec25786d90c1602dc05a86ed02f20ca494191052a521c1c6fa876b270a02ca19cc0fd095d06c6377829713ae006462380bd03610c3e04d829a852f290c5e38bcb136e17844e28297136e2f2c5e38a43017a2fec37f87ed0b1e1b242d2856917890c2e05e8862853702f467a429781fa2f3a147c995043b258410e899f01ee0a3c190899100fa14e4185428f92c208744cf80f702ae042c4c785d50536074c03e85391dc908764b08157064e042c4c786a701fa26820fbc5c10cfd04ee03889b881fb02dc0bc872b0ba502de05280fd26d207dc07e80b70bc617a437086d3043a1adc32b86810caa0a3c1e990af21a2110c006813a851f39ac30a8012843b153c07e84cc84372b74377413b84e6251c33c40fd81fa178c2f4821b084e04ec1ef94cd1f1504ee2f185e90436109c07e813b03a609c4ad98527296d04ee0528dda81fb17a42f1821b027603f42f586e10216109c13880b701f6178c2f484270bd60c4c75a8325072e0a3c82f41b197f6489c43f41358b2e277a07ec13b0dc203f44af835712d225bc2f586e10de6042c25380191286157c4ba40fd827617ac370810b0bd2086c05b84a7003204d41b180fd01360a5c066915f1bee00f410e41358bc617a4213848d016e17ac3708a01141a284c9fc920507ca281c3d194eb09161f0c1058e9d22e204d42378423220a284209dc5e30bd2086c21385eb0dc204ec5018a2d148e2594253801914960ab48e292048277178c2f4821b084e17ac370813b13022adc56481b7094e1bbc56783e51bc21f2209dc5eb0dc2042c10d80b701ee04ec4dd84a7137220742af89c0827706c405b80f70bc617a410d8427091a17ac253830f01760ce45f18bd10276026c8fe8166867317ac2f485e30436109c05b80f7094e0c3c19c80bb07021af4341848d0b8e0d245eb8bfb027606c407b86fb0dee1ef43da87a10f820ed422a936b0b76044c21083c108ce2f521a4c3cb055a1bdc37c912f0e3645740b3820b026a04e41a48bbe86732f945ec83cb17ed0c3e5bb8b7307962dc214bca6712d600641e58a6a851f1a64147939b27da199a10ed0af2602198c726421b8d063b848af85eb0d061b4c7688ee109b600ba0fbc5eb1d4d053e1ab8c270796308a05bc2970bd602fc05b81f70a9e17a436986c30b02182c3048ed11dc2551419c86e104361f4434d814f215e02cc980821d28ea1e5c883414f8d4a400c71883dd0136053c507421b8e6e086c1b04297816e1b4c0fb8ee12a8a02fc2f586e105f601420fbc179016e1b4ca62830f052e02fc2f185e9084e01ac42881f713b631540d980bb070a033c45886f7027204ec3d08c2518c2476c253883c870b02fc0fb89db0e460c3a0fbc2970bd61b840fb810b0de63afa0fbc30f052e01ac8f081f70efd0c3e14b80bf00d61b844c48aef160a1f5c0dd86d107264e543bf87a523b6102434d429780d60ce405f86e1052e26245778b050d3627541878a0e852f02fc035817906720d8c62a89db03321a6c14b8c60867317ac3708acb137a05e45ef806b0332) (ReplayFast.packedGroup 6 0x2d40178083006e457c06482c881bf085c36f40c98dc200f42788063016e1a3401b84a7091a09f406485030b0a01ac052906f0b2a05bc61e861f1566309444d8c6081931b8401e868d00c6129ca7d84f12be602940ff8594816b457c01e84a7005e55bc05b880a810700f475f8eb500c602dc3468083016a4bdc1c240b5816e3ad401e8ebf0106018c34680919dce2cac7654083806e457c37086ef00a2004c1b394db02862cfa01bc0b501be00dc2e380b701923afa01bc0f5016a037c75a8083007a00dc1ed81790daa062431f87af021e37d4048410f807a05e425386e125f6457c621843720620bfa07ac0df010602d401e803707b605e425384b90daa1b8435b86bd031e06247c8818b1e5623b4ae692fb1bea0fe206fc083007a00dc1ed84a70daa074c0c480df0d7a579c7c840df807a129c01b808303a605e436a83db0d2219441eb8e0c810700f401b83db02f2129c36a86e101ea074c06f9345021e506c2258082821f074c05640df81ea03f419940b5816a037c07ac0f522be0ad401792c90c1a0bea07ac0a5006d037e01b83db01be02940c440df806e02d401780df22be0c4c7b640df816e4b9a05ac6e1208200f410d803707b614c40bc84a709721b5417b81d3016a037c776856d0d3a09a4167818881bf1bcc82080df017e12742f080f517bd02d601b81d305ee0f5c37086f3208200f410d83db0a62129c25c86d50a364dcc47189d50b12164430c80b503122f7c54080f581ea2c1205ac5c31f22062c795832d0182003c2b14091a2be249201bc03d094e12343708037016a457c17e80910b8e032403b8ebf093a4dcc017810f20c6104417c40c98dc2457c17e803d094e03244e2849d1d6a249483182f906c60f2c63640c98dc2457c17e803d094e032475a892520c60be41e5810f052e0c5c535410f86220c7452540c98dc2457c28d904129064dca048c03d006e02d4370915f05fa05e4253848d1886044404880c90aa24dcc24b802e8193271424e944d029e2bd2048cebf1d42127201bc0c900321a6c37086ef012203f40b08037021e3a246444037845e00f40bc80bb0d361b8410d84a709721b54332833304d20b3cac08ecb1bee3b5401b85472981058637081608193024407e81790dc202ec0648161a602198c256893b068a36b2064c1791bea117482085390939024604880fd02f21b8419980bb019209a40b0824f070a082c82086f3093a186429c8f0082c300f41ee84b90dc242bc2c988f8819305e405983852082127434e8539027902461ee86e1043631ba041c6910c8e506c035869b01224bec78882a9010502ee01e8063176602b422540919bea2fc40358691115a191c15d8083959626f45f6830b17bd00f6064857101061b5434a809101fa10a434b86510bee143414386e1039e198c0168199249a3e3c980809509da24ec0e982f7045e199401e8161163e228405389c503b2410437986190e661b3405d876f16ea0de40b191291add00f607e80c924921b5404881cf0852066437092fb12321a5c01e828705ee171c377869b2a5a13c400c807706ae0c3c98c936f0d9a3242048c0c90d2e03f436a86950ca210a42fb850d050e492404185710dc219e41278091053910a614380c90d2e073c36a86952492020c2b886e1041e19e4127800d0122434414ec0ed08510a1e0e780c90d2e07961638ea6839f457c13880838ae20a1c04180c9801215c2041c0c90daa1b8434b86950ca60a742f786df0106110c97d82790592468c0f281ce8887020c127857081071a5c14e85ef0daa1a5432892490192457c2b880fd0dc2057412380a504ae110c1e980ed01061a6c00994d30d1e2322041c0ed01050a7627e815d0d2e03f436a86950ca217dc28680c922be15c4370824701da534c14e44fd8d2e03f436a86950ca217dc286924d0192457c2b886e1049e3e3c7b68fab053903260bc86970ae203f413480c9049e083c19940c98ae209a436a81790d2e493407e825706660b0c25f80c9066112769ba89c4892f418ca12849706a22902187cc8f191a0c3c4f5448983521402087c0190dae2c8c5a8810f00f90d5e4e2835718690fe637083f882231a6c08880188323006407b86cd293e0c3c4e541118dde03dc02880130322325c4f88c410221094eab3915f04d21b3c0a9c4ff04d20cc2058c0b1185631c44f18c5102a62bd41f88c7504a62cf4143c0090331094e0a98af518a231940588c2b18e2278c1f88c75094e094c75f80f714dd094e57a8c5118ca12744f1809b0f22448c722415393c629bc0db8c710dc2134c63a84a918a2319424d815317120a1c129817904990a1e63a8c5118e2278c5a1809d05363172129c149095206fc0c1957917262e342bd841e849b17d49f990a482a719dc04a925e816331c41268c7518a2054c33089e301622e242c880bb11de1f8c897923b04a509360a984890aee45c2058cc510cc2278c6388c7509a64e145a18583013a093425491ed09fa021c05880452af109365a18c7118ea1b244f18af5050e128412687ed102249bc9b644fd895239b424d8c6485b70ebc16d84fd081656dc7944581a22e38ea2a8c6211dc90fe680c829c87870f0cacc42eb92f615ac4bb4131818609c2031c68d1766018c253815d2b9a099c36784a72279018e25c84a7016e04c43468bb30e4e4d048ca86890d06))))) (q (q (q (ReplayFast.packedGroup 6 0x1dac130843d0b6e5252041c00f017e0c9419381790382004c01f83dd121a46345f383d901061bbc41891b1274a3d14531817f1a0e541c78983a12b7601d48b58fad0759020e0ab84af00ee005c1ac93db2ac9018e4a48dac801f0c9400780cd26d200fc03183e121960c9c35580bf087a0c9c0099369001e1aac0668063007e0f8403395bb03821b7404188312bde0b3c1349334810718bc059853f04d21daa033c0bf03821b74a6a894927c6062421f84791f21018e00780cd26d200fc19281c10dba011c97b85bd29aa018c0ba86bf074d003e03383dd001d019e9b4832700ce2f9c0074067a6d2070436e80e7080a11d41d08f59121a003e0e086dd097e0c9c0bc800f0c5e019c4ae91bd05dd019e0078013064e1d14add81c10dba12fc06680bf064a05e404181ef1836572c2cc825f0a4a417c033408380261d140e086dd097e24c423181950879019e5cf8de6801f070406680bf064a0c9ca6a894927c6515c2c5860700ce003c1f091430749019e0e086dd097e05e4987895d021605cc14c88311e4a0d1c062826904b23eb41fe8144801f0c9c066936929aa162ca2b93e307a60f740e086dd0026020c0028281055206940d4805d001e007407784a307f6019a041c0cd29aa0f74193864d0c3605e41d383ed0a5a15e4127825106d9018e98092fb024a23e202fd567060e1a6c00c801300be020c4f98c990d9a018a041c6c700c61ee44e589ed13de189c83687fb03ba1fcc4d38269092215ac4cb4063836e01c413282f11825017e34d80190026326c60a89f1192e324c08a81b700e21b2402f8491046609a49108b9080bf00644f881b7223e203201ec69b1b7a06dc038803d0b9e305464b885f172100f664d8c99051a305a01bc269037e00dc02481c2806f257498782690dba12a47da8179049e057434d81bf00320b3c062848f0ac205347ce813b05720a7c7f882df186100d613781c10dba00d496081731ece00dc0668e35064e2524a6a843f28ae4f8c98786bf07c20a647928049177202247d685d8806f211c79c403582160c9c8c7879104de070436e8013097e00d412c8bab098a12bc34d8de90456156c361803708f20e3a01bc2410dae158201acfad1e71004e37086d5007a12342538013006e05e47da80831d4e046407e86910ca6194401a811104a63ce201ac6e1002605e404186d5007a017c34886510ca6018c05684a7006a03f475382c102320a543c88fb5006e02d4129813705ae116404d8158816b020c01e801300c605e437084b91f6a09cc138824f04b213141d540838026079402f406382f2004c01e84a70daa1b8405687911edd017e00986e11d4e017c8de82a280bf05e4009803d1d4e1b84a7980bb0daa129c01a915f231e3ed402f8c4301e6123a02fc6830a9a037c127403782f2004c01b81e51cf900de01e8013045e56c47d686d50dc2310c0568791026d00d68c992d90ca21a42009c6e1007a00dc04180b50026129c245805f066a0b0c10781d300c605e414a8231006a165428484f503b21cbc3ab80c901d23fbc06e908e81d3368c20480dd20f503263828e4280bf083c0e9806302f20a54332869b046200d402f83dd021d017e27795f32b02076439891330aea151c2424013810600dc01e80b5041e02dc2e38179094e1b8402f80c90026211c34d86ef00fa2d445a68b39168e1b342c7858d16963e240c8401381921a6c37086ef00be02d401b80b70b8e05e414a823100fa2d44a1780132ace0642064c037010602d401e820f00c605e41d5805f010600dc01e80b5041e074c03180b702f2123437083dd0a12032411882d70fe208042ca40c982f23afc06480e90402399a074c2f700d2191411e8099132601f416b86cd07220a3a064cd2d1a9e10246ac405f806e020c05a803d041e018c0bc824f04c6017c34d80c901cf05e41d5405f806e02d4041803d041e05e403180e70756020c01b803d016a083c073803303a605e4277824f045e018c14a84a709721b8433280e908ae53ecac095f307d21cc489985750a82151c07a956704d2017a07ac013207903a60418037007a02d410780e70066074c0bc84ef049e08bc2f385ef016e171c17b8295094e1994074960d121a2a9439385fd01ea5604af983e90e6244cc2ba84c10a82150c2a286371822323c1bf86cd0a72103207ad18d2bdd03a601e80e7006e02d4041820f02f2093c25384b90daa03d4af780e904b20b3a07ac20f02f2093c13181d30879039e01b80b50106083c0bc824f04c603260e983dd074d02d601b808302f200f425384b90daa1b8405a82d118861a44a0d86530ca2032407a824f29a24324073410f89e231ba07ac08302f21b5401e84b9006e02d462186910ca20f6c1ee8273025e1a8413740c9a5f623e416f8f1e816b05e401b803d094e12e436a86e1016a1a6c0649567268a0b44348941b2346156497d95cd07550326370803d094e020c05a803702f2310c13986d50d221944329941b05a203f428d806b05ee12e4064824f012a4bec78f815b095a02e4298841d0da2243c5ba89f48193054ca6890c905be06b205ac037007a129c05a4083806e020c16940b58a220622041c03722be00f425384b90daa1b8434686830bde179c04190d125ee0f4c164800b0b8653cc127821704e2534476193b708be06b42a98d32810702dc8af802f1016) (ReplayFast.packedGroup 6 0x257c8f2896e810700640308975009a257c0da896a80db004c4bd82eb12ee1b24026895f06e601844ba84992512203c3f480672b0e25e2030c083002625ec026895f00321284030896105d60dcc03689768107004c4bd804d12be006403080b312c20bac2c1809f12e225dc03389790b9e39d405285391ce101864bb801312f601844b1804d12be020c01180bb12d60dac05640bb92ee019c4bc956701ca139c4b34083809a257c009897b06e225dc0308963010625ac056c4d12415020e4bb806712f2039429c85d1062a4e82030c061002625ea036c96b0a3605a2030c977003215a4026895f12e225bc2c7938512d20d7c3148061101e25e43f485390b3d0186026895f06be25c44bb806712d6146c0cb404d809a019c00980610bea25c4011897b12f217444bb882b003215a424d90a5095225d4419896e809b004c026897a80c3018400c8977002625ec2b4804d12ee546cab3826912f2259c4b185390b22120c3f1859e80c300644bb89610ada004c4bd82732a36559c8af897912ce0bdc30182bf0b9e25c2026c977003215a4080896b06a625a41b4896106ca008c3328977003215a4026896300c200640a3926d12ee55cc4b784ab1dae25d2030c9770cca0d94011836912c20d4c4b4804d12c6164400c8569037e0dec36492a100c202ac05485c90aaa25cc3e789670c0a25d432583f280c306fc1a98969254225dc2c8836912c200642b4836500460dec364925f12ea192c0308121023e25cc05d896680c306fc8d886a904321b9a026c1bf028e2084947837d04260a0c35c804d2542099c03093b90d76479c127404d81861aec4df402380da0a5c03380230a3e2922011c06d052e019c4e2804d0026020c056802315aa2f745f480b9855a1bfc3f691c6804702b4041806d052e019c00985f500462712056c06d052e02b4418915f00ce0cbc1348083138a013405c85e1124e4fdc5f040b980da0a5c418808300ce27140098a5127ea00645238833149502b6041806d052e019c4e2801310562e7c0568a5127ea0064523849b106609342548a4a815b004c0368297173e20ac04180670bea271402685e12146173c5f4408380da0a5c03389c50106293402681b700262ff49f986c70bea02b4254817921462e7c134915f01920cbc9fb807121f62fd2056c08300da0a5c36e92c0810701b414b80670026020a036c06d0172138c056406d8efe1bfc026806d0026034456a8bdd055a2fa2068c77d0fd202e403680d10dde0e2456440d18172013433680ad00da13c427c40b9815a01b4026801317fa2b441b580b90efe1c845ec809b093e01aa05cc01317fa01b4568836b0d9653fc02640ad80262944526806d009a280c336801880db004c0368a5101e62fa2036c06d009a06ec0568be517a2065c5ef40ad815a271402681bb01d2163c11d40ad8d9601b402692c7091a02b405e80e7009a06ec1c5816901de15a4a9140ad809a06ec5f2844917a101b60df838b009a004c0368be517d2291c368836906a62c945dd8bd1028e15a407a86d9015a03445b992930426208435c832924c202e436240f5809a2f940dd838b138a0be4372406d802601b452880f397ba004c5fe804d156627544e282f7060611a45da406d871609cc1b486cb009a02f41c5801300da1b14459406d8d96013405e81bf00da1b6406882f701de039a068c14724da034494993a3253e124c2cc95450afe4fb41f540ef809a1b2c4ea84f3112101b6365804d017a055c0dd837b138a03a42c780ef060a27546aa88910d0e488c3bf88d711b2006429b853300da1e9412584b523d503be02689c503760e2ca12892527ea0a6c419809524be292a074c6cb009a02f4073c6c5149901360268067052e25944e183190372004c4e389b911ca26ea026c0e70e3e0a5c0268297256627144e1853901ce004c4e380e90cde474a073c0f301ce27144e185390026271c82480a501de008c4de40f3938a270c29c80e7138a26e44e18013138e15a48af82f70b461f9c3f287fd0fe62b4c25d85cf137903be4e18013138e20c44e085291371039e4e18013138e0a5c073898f0ad60da40b4804d83720132074c2971386004c4e386c90c21039e4e18013138e00244de85f527e6428c2b489b8803745b4052801a81bf180c184853922a10326526861b2a65020e0858082818b103c7c140bf87be04f205dc60507e502b6128806704e101360dd89648047042c30d804d004615a427840238046186c9f990a28047186c0114083a08201345fe4067a2be003e0079368806f3e4436082ce801f003c19283270dba004c0418067027e042c0668077017600dc8de93a9015900de033832702161aac041800f02f200dc01a40ad92ba1aac0bc83a9146a01d41138fad015902ee0b980cd064e1aac00c832502f20d0c10583470d72515c0f783e1078202d413483ed015902d605a89e71be2269a05ac1b700e2066a056c0190dae2d1c4cb94e100f901de86293e30531019e0078325064e004c03384af00ee0d64ab285dd0aee0432033c0cd2af2020c0078019017e0c9c0bc801300ce02b4a6a89490c0e10d4ac5818709ba2f7409d8c4c815b033419395bb03de1d142cc808984be0e9a033c0cd2af2020c05f8325064e070436e801307c2432c03395bb0e8a022451a8f03028e256423f9097104a24540c5843c8113)) (q (ReplayFast.packedGroup 6 0x5f400f80a5002f005c041401f80d6276c6338c55017629a200ac01310561b64006860b07ee00541de817b003e009e1ed83aa803f182c36c83f7002620ac4a4846307a611b200ac00d0db2004c415827304e20ef40bd801f002a009c97d809307ae541c0ce84af097d024e0bd8013105625241f08de72bde563a013c1bf258e02a405585c902ea158c7d2850707ae379a00ac3bd003e05ec138860b001a1b641fb8273002a06fc96380a9015617240ba85631f4a141c1eb80d4803f011c0894015802620ac30586d9001a12bc30a400d8196004c08a80270c1620ac04980f9129205ec00685ed0072042c092400d8196004c08a80270126252430580f90db2005400692e9085a10ec2fc8f530a7e0c8c32e887d033a1192006c013022a032c013801f001a182c04980f912923d640bd882b1bce36642af895b01aa09c401c87690bca093c21386130399024e0658013022a009c30586d90a7a14ec2cd86c307ae55dc21685b480c714f42f984272439009e28d80b1026e44142108063063e009a031c1270099009e0318073022203dc013407398e627942f08c5e80c72614579839d15d9009e24d85cf0f66115429c87b713c22bcc380871500e2026c48b401f802a032c08a801f016204dc882842f004e185c2c38123017a01cc0a880131056018c19983d7074e09c412e825f04ae23340d680932b7204642ca92f31fd641ba049c093097a3cba031cfbb005e02941ea831f29ae149c776401f8196044c009882b002a01cc08a860b0b0e0ef408e8027017a0f3428d83d700c6007c1d583f50c0200e4092d37312b611f200fc3d70782004c415809504e2049401c8323162e1794865801e824b01ac4ed923918a9044e1ed90d1129102f600a8073022a146c0658013250604ac09b80b10db2541c089819d077a12fc17b81252aee1234415842d08ee3d1c09d8d990abe256c8c587d3027a15a44f08af318b630a4572807101ee02f409c91b8827b279457b8c5f185a01c407b80bd02720f1a09dcde704e2088c2f94125824a29b209bc61b0b4d04ae013842f0c650056065800b002a0f3c2b192830b4d049e5368a090172299a08bc9e50172317a065c1150026045c4f08a6d15e631cc038809b094201ac07b80cb06c22b9208bc1150a36004c092812713ca2bdc6348071022e581c37d86f70dfa1bfc38787a10fda04dc4ad811701ee04aa09bc01313ca09cc1388c5f017a4ad48ed86a307c60f1409c8c2d028210e49084127824a045428d827304e2049c4ec8985094215a4364858f0b4a1f943f9867b270a273a093c5690d9201c4093954315d9049e04d83f105364e146114125822a146c009804d14e2282404d829b14cd04861e891a509b2449c06a41199b960b4a08ac1bf095221f405884a9002620ac08c841b022904662548149037e55e42be8182822b29a4538854f0936426a088c06b13b6178462a410f8c960c2a04fc09f071104364a3827082030e6419f40fb9622283c4c4806b124e2c2a073c179047e039c1218f4881eb0b2c7eb8022810f00a44ac400f801e021c79940e984ba5552073c36f1c7d021e117825704dd003e73e822f04e6003c190832701ce004c48e8556801f08bc73e8273010e003c1974087845e039c73e845304de097401180e9045205e40aa808705c602cc0308dcd01f60ffc34d40f385863622077c2c902da008a074d2f701cf08bc139826f019200a4072c25f04ba034e0418399072e00160028423004503461688022810f08bc0bc855d04e609bc12f825d01a60e647d68087016624743a3803b01a23dba069c22f04e6157411781791f5a2344abe80c91b1e0554093806081a311ec30740c9884a50f204ec5cf04c900a60148147016500a6a7980b3013a008c014857d037a019c19780c31972417a061c25904dd0276014826f04b200a41378221037a034c0f08dcd05da15f40098179266a346c04e956505a2074caf7843d0c4a379a05dc1b70535027699a8321123a049468d8719073209bc08982f702f2025413a88ab06960b0c28585fd08b6143c87981890c4a14c403585a30fce1fb43af86ff05b216744e640298afa07840de806702f20cd41c58825253e461435c826f013a0c840a582c30052099c79883c9017500a66c2829504a2055c13b91270052011c79c8d0120421b8c837837519ee1dc205dcdcd04ce4ba4699409d8afa019c01180ad1319020e15782d3004501b645d802280c30064026806100fa02740098583153a15bc0368a15016648f2036c06100da2a6c03e8013153a15bc026809d010620c454a84950c9609142e784bb10221e7c2098a86810701840368a9b00fa004c54e856f009a0fbc53688fd06d21de43f993c900d5018603085690ada004c51540618026160c026806100d202cc734406184e6020c030801310622a64026834f151502b600985f480c320c404180610ada02b424a864b048a173c28984ba815b020c36680610ada2a1495a87e70fca091429c87fd0fe6126c2e793c9097655a4569408380c209cc041806d10622a5c54486c90ada05aa04fc88f0fd9020e0338013153d01860308a2900db019c1394061802628ac2b495870fca1fcc13986c910621c7c512864b0cea173c511404d802625ec041804d12be01b44b0806106e2008c13480bb12c50186009897b003225dc0308975009a) (ReplayFast.packedGroup 6 0x3be2a58f8301be07d470f40bf811a0a540bc803f002e2f34007872903ea02fa06fd3bd1f050236011808d01be0f749a48da681bf0f749a480a5011a008c06f802f03fe3ada06fc0a5011a008c8c685190746037c15b81ae81bf1bac75f408d804607440ea81d7231a243401f80df05560adc14f802f02f617fc1cb934909ba029404680ef070e12244898e052356025c37385dd1ede0ebc0bc8df51e71025e19e833b0d8606b412d9449012d03be7468ea8811b17fc1d78179231a243476080590e8e0e8c3618def1d5638ec6d1878700f23a6c12b808d23a222e48fa917d0865037e9a4802302f200fc06f83df01de00bc0ff82b1164d03be06f83af004605e48c6890d007e17fc85a8ebf17e20a9407783871eb503be715840f1fc1037e011803f1d7e0ac4017817b08e62564011918d131a008c067d1ab20bd02ee2fc83270be102c61ee8e90807f02c401785ff0cc600fc96040b9a59a41c2058c3df03e207fc9ac8fa680230bdc0068271083e0c6c18c83010d7a004428e8a5880bf019c377883100bd02ae134801c81170c84011404b809618aa00ec27100ce022c00e8ba5147601c40db801317521b2405885692a862e62045c01d04e2019c4d8404d864e008a00ec0b1003a01340388a33003a02ec026807104e202e41a78a01106228da026c179003a02ec3668539009a0c7c00989b30ad2022c2d087e70ffa545c06f89ad134a4a0c1eb909e8117163c4d4401d803a008c04589af147206dc5cb91350df61c3c159408b803a008c04585d10026186c0bc85f5016202762b490a28117004c045401d80260074045cba7136628f42f08b9a803b09c48af8321011602740558a39009a280400e80b0815709c48af83210116027417b8013019e21442e7813301ee03ba04ec0130a7228e45d38abf01562dfa045c27122be0c8400980cf011614e44d78a39174e2dfc42881b70139022e138915f01620bdc00980cf01f221442e7808b0c4e28e4400856922e503e600980cf011628f2067c6cd0d8e2e9a045c27122be0c84009808b1366033c5c0408b84e209bc058915f063e21442e781330c4e03c4402873d040e022c1ed80a50a09022e36e883102f207046ee84bf0706165401f808a81df2ae44bf80cf836e4f52065c6731dba46c205ece871d2e07cc6ab40bb935e01c451c40b1934e2e3c138801900ce2e442f08b8a815750cc428409f813e02ac12394f2815702040bc809f2b3253cc05582570aca0434a3081bd1e6102ae1ef907c813f026c0bc8081128a0294a79824f02fa05c40bb92c101ea1ac43578181253e0b3204dc023010224dc91a4081814a14f40bc80cd04e2027c00d90e701021b6436d8f530136002c619409398722b82040c0cd014a439c04080cd04e2024c36c8e170135027e052809f019a09c405280930156439c2bd841f013502ae04980cd04e209cc12e806f01370f7c04d409fa46a008a04dd4f302f2251c83e4093814a020a042ca6f142e2a7c3b38a608103072c13840739f0635d46978d731ad619c422285de80a711bca5b401f803e020a028c00d15ca3fac9f78ae6809326840388a2a80730ccc139810d1726372a01bc00d061a008c1a48a1d101600dc0818105007205c405481770d76155409881ac80730d2450e800910160bdc01c90c304e2251c17986b1258100e6006830d004600dc1a48a1d101609c4082810304ee3e742aa82150dcd00de01c800d061a008c1a48a1d0012535c370803705ee0b4ca6980ef25ee10e4ac083190a4d00e61a48a1d001a0c34011880b04e20bdc013940900121b8404189472aba22a201bc2f706922874405911d04fe4f040bc92832b1a0f3c35d8946804f046c08f86bb2749000e0019194803f53d4077401d8ad2014a00ac2732ba609c2006c051003a00540068013003e278462d8c6b07de29b49dd8071005e0cc419983e518e6278413991350f921bdc5c387c106fa207c614401f802a0034009801f004e01cc53840278026003400a801f0ad2561c3f6802713b2223c4ef40278026003400a801f004e2a9c53540278026003400a801f0ad2561c3f287f3069e192c24a84bb0b9e315200fcc7509a631b462e86c902d5007600a800d0026173400e8037003e31d463689e3021e317200fc539022e15a4ac387ed0fca1c8437f87750f3e1fcc9c6801f013602e40d98053019e105462c80710326192c23881670ace03fa00fc9d90c3a277a00ec9e115e631cc62d8c6b0c3a1f1c37e82ac802b007400f92f7004e00749809357002a009c00e801f0072171c980838d08d243c201cd301002620ac33181d307c252cc0908de6803f0054013801d001a4bec01c8013095e10dc7b2801e80734c0436c87690102021413883db28ae19049f1803a806f2bcc57b8aed013e2bc200ec013001a009c2e680150db220ac257801f007200dc00e84411eca463c496804925c21e448df884f1cc235ba00ec437172a3e4400e938101d900de25785cd0b8e53ec01b809301363992049c9e113ca04d42b49092806f2bcc57b8aed10662bc200fc9db15de026c00f4027802620ac13986d9001a06fc9638405004e00dc138809307ba0eaa049c947074d00de00681bf0db2005400992c7080a009c01b8273012a05f405480ab02ea0bb400f80931d8a09c41d384cf0a0d024ea59843c804f20ac1ed8027012a))) (q (q (ReplayFast.packedGroup 6 0xa7c6a3403b800e0ae426d4035831a09740794007800e16e401a803a800f00d4003812d000e0f6c01a802309ba03da01dc0072b9602dc9274035800e00d497b803b006a001c03a82c1018209bc01480e507b601da060c00707b600ec03a8015010b09a403dc18d074d01d601a8083000e0054a7983db0966356a01dc07505860b0401a827304e2001c1ed80771b96515c01d9293272642ba01dc2c307b6515c138825d04be09cc12386d9260200ea03bc015074d01d601a800704e64bdc00a800707b6356c02384b10105012e02180e8806b0a5400383db002a012c1378273071653cc0bc82c105860e5c1cc90ab03d602c407b81d90e661dbc02b826304be0974002833523624d142ee837506ee12bc01a405783d6005485580b100e9012e14a800707b60054117804b071609a40bc805705820b0c29a90ab03d601d60ec80f7017a014c45f873302be586202bc04b04d22af2025c015000e0f6c0bc810d074d01262358394806b059427286711dd100c618c831b0109001e00380230062029403b8049128a00d412b80c70106027c13694f301c21b9a01ac031009225140038023014a01dc025805701c613242fd933f05be1774011804b00ae3ac40bc833306ba09a403a92a1253e03046778bf9006901d6011810b00ad0126003803100ee033403a8049006203341398077000e00244a3825d014a020c071806f215901d60038031019a09cc0048023014a012c02b84c9269e0ce202bc01509ba3afc15e893c8097005403d82b90719012614586230655001e01880a500ee005403a81790582001c117800f06921c5c1908397073208d44a2825904b60d6c1a5812f035a087c014804a800f00c405280750582005c14a807701da03e407f8263232a4e4c19a8bcd002a05e4680839b0e5e439439a8251066209a49a2802900fa021c02b82d700920b9c2b48e5901be19c40038ee881ff0a5401880a500ea0b0400b8bcd01da00540bc8d0107361ccc3f0872f21ca01dc128808d1b92028460584c70b5a03fc139810325e20cd4109820d082d040e00a8dc103e63e5207fc031014a005414a80750582005c5e68dc9011a05e4680839b0e661f840508c0b0b5a19c4076876f00ee0e2c13480b906ee055c19a80b325e2191472740f9802a00c4052807502f2340414a82c107361ccc3f0801700ee186c31c853b179a03e412f8ed30c4609aa07cc015011a37242ed80a081db00c40528075052a0b0400b82dd179a0054012407580ee53cc01880a505a603b4040809f128a0b34109807481db01dc00a94f304d200c405282d304fa020404f80ed000641f2076c00d002a03a40fe802e81d336d4274802e806300c4058c179001e005433e403180ee005405f80ed004600c41398397073203dc05880e9218a0a6412f874281d3008c15b84dd01d202f2058c0ed004603dc15b82b9017e00c4139839702f201dc128801505ba02c46f380ef017a119c41386ad245e152445f83350b020832018c0ed017e01dc134803081ef00541c94031804605e403b801506520b74a5b82b70e8602f4071922f06ba00c205ec015017903b605f82c10586005c00a8295179a03bc8a083e081cf084c54940bf802a3eea058c259197101de0588abd02f2039c071807709920d74367407781622af40738271031a0e640118077017e03b4162962a81df03bc0f981b081df00546e240ed802a1d0a03bd5b300ed039e55e8271031a09bc11780b10046005407380a509ba369c75f89571279039e55e8271031a02c40118015017e0adc05ec0bd0402135205fc015296d02e600a8dc9011a14bc05040b1957a0a5416182c104de08bc138818d002a005c5e68024814300546e381f31f35023600a883880eb09ec37340698102251202bcd371b8e39746c84055889a1002020c5cb2bb21aa2013c02707cd00fe4a38e8e806709c44a38272802b0f74019912d00aa015c0209095011a0a540bc918d121a00fc00a83df0a963e0c5e681f902f617fc1cb82c71aa23e8c6a581491eca03b49c08f2a802b00cc84a80b100d200cc84a8179002a0f7c05c40698066425401f83df1ca9005601f80e70066010484a808d052a463489f87330ede0054138838b07be1a7c1638e730ce2444c1bc401580ea00cc8968055212a096c034800d02f60054017869f0102027c31e8351076101a601f80e700ea096c0468295227e1ccc3b78033225a016c84a8179071609a41ef869f0bfe585c163842b1ce619c41bc89a102ae01a479c4075811a0a5401f86e704de09443fb8fbe8067023414a8179231a00fc01980bf00ea0b4c1688d0102f617fcb068397071602840078ec104c614d4aba8f4d076a1b9c12887330e62215419a807d0ede0b5c17380df06ee19c42b48e5900f23f1206fce3f0fee3ee2050c0bf014202c61ef80b0814300fc0bc808d052a02fc03a80a105a605ec1c583df1a02039caba87330ede41cc82d852f017102862988f9680eb02fc01f808d052a05e448680a501423a4434f905b1caa02e42a5817b2c2e0b0c89f838b0e661dbc1bc83750cca0cd47bb80a51caa3a449758fc1264601d411540a1814a02fc833800f017e023401f81ff005e05ecb0b83970e82098c373807d0a72016400780a124ba2d8411b40bf811a0a540bc803f017e0294077800f01be07fc01796170e82098c05086e71551) (ReplayFast.packedGroup 6 0x28c1d3800b0046093c2be800f125a079a007c0070016008c127857d012a0b1c16082f704e2003c07e9457102e3cd4029800c801f002c011824f008a15f416080b70356010400980508017008c05180070046011c1908399072e09a41c5800b0586003c2778041049e08bc107805702ae20940cf94bb1bce209c0fd83370a9201541ba876d0ede43943ef807f0de235a40ca8d6e80af001c0058023049e083c02382c3001e13bc020802d26024bec0f394bb1bce209c0fd833700aa015c06a8d6904220eda02bcde70fde571cb09864f1add015600394bb005a57cc1dc87850eae037435a40538086260c77e8ae480a3001c0218feb1ae1011e00380230016003c02080471ada001c1388b1706460b0c127820f04a200b4117805101520f8486594bb1d66209c7138f591ad101461279301008643c432d4047800e008c00582c3001e09c41288041045e0cc416a80471ae635846a18d5f01b20cdc2a4820d0eb20722023c2c3049e083c11780470e5a02a4003827104a200b40df805129763acc4138e2702fe35a2028c33104e2097405b96231189011e003800d0b8e146c02180e12aca1fbc06380a6801f002c28684868017002c011808505a1002e00582710a1e011c0078022808f515c36c89490c6a3d8c1f04041800e3cd2005c023001600ee0038d6c80170b44005825100f609c200ac5b109c601aa005c007003a09a412780471e6a0b44009800b001e1b64a2b863b253e0ba41d3400f82320e9a005c0af00864f648c594570661001e0bc800f0016001c05280f4801f02fc005c00b04e6001c00a800f064e1964066802301ee01d401d91bd074e0054012d0cb07c1003e139826f000e0054007802507b6074cacc80df0716001c01182d10192030c02881c51f5a001c01182d101920e2c0618051038a436440e88310081014600a81a703e60152020c2d70716008c00382d10192030c0308015011a08743c880710f350096007826f000e005407b80b11bce01f427d8025052a01d401d829f0d5a46f42d78da300a10096058800f008200940564041804609cc1cb800700820324059891d03be0b42020c015001e379c13980b101ee0e5c1c5826f04a222fc89f87f70e66209c3b78041237a02f428a815f23620de4429866526450106139800f0716014c02b400f84e60e641cb826f002a097412f800f019202cc48e802900ea001401181df064243c2007c26f04be0974007827307320e5c003801500820f6c0e98573035a01dc14a803b044a0cbc36b82e5011e1a2a03bc273072e09bc12e8573035a074c1cc800700460c84168953100ee05cc96040778046001ca584041801e01f4137825f04ba09cc1cc8397002a03dc020829503ae00ec14f8b31065e0b9417181ad011e118c028cb510a7201e2020c26f04be09741398399072e0054011832121960f84011804100260e02020c00705a213148df84cf01ae3e749604025802a379c0778f83179a035420584eb1ade02f499784470e0621d46eb400b8016008c0038041004a0144050807703a60b442be80c481430c8c0038015219602842be82d103a60f82050c015260243c2028c0250016008c003805100ee074c26f82d0811b001c00a8bcd011a367c0508dc911f6105a028c025048e002c011800700a215f441282d1041e02e4134839707320c840cf40b9802a0104005802500a2008c054872d04e202dc198825d2c4606fc4624051804a002c01180072602079c02881d301710146020800b0046009407b80c5041e171c12382f7000e003428d80e126460144ab28e19018e041a028c00d0a36014402440e188d64f7430893e6818b008c00380b984f20b42012c0410016008c1178015049e4cf413180250c36274410a825b015a074c06280b91f0618e4318853d0a7614ac1d540b9800e00546cf80a105ea3722012c023049e098c11780ad03a6005499e8d0103b21ccc3b78007004a09a498680b907563e0a012c023045e093c13180ad128a074c00a933d1a02076439a878b000e0b4419893e922fe0094a5f8bcd1c76578a062c015299502b600a8de7117e03140774041801602b40118041000e15f497b82d0816f404c1384041808e008c003930125ee010416840939306355404940ad849e00541ed80230147098c1d3400b800e005414a80750d56093c05181d3078600ec11281f3054e095c2b285230ae6043402e91750016078c1cb92a11d9d028e14a80750d56093c0ea822f000e03dc01d829f016e09a41cb8399261a02b43178659054246f400a84630032001c6f388bf01de38ec3c686f50216055c05192fd00e2368205bc07501ee00ec8de82950d56093c006827106660d341b28947042602dc61b80ef002a379c20788be80eb001c421807503a6080475440c3802a4cf406184cd0805030e68080151f060764050808d01ca372439986710ede0de41bb8157066a556a03cc015267a001c7f38da51c5e3fcc1db81f30f0e3dec03c82571f65014e13983db01ee02c41cb838b04de094400a8de7117e014c3fb913f104e1ccc061876f01c21312074c25504e103960038015082e02846cf808d0472372205cc2630142023400a80ef03a63724338894507860a54117838b064202e41bb8157066a054a070c15706f1037e01d822503e60a9a063c013095d0306128930c80eb001c00a8db5056e)) (q (ReplayFast.packedGroup 6 0x21b416a83b90f0a30fc03586850e72016c027851711c5005607882f7011a029c02084310b62005440d877b0e1e04a4011401d8022208c00583db002e15f40108097011e002408689090662023406485551c71002e0088017001618c400e801f004e011406f930a804f007400881d300161cac411800901ae010200fc01d002e00240678032803b00440e9800b0e56003400b82f70a6202a400e8247119601040498ae4803b002c00881d30e56208c1ed8009045e093c0568055078612dc2f985ab0082010c06a807300f5002e4848011128a208c00b81d305ee0f6c29880a9003e0cc49f4800b001a45fc05f80fb00d600746f5401f8022003417b853103b6000c28d80491bfe01d200bc01103a6263400881d307b6005c0068823003e130c37082f70a62034401a853d00d61a14a49877b0e76021403a81db01ce009a01ac01103a6007c1ed8017001a208c00486e105ee14c401c8331001601ac34294930ef61cec0428027808216c4038802393fa0d4c4e9401f8022074c4c6800d003e004428d81d307b6005c07e800905ee14c4062806b29261dec39d80850082010c311836101a63b4c8c5938100c5007e00883db03a6003417b8531002e146c19880b900d6524c00ec77b0e760214020852100e205ba008c01122be0024002401b811201fc02884f7008100460048005005e00940048005003a006c320802f01fa00344118011049246341238055012a00fc00f802709d1006e00e800901fa001400688231ab603946dc809901ba006c0378045009602ec05e8108803700240028db91046003400e80fd003602d4011836506c623ac0588a188047002400280831046356c06e8db9001a007407e80a31222432c03280d90166012a00ec009003a0014012802e803b00d401140118022008a005c01d0016008a074c25101d2008a073c01d01ce008a072cab50039017e02f802280c7018c00e409b852a026a01fc03f0039009e0138022807b094401e4007800e0b6a070c1530045037e14a81f681bb251c00e40d98c92008a06bc01d052a0eca06ac0071741034e1428022819f0a5435540cb84a22e12064c6a90045031e41b8022818b09444e88022818737a401140bf800e053205ec14b004502ee14a8f1c81734f6401140b790aa008a05ac00712a502ce449802281634a4c00e40af852a4cfa056c25b003902a61608022814f0c8c01140a38bda008a050c0071e45026612e801c812f085400e409584ae0072047c2590039023608280228113001c7a44087800e3c82042c007041101fe0038f4080f7001c6b34079800e3cb203bc0071e1501d6003820480b7001c77c4059800e35ca02bc0071ed50156109801c80a7001c7ab4051800e3d2a023c0071e7500d6002800d04e200d401780370762004412b82131d1e0d4431e4011a31a09c437394b526b24d5c1308010806b001401a8037005d00d60028271156a003402383b110160c6418d80350405011e002802e806b0d4481a94c714c10096186800c800b001414a8025269200d40238397231a014402982ed028e033a029c29512b2033a028c005004a0a549a4898c806b0094331804707320e5c0028295004a4d240288053006a0a549a4905e80a746344868399072e0a541548281070e0cbc16f809705223c4412d828880a3001c14a8fad049e1a74742404782f6009201ad18d09124f6c1708097235500960238025000a0a5401a8067135500d60238005074e0a5401a8fdc801f001c0074047874e0094028857d008d014601983a6804b0e9c0028295021600140128047800a0a543fa905e806b063412e825f020100961cb898d20be16e401a400f8a0a4e3a005c27d0426101c0d18820800b002c139800f000a463c76e9368800b002c00791b5001609cc0128087001e008c1c183dd231a0e641cb826f137e113c0a480471f5a096c42983411e9a001426c86c32bde12040e3404780460c9c003817f1eaa3ce2012c0230016003c1398327121a4a3438e800700fa0b5c0d0853901322d447088013254d003e011800b04e60c84012800f008e0e9c137857b04e60c848df84cf03da4ee46a59368808f09cc0078397074e09bc12e84c4801f09cc190800f004b00941d3400f84e60c84028800f1a36083c1df888505a1003e13983270642003c1d38273010e0e64137825d04be011a028c273064e0c84007808707320e5c13789bf030a113c82a814900a63d3406980512bde1c9c46383a680a7022413740518732011e7a680d30a1a02ea007c0071e6a02cc00383ed00fa0b5c0d085391452267c0388d4302be34ba005c0230016003c023839907ba014426b8053058e44b402d841880a7014437080230016003c0238269072e198c011960d2c2e0f7402986ce80a3008c005804704d20e5c8c6890d073201441c18055048e032c116945323a2136427086c3038e015c8968efb00b605241aa846080af008c486822d28a6585c2279323073d015612782ed02ea4da2028c0230016003c0238269072e463402882472546008cb06961707ba014e02982c30082001c00e930d1eaa1bbc0d08e7703ba305429c8c1280a7001c011960d07ba0b4422880eb00820f74003820b09de463448685771c523d546d786ef0032115c82d8e77016a132c39f83ba80a3002c331824e808f05ec005400f80b2079c0bd400b8046) (q (ReplayFast.packedGroup 4 0x4405280030016026c0084003801e002c008809f000603d407180ab010256640048007281e093a003d07d0a4615940f4806d03c5000e00883df0006001c00a400380060044052800b010200bc006803710160ec418c882d0636031c8c04003802a0044052800b010200242918003001a208c02e80f501ba09d4037802f1016031c018401580220294007c00b0105001e0058011014a03d41ed8009045e00340128069104601e404380a1015e0d946b1800700aa43dc2a48076801700441ef800b0022033400780150022074c00480cf049e13247ee4015801e137c005800f0152022c00880ab07b60024127801502ae1b8406083ab003200f402f40158012002c127808b001e00444a295990156074c1ed80e1268a030c25791931cb63d949d9400f801e00440e9898c801f00441ed800b015603a40e9800f01a2022c4a29599072e002400a8157019602dc5e0869b224e00b4680809100361c2406d8052802b0054123801107b6002c05580e903a6003c068808b128a566400492fb052623dc9a28e190d3612bc08340158012002c127801107b602ac07481d3001e1a6c2bb83aa801700441ef801107b600240e980171a020bdc2988823001a002c370857d0042043401584c9015a01541e18097003a18c431c85f30c5a02fc00a930b044a) (ReplayFast.packedGroup 3 0x17000205e40048017004200040bc8005019a000a000c017000200640098067004205e400280a507be002c00a800f000e174404e400b803e01c401d4001804205e40028001002e05e402680170006002600e88468007566400d4001802e00840bc8005014a14c4026808b0032004c1ef801f0006000400a80110bc20022000c0190ad2011c2d1805700b21fa43348071001e0034005858f000100868af80168007000c79c401f8006018200ec0030051006e00184a48033000c03e4017800609ca00ac003134100460018b6c801f000c4cf400d80062642005c003133100260018b5a800f265c001c01107be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31754 : (runProg 6 (evenMask 217) (s31754,get4 s31754 0) p31754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h44 h76 h82 h84 h88 h94 h100 h102 h104 h106 h108 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u100 Z2061 100) 104) 112)
  have u120 := (R u112 (R u104 (R u100 Z2073 100) 104) 112)
  have u72 := (R u112 (R u104 (R u100 Z2074 100) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s31754 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3862,(R Z7640 u94 94),(R u1 Z3 1)⟩,⟨(R u20 Z986 20),(R Z4906 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1930,Z5587,Z1930,Z1930⟩,⟨(R u63 Z3024 63),(R Z6904 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4134,(R (R Z7810 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z1265,(R (R (R Z5029 u76 76) u103 103) u106 106),Z1265,Z1265⟩,⟨Z2339,(R (R Z5795 u102 102) u103 103),Z2339,Z2339⟩,⟨Z3208,(R Z7043 u82 82),Z3208,Z3208⟩⟩,⟨⟨Z484,(R Z4482 u103 103),Z484,Z484⟩,⟨(R u20 Z1399 20),(R Z5163 u102 102),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2551 49),(R (R (R Z6514 u44 44) u94 94) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3399,(R (R (R Z7183 u44 44) u82 82) u108 108),Z3399,Z3399⟩⟩,⟨⟨(R Z720 u94 94),(R Z4754 u72 72),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5442,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2802 u102 102) u120 120),Z6771,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,⟨Z3619,(R (R Z7338 u44 44) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3886,Z7677,(R u65 Z30 65)⟩,⟨Z1064,(R (R Z4944 u76 76) u103 103),Z1064,Z1064⟩,⟨Z2083,(R Z5654 u102 102),Z2083,Z2083⟩,⟨Z3086,Z6929,Z3086,Z3086⟩⟩,⟨⟨Z270,Z4188,(R (R Z7847 u44 44) u108 108),Z270⟩,⟨Z1294,Z5073,Z1294,Z1294⟩,⟨Z2368,(R (R (R Z5820 u103 103) u106 106) u120 120),Z2368,Z2368⟩,⟨(R u63 Z3235 63),Z7095,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4542 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1421,Z5329,Z1421,Z1421⟩,⟨(R u113 Z2623 113),(R (R Z6675 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3456,(R (R Z7227 u82 82) u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z745 79),(R Z4798 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5492 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2881 u24 24),Z6810,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3680,(R (R Z7383 u44 44) u108 108),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4022 u72 72) u106 106),(R Z7710 u94 94),(R u65 Z63 65)⟩,⟨Z1095,(R Z4967 u76 76),Z1095,Z1095⟩,⟨Z2142,Z5700,Z2142,Z2142⟩,⟨(R Z3121 u108 108),(R Z6984 u94 94),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z340 79),Z4322,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1317,Z5102,Z1317,Z1317⟩,⟨(R u49 Z2510 49),Z5991,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),(R Z7125 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z643,(R (R Z4638 u103 103) u120 120),Z643,Z643⟩,⟨Z1493,(R Z5370 u120 120),Z1493,Z1493⟩,⟨Z2700,Z6729,Z2700,Z2700⟩,⟨Z3521,(R Z7251 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4821 u72 72),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1765,Z5530,Z1765,Z1765⟩,⟨(R u113 Z2956 113),Z6842,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3733,Z7450,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4074 u76 76),Z7756,(R u65 Z128 65)⟩,⟨(R u88 Z1165 88),(R Z5000 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z5733 u106 106),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u127 Z3166 127),Z7015,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4400,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1371,(R Z5130 u103 103),Z1371,Z1371⟩,⟨(R u113 Z2534 113),(R Z6194 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,Z7162,Z3318,Z3318⟩⟩,⟨⟨Z689,(R (R Z4735 u72 72) u76 76),Z689,Z689⟩,⟨Z1511,(R Z5401 u106 106),Z1511,Z1511⟩,⟨Z2753,(R Z6751 u82 82),Z2753,Z2753⟩,⟨Z3578,(R (R (R Z7286 u44 44) u82 82) u108 108),Z3578,Z3578⟩⟩,⟨⟨Z943,(R (R Z4856 u72 72) u120 120),Z943,Z943⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5560 u103 103),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2991,(R (R Z6877 u44 44) u108 108),Z2991,Z2991⟩,⟨Z3823,(R Z7586 u94 94),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,Z7646,(R u1 Z18 1)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z4910 u76 76),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1934,(R Z5601 u106 106),Z1934,Z1934⟩,⟨(R u127 Z3049 127),(R Z6909 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4142,Z7817,(R u65 Z232 65)⟩,⟨Z1274,(R (R Z5034 u76 76) u103 103),Z1274,Z1274⟩,⟨(R Z2345 u111 111),(R (R Z5800 u102 102) u106 106),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3215,(R Z7051 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4502 u120 120),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u20 Z1403 20),(R Z5171 u103 103),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2572 113),(R (R Z6551 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3420,(R Z7187 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4761 u72 72) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5462,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2806,Z6776,Z2806,Z2806⟩,⟨Z3637,(R Z7343 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z35,(R Z3980 u72 72),(R (R Z7681 u44 44) u108 108),Z35⟩,⟨Z1072,(R Z4950 u76 76),Z1072,Z1072⟩,⟨Z2107,(R Z5660 u120 120),Z2107,Z2107⟩,⟨(R Z3096 u44 44),(R (R Z6941 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z281,Z4266,Z281,Z281⟩,⟨Z1298,(R Z5080 u103 103),Z1298,Z1298⟩,⟨(R u112 Z2378 112),(R Z5827 u103 103),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3239 63),Z7104,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z586,(R (R Z4590 u102 102) u103 103),Z586,Z586⟩,⟨(R (R Z1441 u76 76) u84 84),Z5334,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2634 113),Z6691,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3464,(R Z7234 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4805 u72 72) u103 103),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5508,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6818 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3697,(R (R Z7390 u44 44) u108 108),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4042 u72 72),(R (R (R Z7724 u44 44) u94 94) u108 108),(R u65 Z70 65)⟩,⟨(R u88 Z1106 88),(R (R Z4972 u76 76) u106 106),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2146,(R (R Z5718 u102 102) u106 106),Z2146,Z2146⟩,⟨(R u63 Z3125 63),(R Z6990 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4358 u120 120),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5107 u103 103),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u49 Z2521 49),Z6013,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3266 63),Z7131,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4654 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1497 u94 94),(R (R Z5383 u102 102) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2707 49),Z6736,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3533,(R Z7255 u82 82),Z3533,Z3533⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4827 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1788 u36 36),(R Z5535 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2966,Z6847,Z2966,Z2966⟩,⟨Z3739,(R (R Z7480 u44 44) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4087 u76 76) u102 102),(R (R Z7761 u44 44) u108 108),Z141⟩,⟨(R u88 Z1210 88),(R (R Z5005 u76 76) u106 106),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2295,Z5742,Z2295,Z2295⟩,⟨Z3184,(R (R Z7029 u44 44) u108 108),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z447 65),Z4418,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,Z5137,Z1382,Z1382⟩,⟨(R u113 Z2538 113),(R Z6219 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3322,(R (R Z7166 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨Z694,(R (R Z4739 u72 72) u76 76),Z694,Z694⟩,⟨Z1515,(R Z5415 u120 120),Z1515,Z1515⟩,⟨Z2767,(R Z6756 u82 82),Z2767,Z2767⟩,⟨Z3593,(R Z7291 u82 82),Z3593,Z3593⟩⟩,⟨⟨(R Z965 u84 84),(R (R (R Z4869 u72 72) u102 102) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1880,(R Z5565 u103 103),Z1880,Z1880⟩,⟨Z3002,Z6882,Z3002,Z3002⟩,⟨Z3829,Z7596,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,Z7650,(R u65 Z22 65)⟩,⟨Z1048,(R Z4915 u76 76),Z1048,Z1048⟩,⟨Z1944,(R Z5619 u102 102),Z1944,Z1944⟩,⟨(R u127 Z3057 127),(R Z6915 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4158 u103 103),(R (R Z7836 u44 44) u108 108),(R u65 Z239 65)⟩,⟨Z1286,(R (R Z5040 u76 76) u106 106),Z1286,Z1286⟩,⟨Z2354,(R (R Z5808 u102 102) u120 120),Z2354,Z2354⟩,⟨(R Z3225 u94 94),Z7058,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4517 u102 102),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1407,(R Z5176 u106 106),Z1407,Z1407⟩,⟨(R u49 Z2597 49),Z6563,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3436,(R Z7198 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z731 15),(R Z4786 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1629,(R Z5479 u102 102),Z1629,Z1629⟩,⟨(R u63 Z2815 63),Z6783,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3644,(R Z7352 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3998 u72 72),(R Z7689 u94 94),(R u1 Z39 1)⟩,⟨Z1081,(R (R Z4957 u76 76) u102 102),Z1081,Z1081⟩,⟨Z2125,(R (R Z5673 u102 102) u106 106),Z2125,Z2125⟩,⟨Z3106,(R Z6971 u94 94),Z3106,Z3106⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4288 u106 106),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1302,(R Z5085 u120 120),Z1302,Z1302⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5850 u106 106) u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),Z7108,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4602 u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5339,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2647,Z6715,Z2647,Z2647⟩,⟨Z3491,(R (R Z7238 u82 82) u94 94),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z759 15),(R Z4811 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1729,(R Z5518 u120 120),Z1729,Z1729⟩,⟨(R u49 Z2932 49),Z6828,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3707,Z7396,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4052 u76 76),(R Z7730 u94 94),(R u1 Z92 1)⟩,⟨Z1129,(R Z4978 u76 76),Z1129,Z1129⟩,⟨Z2156,(R Z5723 u102 102),Z2156,Z2156⟩,⟨(R u127 Z3151 127),(R (R Z6996 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4372,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5112 u120 120),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u113 Z2526 113),(R Z6035 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),Z7135,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4670 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1503,(R Z5388 u102 102),Z1503,Z1503⟩,⟨(R u113 Z2732 113),Z6742,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3540,(R Z7268 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z4840 u72 72) u102 102),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1817 u103 103),(R (R Z5551 u102 102) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2978,Z6861,Z2978,Z2978⟩,⟨Z3763,(R Z7567 u94 94),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4112 u76 76) u120 120),Z7766,(R u20 Z158 20)⟩,⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R Z5011 u76 76),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120)⟩,⟨Z2318,(R Z5750 u120 120),Z2318,Z2318⟩,⟨Z3195,Z7034,Z3195,Z3195⟩⟩,⟨⟨Z459,(R Z4440 u103 103),Z459,Z459⟩,⟨Z1390,Z5143,Z1390,Z1390⟩,⟨(R u49 Z2543 49),Z6283,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3375,Z7171,Z3375,Z3375⟩⟩,⟨⟨Z702,(R (R (R Z4744 u72 72) u76 76) u106 106),Z702,Z702⟩,⟨Z1519,(R Z5422 u102 102),Z1519,Z1519⟩,⟨Z2776,(R Z6761 u82 82),Z2776,Z2776⟩,⟨Z3603,Z7297,Z3603,Z3603⟩⟩,⟨⟨(R u20 Z972 20),(R (R Z4874 u72 72) u102 102),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1896,(R Z5570 u106 106),Z1896,Z1896⟩,⟨(R Z3012 u106 106),Z6889,(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3842,(R (R Z7626 u44 44) u108 108),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,Z7663,(R u65 Z26 65)⟩,⟨Z1057,(R Z4920 u76 76),Z1057,Z1057⟩,⟨Z1993,(R (R Z5625 u103 103) u106 106),Z1993,Z1993⟩,⟨Z3068,(R Z6921 u94 94),Z3068,Z3068⟩⟩,⟨⟨Z261,(R Z4178 u120 120),(R (R Z7843 u44 44) u108 108),Z261⟩,⟨Z1290,(R Z5050 u76 76),Z1290,Z1290⟩,⟨Z2358,(R (R Z5815 u102 102) u120 120),Z2358,Z2358⟩,⟨(R Z3229 u94 94),Z7067,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4522 u103 103),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u20 Z1411 20),Z5192,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2608 49),Z6615,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3451,(R Z7217 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4791 u72 72) u103 103),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u88 Z1650 88),(R Z5486 u103 103),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6790,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3665,Z7359,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4014 u72 72) u102 102),(R Z7695 u94 94),(R u1 Z43 1)⟩,⟨Z1085,(R (R Z4963 u76 76) u120 120),Z1085,Z1085⟩,⟨(R Z2133 u106 106),(R Z5686 u103 103),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3115,Z6978,Z3115,Z3115⟩⟩,⟨⟨Z300,Z4308,Z300,Z300⟩,⟨Z1306,Z5089,Z1306,Z1306⟩,⟨(R u112 (R u104 Z2495 104) 112),Z5967,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨(R u127 Z3254 127),Z7115,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4614 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1470,(R Z5354 u102 102),Z1470,Z1470⟩,⟨(R u20 Z2665 20),Z6723,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3498,(R (R Z7245 u82 82) u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4817 u72 72) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1736 u36 36),(R Z5523 u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2947 113),(R Z6836 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3716,(R Z7434 u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4066 u76 76),Z7746,(R u65 Z117 65)⟩,⟨(R u88 Z1158 88),(R Z4989 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2212 u44 44),(R Z5727 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3162 127),Z7000,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4387 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1364,(R Z5118 u102 102),Z1364,Z1364⟩,⟨(R u113 Z2530 113),Z6139,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7150,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z676,(R Z4726 u120 120),Z676,Z676⟩,⟨Z1507,(R Z5395 u103 103),Z1507,Z1507⟩,⟨(R u113 Z2743 113),Z6746,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3557,(R Z7280 u82 82),Z3557,Z3557⟩⟩,⟨⟨Z889,(R (R Z4851 u72 72) u103 103),Z889,Z889⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5556 u102 102) u120 120),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2987,Z6872,Z2987,Z2987⟩,⟨Z3774,(R Z7578 u94 94),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4120 u76 76),(R (R Z7788 u44 44) u108 108),(R u1 Z200 1)⟩,⟨Z1256,(R (R Z5024 u76 76) u102 102),Z1256,Z1256⟩,⟨Z2328,(R (R Z5790 u102 102) u103 103),Z2328,Z2328⟩,⟨Z3200,(R Z7038 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z473,Z4464,Z473,Z473⟩,⟨Z1395,(R (R Z5157 u102 102) u103 103),Z1395,Z1395⟩,⟨(R u49 Z2547 49),(R Z6451 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3393,(R (R Z7177 u82 82) u94 94),Z3393,Z3393⟩⟩,⟨⟨Z710,(R (R Z4749 u72 72) u76 76),Z710,Z710⟩,⟨Z1526,(R Z5428 u120 120),Z1526,Z1526⟩,⟨Z2788,Z6766,Z2788,Z2788⟩,⟨Z3615,(R (R Z7327 u44 44) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u20 Z979 20),(R (R (R Z4886 u72 72) u106 106) u120 120),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5579,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R Z3016 u106 106),Z6898,(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z3858,(R Z7635 u94 94),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R Z7641 u94 94),(R u1 Z4 1)⟩,⟨(R u20 Z990 20),(R Z4907 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1931,(R Z5589 u102 102),Z1931,Z1931⟩,⟨(R u63 Z3025 63),(R Z6905 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4136,(R (R Z7811 u44 44) u108 108),(R u65 Z225 65)⟩,⟨Z1267,(R (R Z5030 u76 76) u103 103),Z1267,Z1267⟩,⟨Z2341,(R (R Z5796 u102 102) u106 106),Z2341,Z2341⟩,⟨Z3209,(R Z7047 u82 82),Z3209,Z3209⟩⟩,⟨⟨Z491,(R Z4484 u103 103),Z491,Z491⟩,⟨Z1400,(R Z5164 u102 102),Z1400,Z1400⟩,⟨(R u113 Z2568 113),(R (R (R Z6515 u44 44) u94 94) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3412,(R Z7184 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R Z721 u94 94),(R Z4756 u72 72),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5455 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2803 u102 102) u120 120),Z6773,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,⟨Z3620,Z7340,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3974 u72 72) u76 76),(R (R Z7678 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z1065,(R (R Z4945 u76 76) u106 106),Z1065,Z1065⟩,⟨Z2084,(R Z5655 u103 103),Z2084,Z2084⟩,⟨Z3093,Z6930,Z3093,Z3093⟩⟩,⟨⟨Z271,Z4258,(R (R Z7848 u44 44) u108 108),Z271⟩,⟨Z1295,Z5074,Z1295,Z1295⟩,⟨(R Z2369 u48 48),(R (R Z5821 u103 103) u106 106),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u63 Z3236 63),(R Z7096 u94 94),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4544 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1424,(R Z5331 u102 102),Z1424,Z1424⟩,⟨(R u113 Z2624 113),(R (R Z6679 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,(R Z7228 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z747 79),(R Z4799 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5493 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6813 u44 44) u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3682,Z7385,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4032 u72 72),(R Z7711 u94 94),(R u65 Z65 65)⟩,⟨Z1096,(R Z4968 u76 76),Z1096,Z1096⟩,⟨Z2143,(R Z5706 u120 120),Z2143,Z2143⟩,⟨(R Z3122 u108 108),(R (R (R Z6987 u44 44) u94 94) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4334 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1318,Z5103,Z1318,Z1318⟩,⟨(R u49 Z2511 49),Z5995,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7126 u94 94),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4640 u103 103) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1494 u94 94),Z5371,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2701 49),(R Z6731 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3525,(R (R (R Z7252 u44 44) u82 82) u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4823 u72 72) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1785,Z5531,Z1785,Z1785⟩,⟨(R u113 Z2958 113),(R (R Z6843 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3735,Z7451,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4080 u76 76),Z7758,(R u65 Z129 65)⟩,⟨Z1167,(R Z5001 u76 76),Z1167,Z1167⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z5735 u106 106) u120 120),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3175,(R (R Z7022 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z440 65),Z4404,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1375,(R Z5131 u106 106),Z1375,Z1375⟩,⟨(R u113 Z2535 113),(R Z6195 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3319,(R (R Z7163 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z690,(R (R Z4736 u72 72) u76 76),Z690,Z690⟩,⟨Z1512,(R Z5402 u106 106),Z1512,Z1512⟩,⟨Z2755,(R Z6752 u82 82),Z2755,Z2755⟩,⟨Z3579,(R Z7287 u82 82),Z3579,Z3579⟩⟩,⟨⟨Z960,(R Z4857 u72 72),Z960,Z960⟩,⟨Z1871,(R Z5561 u103 103),Z1871,Z1871⟩,⟨Z2992,Z6878,Z2992,Z2992⟩,⟨Z3826,(R Z7587 u94 94),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R (R Z7647 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z1023,(R (R Z4912 u76 76) u102 102),Z1023,Z1023⟩,⟨Z1941,Z5606,Z1941,Z1941⟩,⟨(R u127 Z3050 127),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4146,(R (R Z7833 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1282,(R (R Z5035 u76 76) u103 103),Z1282,Z1282⟩,⟨(R Z2347 u111 111),(R (R Z5801 u102 102) u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3217,(R Z7052 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4504 u120 120),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1404,(R Z5172 u106 106),Z1404,Z1404⟩,⟨(R u113 Z2573 113),Z6555,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3432,(R Z7190 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z727 15),(R Z4766 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1606,(R (R Z5473 u102 102) u103 103),Z1606,Z1606⟩,⟨(R u63 Z2808 63),Z6777,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3639,(R (R (R Z7348 u44 44) u94 94) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3988 u72 72),Z7683,(R u1 Z36 1)⟩,⟨Z1074,(R Z4951 u76 76),Z1074,Z1074⟩,⟨Z2108,Z5661,Z2108,Z2108⟩,⟨(R Z3097 u44 44),(R Z6960 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z290,(R Z4278 u102 102),Z290,Z290⟩,⟨Z1299,(R Z5081 u106 106),Z1299,Z1299⟩,⟨Z2384,(R (R Z5840 u106 106) u120 120),Z2384,Z2384⟩,⟨(R u63 Z3241 63),Z7105,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4592 u102 102) u103 103),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1442 u84 84),Z5335,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2635 113),Z6695,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3465,(R Z7235 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4806 u72 72) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5510,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2912,(R (R Z6824 u44 44) u108 108),Z2912,Z2912⟩,⟨Z3699,(R (R Z7391 u44 44) u108 108),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4046 u72 72),(R (R (R Z7725 u44 44) u94 94) u108 108),(R Z87 u82 82)⟩,⟨Z1112,(R Z4974 u76 76),Z1112,Z1112⟩,⟨Z2153,(R Z5719 u102 102),Z2153,Z2153⟩,⟨(R u63 Z3127 63),(R Z6991 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4362,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5108 u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u49 Z2522 49),Z6015,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3268 63),(R (R Z7132 u44 44) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4661 u106 106) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1499,(R Z5384 u102 102),Z1499,Z1499⟩,⟨(R u49 Z2719 49),(R Z6737 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3534,(R Z7256 u82 82),Z3534,Z3534⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4829 u72 72) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1789 u36 36),(R Z5539 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2968,Z6855,Z2968,Z2968⟩,⟨Z3745,(R (R Z7481 u44 44) u108 108),Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4088 u76 76) u102 102),(R (R Z7762 u44 44) u108 108),Z146⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),(R Z5007 u76 76),(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,⟨Z2300,(R Z5744 u120 120),Z2300,Z2300⟩,⟨Z3186,(R (R Z7030 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z449 65),Z4420,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1387,(R Z5139 u102 102),Z1387,Z1387⟩,⟨(R u113 Z2540 113),(R Z6222 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,Z7168,Z3324,Z3324⟩⟩,⟨⟨Z695,(R (R Z4740 u72 72) u76 76),Z695,Z695⟩,⟨Z1516,(R Z5416 u120 120),Z1516,Z1516⟩,⟨Z2768,(R Z6758 u82 82),Z2768,Z2768⟩,⟨Z3595,(R Z7292 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4870 u72 72) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1892,(R Z5566 u106 106),Z1892,Z1892⟩,⟨Z3004,(R Z6884 u82 82),Z3004,Z3004⟩,⟨Z3830,(R (R Z7618 u44 44) u108 108),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,Z7651,(R u65 Z23 65)⟩,⟨Z1051,(R Z4916 u76 76),Z1051,Z1051⟩,⟨(R Z1948 u40 40),(R (R Z5622 u102 102) u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z3061 127),(R Z6916 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z244,(R Z4160 u103 103),Z7838,Z244⟩,⟨Z1287,(R (R Z5041 u76 76) u106 106),Z1287,Z1287⟩,⟨Z2355,(R Z5809 u102 102),Z2355,Z2355⟩,⟨(R Z3226 u94 94),Z7062,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z512,(R Z4518 u102 102),Z512,Z512⟩,⟨(R u20 Z1408 20),(R Z5177 u106 106),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2598 49),(R (R Z6583 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3437,(R Z7199 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z732 15),(R Z4787 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1630 u24 24),(R Z5480 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z2826 63),Z6785,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3645,Z7354,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4002 u72 72),(R (R (R Z7692 u44 44) u94 94) u108 108),(R u1 Z40 1)⟩,⟨Z1082,(R (R Z4958 u76 76) u103 103),Z1082,Z1082⟩,⟨Z2128,(R (R Z5677 u102 102) u120 120),Z2128,Z2128⟩,⟨Z3108,Z6972,Z3108,Z3108⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4292,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1303,Z5086,Z1303,Z1303⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5851 u106 106) u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),Z7112,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4604 u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5344 u103 103),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2652,Z6719,Z2652,Z2652⟩,⟨Z3493,(R (R Z7240 u82 82) u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z760 15),(R Z4812 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1733 u36 36),Z5519,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2940 113),(R Z6829 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3708,Z7420,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4058 u76 76),(R (R Z7743 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),(R Z4980 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2157 u44 44),(R Z5724 u102 102),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3152 127),Z6997,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4374,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5113,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u113 Z2527 113),(R (R Z6083 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3291 127),Z7136,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4692,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1504,(R (R Z5390 u103 103) u106 106),Z1504,Z1504⟩,⟨(R u113 Z2733 113),(R (R Z6743 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3542,(R Z7269 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R u20 Z876 20),(R (R Z4842 u72 72) u106 106),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5552 u102 102) u106 106),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2979,Z6862,Z2979,Z2979⟩,⟨Z3765,(R (R Z7573 u44 44) u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4114 u76 76),Z7767,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R (R Z5021 u76 76) u102 102) u103 103),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120)⟩,⟨Z2319,(R Z5751 u120 120),Z2319,Z2319⟩,⟨Z3197,Z7035,Z3197,Z3197⟩⟩,⟨⟨Z465,(R Z4458 u120 120),Z465,Z465⟩,⟨Z1392,(R Z5145 u120 120),Z1392,Z1392⟩,⟨(R u49 Z2544 49),(R (R Z6331 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3378,(R Z7173 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z704,(R (R Z4745 u72 72) u76 76),Z704,Z704⟩,⟨Z1520,(R Z5423 u103 103),Z1520,Z1520⟩,⟨Z2777,(R Z6762 u82 82),Z2777,Z2777⟩,⟨Z3604,Z7304,Z3604,Z3604⟩⟩,⟨⟨(R u20 Z973 20),(R (R Z4875 u72 72) u102 102),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1897,(R Z5571 u106 106),Z1897,Z1897⟩,⟨Z3013,Z6891,Z3013,Z3013⟩,⟨Z3847,Z7630,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,Z7665,(R u65 Z27 65)⟩,⟨Z1058,(R Z4938 u76 76),Z1058,Z1058⟩,⟨(R Z1999 u40 40),(R Z5632 u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3071,Z6922,Z3071,Z3071⟩⟩,⟨⟨Z262,(R Z4180 u120 120),(R (R Z7844 u44 44) u108 108),Z262⟩,⟨Z1291,(R (R Z5054 u76 76) u120 120),Z1291,Z1291⟩,⟨Z2365,(R Z5816 u102 102),Z2365,Z2365⟩,⟨(R u63 Z3232 63),Z7069,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4524 u103 103),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u20 Z1412 20),(R Z5324 u120 120),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2610 49),Z6618,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3452,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4792 u72 72) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1655 u94 94),(R Z5487 u103 103),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2860,Z6791,Z2860,Z2860⟩,⟨Z3666,Z7360,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4016 u72 72) u102 102),(R Z7696 u94 94),(R u1 Z44 1)⟩,⟨Z1086,(R Z4964 u76 76),Z1086,Z1086⟩,⟨(R Z2134 u106 106),(R (R Z5690 u106 106) u120 120),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3118 u108 108),Z6979,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z308 15),Z4312,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1307,(R Z5093 u102 102),Z1307,Z1307⟩,⟨(R u112 Z2496 112),Z5978,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨(R u127 Z3256 127),Z7117,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4618 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1490,(R Z5360 u120 120),Z1490,Z1490⟩,⟨(R u100 Z2681 100),(R (R Z6726 u44 44) u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3510,(R (R Z7246 u82 82) u94 94),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4818 u72 72) u103 103),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1737,(R Z5524 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2952 113),(R Z6837 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3718,(R (R (R Z7439 u44 44) u94 94) u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4068 u76 76),Z7747,(R u65 Z118 65)⟩,⟨(R u88 Z1159 88),(R Z4991 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2231,(R (R Z5729 u103 103) u120 120),Z2231,Z2231⟩,⟨(R u127 Z3163 127),(R (R Z7011 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4388 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1366,(R Z5120 u106 106),Z1366,Z1366⟩,⟨(R u113 Z2531 113),(R (R Z6151 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3297 127),(R (R Z7158 u44 44) u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z679,(R Z4728 u120 120),Z679,Z679⟩,⟨Z1508,(R Z5396 u103 103),Z1508,Z1508⟩,⟨(R u113 Z2744 113),Z6747,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3566,(R Z7282 u82 82),Z3566,Z3566⟩⟩,⟨⟨Z917,(R (R Z4852 u72 72) u106 106),Z917,Z917⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5557 u102 102),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2988,Z6873,Z2988,Z2988⟩,⟨Z3810,(R Z7580 u94 94),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4126,(R (R Z7803 u44 44) u108 108),(R u1 Z201 1)⟩,⟨Z1260,(R (R (R Z5026 u76 76) u102 102) u120 120),Z1260,Z1260⟩,⟨Z2329,(R (R Z5791 u102 102) u103 103),Z2329,Z2329⟩,⟨Z3201,(R Z7040 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z475,Z4466,Z475,Z475⟩,⟨(R u20 Z1396 20),(R (R Z5158 u102 102) u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u49 Z2548 49),Z6455,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3394,(R Z7178 u82 82),Z3394,Z3394⟩⟩,⟨⟨Z712,(R (R Z4750 u72 72) u76 76),Z712,Z712⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5429,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2797,Z6767,Z2797,Z2797⟩,⟨Z3616,Z7329,Z3616,Z3616⟩⟩,⟨⟨(R u20 Z980 20),(R (R Z4887 u72 72) u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5584 u120 120),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R Z3017 u106 106),Z6899,(R Z3017 u106 106),(R Z3017 u106 106)⟩,⟨Z3859,(R Z7637 u94 94),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R Z7642 u94 94),(R u1 Z5 1)⟩,⟨(R (R u20 Z992 20) u24 24),(R Z4908 u76 76),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z1932,(R Z5591 u106 106),Z1932,Z1932⟩,⟨(R u63 Z3037 63),(R (R Z6906 u82 82) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4138,Z7813,(R u65 Z226 65)⟩,⟨Z1268,(R (R Z5031 u76 76) u103 103),Z1268,Z1268⟩,⟨(R Z2342 u111 111),(R (R Z5797 u102 102) u106 106),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3211,(R (R (R Z7048 u44 44) u82 82) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z502,(R Z4486 u106 106),Z502,Z502⟩,⟨Z1401,(R (R Z5165 u103 103) u106 106),Z1401,Z1401⟩,⟨(R u113 Z2569 113),(R Z6519 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3417,(R Z7185 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R Z722 u94 94),(R Z4757 u72 72),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5457 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2804 u102 102),(R (R Z6774 u44 44) u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3632,Z7341,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3976 u72 72) u76 76),(R (R Z7679 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z1070,(R Z4947 u76 76),Z1070,Z1070⟩,⟨Z2104,(R Z5656 u106 106),Z2104,Z2104⟩,⟨(R Z3094 u44 44),Z6931,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z272,Z4260,Z7851,Z272⟩,⟨Z1296,Z5077,Z1296,Z1296⟩,⟨(R Z2370 u48 48),(R (R Z5822 u103 103) u106 106),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u63 Z3237 63),Z7097,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4550,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1427,(R Z5332 u103 103),Z1427,Z1427⟩,⟨(R u113 Z2632 113),(R (R Z6683 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R Z7230 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z748 79),(R Z4800 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5506 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6815,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3686,Z7387,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4038 u72 72) u120 120),(R (R (R Z7718 u44 44) u94 94) u108 108),(R u65 Z66 65)⟩,⟨(R Z1102 u24 24),(R (R Z4970 u76 76) u102 102),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2144,Z5707,Z2144,Z2144⟩,⟨(R Z3123 u108 108),(R Z6988 u94 94),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4342 u106 106),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1324,Z5104,Z1324,Z1324⟩,⟨(R u49 Z2514 49),(R (R Z6010 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,(R Z7127 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z646 79),(R Z4646 u103 103),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1495 u94 94),Z5372,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2705 49),Z6732,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3527,(R Z7253 u82 82),Z3527,Z3527⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4824 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1786 u36 36),(R Z5533 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2961,Z6845,Z2961,Z2961⟩,⟨Z3737,Z7452,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4085 u76 76) u102 102),(R (R Z7759 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z1168,(R (R Z5003 u76 76) u102 102),Z1168,Z1168⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z5736 u106 106),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3177,(R (R Z7027 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z441 65),(R Z4410 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1376,(R Z5135 u120 120),Z1376,Z1376⟩,⟨(R u113 Z2536 113),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,(R (R Z7164 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z691,(R (R Z4737 u72 72) u76 76),Z691,Z691⟩,⟨Z1513,(R Z5405 u120 120),Z1513,Z1513⟩,⟨Z2762,(R (R Z6753 u82 82) u94 94),Z2762,Z2762⟩,⟨Z3589,(R Z7288 u82 82),Z3589,Z3589⟩⟩,⟨⟨Z961,(R Z4858 u72 72),Z961,Z961⟩,⟨Z1873,(R (R Z5563 u103 103) u120 120),Z1873,Z1873⟩,⟨Z2995,Z6879,Z2995,Z2995⟩,⟨Z3827,(R (R Z7592 u44 44) u108 108),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,Z7648,(R u65 Z20 65)⟩,⟨Z1045,(R (R Z4913 u76 76) u103 103),Z1045,Z1045⟩,⟨Z1942,(R (R Z5617 u102 102) u103 103),Z1942,Z1942⟩,⟨(R u127 Z3051 127),(R Z6913 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4154 u102 102),(R (R Z7834 u44 44) u108 108),(R u65 Z237 65)⟩,⟨Z1283,(R (R Z5037 u76 76) u106 106),Z1283,Z1283⟩,⟨Z2348,(R (R Z5804 u102 102) u120 120),Z2348,Z2348⟩,⟨Z3220,Z7055,Z3220,Z3220⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4506,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u20 Z1405 20),(R Z5173 u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2575 113),Z6558,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3433,(R (R Z7191 u82 82) u94 94),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z728 15),(R Z4767 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1627 u24 24),(R (R Z5474 u102 102) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z2811 63),Z6778,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3641,(R Z7350 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3990 u72 72),Z7684,(R u1 Z37 1)⟩,⟨Z1075,(R Z4952 u76 76),Z1075,Z1075⟩,⟨Z2121,Z5662,Z2121,Z2121⟩,⟨Z3099,(R (R Z6966 u44 44) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R Z294 u72 72),(R Z4280 u102 102),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1300,Z5082,Z1300,Z1300⟩,⟨(R u112 Z2390 112),(R (R Z5844 u106 106) u120 120),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u63 Z3247 63),Z7106,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4596 u102 102) u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1443 u76 76),(R Z5337 u120 120),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2636 113),Z6713,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3467,(R Z7236 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4807 u72 72),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5512 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2920 49),Z6826,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3703,Z7392,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z88,(R Z4048 u72 72),(R (R (R Z7726 u44 44) u94 94) u108 108),Z88⟩,⟨(R u88 Z1118 88),(R (R Z4976 u76 76) u120 120),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2154,(R Z5720 u102 102),Z2154,Z2154⟩,⟨(R u63 Z3128 63),Z6993,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4366,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1337 u94 94),Z5109,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u49 Z2524 49),Z6019,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),Z7133,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4662 u106 106) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1501,(R Z5385 u102 102),Z1501,Z1501⟩,⟨(R u113 Z2727 113),Z6738,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3536,(R (R (R Z7260 u44 44) u82 82) u108 108),Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4831 u72 72) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1799 100),Z5540,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2976,(R (R Z6858 u44 44) u108 108),Z2976,Z2976⟩,⟨Z3746,(R (R Z7482 u44 44) u108 108),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4092 u76 76) u103 103),Z7764,Z152⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R Z5009 u76 76) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨Z2316,Z5745,Z2316,Z2316⟩,⟨Z3188,Z7032,Z3188,Z3188⟩⟩,⟨⟨(R u65 Z450 65),Z4422,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1388,(R Z5140 u103 103),Z1388,Z1388⟩,⟨Z2541,Z6255,Z2541,Z2541⟩,⟨Z3326,Z7169,Z3326,Z3326⟩⟩,⟨⟨Z696,(R (R (R Z4742 u72 72) u76 76) u102 102),Z696,Z696⟩,⟨Z1517,Z5417,Z1517,Z1517⟩,⟨Z2769,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2769,Z2769⟩,⟨Z3598,Z7294,Z3598,Z3598⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4871 u72 72) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,(R Z5567 u106 106),Z1893,Z1893⟩,⟨Z3006,Z6885,Z3006,Z3006⟩,⟨Z3831,(R (R Z7624 u44 44) u108 108),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R (R Z7655 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z1052,(R (R Z4918 u76 76) u120 120),Z1052,Z1052⟩,⟨(R Z1950 u40 40),(R Z5623 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z3062 127),Z6919,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z247,(R Z4162 u106 106),Z7839,Z247⟩,⟨Z1288,(R (R Z5048 u76 76) u120 120),Z1288,Z1288⟩,⟨Z2356,(R Z5810 u102 102),Z2356,Z2356⟩,⟨(R Z3227 u94 94),(R (R Z7063 u44 44) u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4519 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u20 Z1409 20),Z5186,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2606 49),Z6587,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3439,(R Z7215 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z734 15),(R Z4788 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1631 u24 24),(R (R Z5481 u103 103) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z2847 127),(R (R Z6788 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3651,Z7356,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4006 u72 72),(R Z7693 u94 94),(R u1 Z41 1)⟩,⟨Z1083,(R (R Z4959 u76 76) u106 106),Z1083,Z1083⟩,⟨(R Z2130 u106 106),(R Z5678 u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3110,Z6974,Z3110,Z3110⟩⟩,⟨⟨(R Z298 u102 102),Z4296,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1304,Z5087,Z1304,Z1304⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5872 u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z7113 u44 44) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z618,(R (R Z4610 u102 102) u120 120),Z618,Z618⟩,⟨Z1447,(R Z5345 u106 106),Z1447,Z1447⟩,⟨(R u20 Z2656 20),(R Z6720 u94 94),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3495,(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z761 15),(R Z4813 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1734 u36 36),Z5520,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2943 113),(R (R (R Z6834 u44 44) u94 94) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3710,(R Z7423 u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4060 u76 76),Z7744,(R u65 Z115 65)⟩,⟨(R Z1154 u24 24),(R (R Z4982 u76 76) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2159 u44 44),(R (R Z5725 u103 103) u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3153 127),Z6998,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z406,Z4378,Z406,Z406⟩,⟨Z1341,Z5114,Z1341,Z1341⟩,⟨(R u113 Z2528 113),Z6087,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R Z7147 u44 44) u108 108),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z669,(R Z4700 u120 120),Z669,Z669⟩,⟨Z1505,(R Z5392 u103 103),Z1505,Z1505⟩,⟨(R u113 Z2738 113),Z6744,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3543,(R Z7270 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R u20 Z878 20),(R Z4848 u72 72),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u100 Z1847 100),(R Z5553 u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2981,(R (R Z6869 u44 44) u108 108),Z2981,Z2981⟩,⟨Z3771,Z7575,Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z194,(R Z4116 u76 76),Z7768,Z194⟩,⟨Z1235,(R (R (R Z5022 u76 76) u102 102) u106 106),Z1235,Z1235⟩,⟨Z2326,Z5752,Z2326,Z2326⟩,⟨Z3198,Z7036,Z3198,Z3198⟩⟩,⟨⟨Z471,(R Z4460 u120 120),Z471,Z471⟩,⟨Z1393,Z5146,Z1393,Z1393⟩,⟨(R u49 Z2545 49),Z6338,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3380,(R Z7175 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z706,(R (R Z4746 u72 72) u76 76),Z706,Z706⟩,⟨Z1521,(R Z5424 u106 106),Z1521,Z1521⟩,⟨Z2778,(R Z6763 u82 82),Z2778,Z2778⟩,⟨Z3613,(R Z7321 u94 94),Z3613,Z3613⟩⟩,⟨⟨(R u20 Z974 20),(R (R (R Z4876 u72 72) u103 103) u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1917,(R Z5574 u120 120),Z1917,Z1917⟩,⟨(R Z3014 u106 106),Z6893,(R Z3014 u106 106),(R Z3014 u106 106)⟩,⟨Z3848,Z7631,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3884,(R (R Z7673 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z1059,(R Z4941 u76 76),Z1059,Z1059⟩,⟨(R Z2001 u40 40),(R (R Z5635 u106 106) u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3073,Z6924,Z3073,Z3073⟩⟩,⟨⟨Z263,Z4182,(R (R Z7845 u44 44) u108 108),Z263⟩,⟨Z1292,(R (R Z5055 u76 76) u120 120),Z1292,Z1292⟩,⟨Z2366,(R (R Z5817 u103 103) u106 106),Z2366,Z2366⟩,⟨(R u63 Z3233 63),Z7072,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4526 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1413,Z5327,Z1413,Z1413⟩,⟨(R u113 Z2621 113),Z6623,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3454,(R Z7224 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4796 u72 72) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1659,(R Z5489 u106 106),Z1659,Z1659⟩,⟨Z2870,(R Z6807 u94 94),Z2870,Z2870⟩,⟨Z3668,Z7361,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4018 u72 72) u103 103),(R (R (R Z7707 u44 44) u94 94) u108 108),(R u1 Z45 1)⟩,⟨Z1093,(R Z4965 u76 76),Z1093,Z1093⟩,⟨Z2135,(R Z5691 u106 106),Z2135,Z2135⟩,⟨Z3119,Z6980,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z309 15),Z4314,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1308,(R Z5095 u106 106),Z1308,Z1308⟩,⟨(R u112 (R u104 Z2500 104) 112),Z5979,(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,⟨(R u127 Z3257 127),(R Z7118 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4620 u102 102),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1491,Z5361,Z1491,Z1491⟩,⟨(R u100 Z2687 100),Z6727,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3515,(R (R Z7247 u82 82) u94 94),Z3515,Z3515⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4819 u72 72) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1754 100),(R Z5525 u106 106),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2953 113),(R Z6838 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3719,(R Z7442 u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4070 u76 76),(R (R Z7754 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u88 Z1161 88),(R (R Z4993 u76 76) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2235,(R Z5730 u103 103),Z2235,Z2235⟩,⟨(R u127 Z3164 127),Z7012,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4392 u103 103),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1369,Z5127,Z1369,Z1369⟩,⟨(R u113 Z2532 113),Z6155,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7159,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z682,Z4732,Z682,Z682⟩,⟨Z1509,(R Z5398 u106 106),Z1509,Z1509⟩,⟨(R u113 Z2745 113),(R Z6748 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3572,(R (R (R Z7284 u44 44) u82 82) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u20 Z922 20),(R Z4853 u72 72),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5558 u102 102),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2989,(R (R Z6875 u44 44) u108 108),Z2989,Z2989⟩,⟨Z3813,(R (R (R Z7583 u44 44) u94 94) u108 108),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4128,(R (R Z7808 u44 44) u108 108),(R u1 Z212 1)⟩,⟨Z1262,(R (R Z5027 u76 76) u102 102),Z1262,Z1262⟩,⟨Z2330,(R (R (R Z5793 u102 102) u103 103) u120 120),Z2330,Z2330⟩,⟨Z3202,(R Z7041 u82 82),Z3202,Z3202⟩⟩,⟨⟨Z478,Z4468,Z478,Z478⟩,⟨Z1397,(R Z5159 u102 102),Z1397,Z1397⟩,⟨(R u49 Z2549 49),(R (R Z6473 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,(R Z7180 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z715,(R Z4752 u72 72),Z715,Z715⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5430,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6768 u94 94),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3617,(R Z7332 u94 94),Z3617,Z3617⟩⟩,⟨⟨(R u20 Z984 20),(R (R Z4888 u72 72) u106 106),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1922 u102 102),(R Z5585 u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3018,(R Z6901 u82 82),Z3018,Z3018⟩,⟨Z3860,(R (R (R Z7638 u44 44) u94 94) u108 108),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3866,Z7644,(R u1 Z12 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4909 u76 76),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1933,(R Z5599 u102 102),Z1933,Z1933⟩,⟨(R u127 Z3045 127),(R Z6907 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4140,Z7815,(R u65 Z227 65)⟩,⟨Z1273,(R (R (R Z5033 u76 76) u103 103) u120 120),Z1273,Z1273⟩,⟨(R Z2344 u111 111),(R (R (R Z5799 u102 102) u106 106) u120 120),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3214,(R Z7050 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R Z506 u76 76),Z4490,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u20 Z1402 20),(R Z5166 u103 103),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2570 113),(R Z6522 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3418,(R Z7186 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4759 u72 72) u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5461 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2805 u102 102) u120 120),Z6775,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,⟨Z3635,Z7342,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3978 u72 72),(R (R Z7680 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z1071,(R (R Z4949 u76 76) u120 120),Z1071,Z1071⟩,⟨Z2105,Z5658,Z2105,Z2105⟩,⟨(R Z3095 u44 44),(R Z6935 u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z273,Z4264,Z7852,Z273⟩,⟨Z1297,(R Z5079 u102 102),Z1297,Z1297⟩,⟨(R u112 Z2377 112),(R Z5823 u103 103),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3238 63),(R (R Z7102 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z579,Z4552,Z579,Z579⟩,⟨Z1433,(R Z5333 u106 106),Z1433,Z1433⟩,⟨(R u113 Z2633 113),(R (R Z6687 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3463,(R (R (R Z7233 u44 44) u82 82) u108 108),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4804 u72 72) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5507 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6817,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3688,(R (R Z7389 u44 44) u108 108),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4040 u72 72) u120 120),(R (R (R Z7723 u44 44) u94 94) u108 108),(R u65 Z68 65)⟩,⟨(R u88 Z1105 88),(R (R Z4971 u76 76) u103 103),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2145,(R (R Z5717 u102 102) u103 103),Z2145,Z2145⟩,⟨Z3124,(R Z6989 u94 94),Z3124,Z3124⟩⟩,⟨⟨Z364,Z4346,Z364,Z364⟩,⟨Z1330,(R Z5106 u102 102),Z1330,Z1330⟩,⟨(R u49 Z2518 49),(R (R Z6011 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),Z7129,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4648 u103 103),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1496 u94 94),(R (R Z5382 u102 102) u103 103),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2706 49),Z6735,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3528,(R Z7254 u82 82),Z3528,Z3528⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4825 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1787 u36 36),(R Z5534 u103 103),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2965,Z6846,Z2965,Z2965⟩,⟨Z3738,Z7466,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4086 u76 76) u102 102),(R (R Z7760 u44 44) u108 108),Z139⟩,⟨Z1181,(R (R Z5004 u76 76) u103 103),Z1181,Z1181⟩,⟨(R Z2241 u111 111),(R Z5737 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3182,(R (R Z7028 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z446 65),(R Z4412 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,Z5136,Z1381,Z1381⟩,⟨(R u113 Z2537 113),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3321,(R (R Z7165 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z693,(R (R Z4738 u72 72) u76 76),Z693,Z693⟩,⟨Z1514,(R Z5409 u120 120),Z1514,Z1514⟩,⟨Z2764,(R Z6754 u82 82),Z2764,Z2764⟩,⟨Z3591,(R Z7290 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z4868 u72 72) u102 102) u103 103),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1875,(R Z5564 u103 103),Z1875,Z1875⟩,⟨Z2998,Z6881,Z2998,Z2998⟩,⟨Z3828,Z7594,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,Z7649,(R u65 Z21 65)⟩,⟨Z1046,(R (R Z4914 u76 76) u106 106),Z1046,Z1046⟩,⟨Z1943,(R (R Z5618 u102 102) u106 106),Z1943,Z1943⟩,⟨(R u127 Z3056 127),(R Z6914 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4156 u102 102),(R (R Z7835 u44 44) u108 108),(R u65 Z238 65)⟩,⟨Z1285,(R (R (R Z5039 u76 76) u106 106) u120 120),Z1285,Z1285⟩,⟨Z2353,(R Z5805 u102 102),Z2353,Z2353⟩,⟨Z3224,(R Z7057 u94 94),Z3224,Z3224⟩⟩,⟨⟨(R Z510 u106 106),Z4512,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1406,(R (R Z5175 u106 106) u120 120),Z1406,Z1406⟩,⟨(R Z2593 u82 82),Z6559,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3434,(R (R (R Z7197 u44 44) u82 82) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z730 15),(R Z4785 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1628 u24 24),(R (R Z5478 u102 102) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 Z2814 63),(R Z6782 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3642,(R Z7351 u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3994 u72 72),Z7685,(R u1 Z38 1)⟩,⟨Z1076,(R Z4955 u76 76),Z1076,Z1076⟩,⟨Z2122,(R (R Z5672 u102 102) u103 103),Z2122,Z2122⟩,⟨Z3101,Z6968,Z3101,Z3101⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4284 u103 103),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1301,Z5083,Z1301,Z1301⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5846 u106 106),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3248 127),(R Z7107 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4598 u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5338,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2645,(R Z6714 u82 82),Z2645,Z2645⟩,⟨Z3488,(R Z7237 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z758,(R (R Z4810 u72 72) u120 120),Z758,Z758⟩,⟨Z1712,(R Z5514 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2921 49),Z6827,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3706,Z7395,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4050 u76 76),(R Z7728 u94 94),(R u1 Z91 1)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4977 u76 76),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2155,(R (R Z5722 u102 102) u120 120),Z2155,Z2155⟩,⟨(R u63 Z3140 63),Z6995,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4370,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1338 u82 82),Z5110,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u113 Z2525 113),Z6025,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3271 63),Z7134,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4663 u106 106) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1502,(R (R Z5387 u102 102) u120 120),Z1502,Z1502⟩,⟨(R u113 Z2731 113),Z6740,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3539,(R (R (R Z7267 u44 44) u82 82) u108 108),Z3539,Z3539⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4838 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1800 100),Z5541,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2977,Z6860,Z2977,Z2977⟩,⟨Z3756,Z7484,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),(R (R Z4110 u76 76) u120 120),Z7765,(R u20 Z153 20)⟩,⟨(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R Z5010 u76 76),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120)⟩,⟨Z2317,Z5746,Z2317,Z2317⟩,⟨Z3194,Z7033,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z452 65),(R Z4434 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1389,(R Z5141 u106 106),Z1389,Z1389⟩,⟨(R u49 Z2542 49),(R (R Z6274 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3372,Z7170,Z3372,Z3372⟩⟩,⟨⟨Z697,(R (R (R Z4743 u72 72) u76 76) u103 103),Z697,Z697⟩,⟨Z1518,Z5420,Z1518,Z1518⟩,⟨Z2773,(R Z6760 u82 82),Z2773,Z2773⟩,⟨Z3602,(R Z7296 u94 94),Z3602,Z3602⟩⟩,⟨⟨Z969,(R (R (R Z4873 u72 72) u102 102) u120 120),Z969,Z969⟩,⟨Z1894,(R (R Z5569 u106 106) u120 120),Z1894,Z1894⟩,⟨Z3009,Z6888,Z3009,Z3009⟩,⟨Z3832,(R (R Z7625 u44 44) u108 108),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R (R Z7662 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z1053,(R Z4919 u76 76),Z1053,Z1053⟩,⟨Z1989,(R Z5624 u102 102),Z1989,Z1989⟩,⟨(R u127 Z3063 127),Z6920,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z249,(R Z4164 u106 106),Z7841,Z249⟩,⟨Z1289,(R Z5049 u76 76),Z1289,Z1289⟩,⟨Z2357,(R (R Z5814 u102 102) u120 120),Z2357,Z2357⟩,⟨(R Z3228 u94 94),Z7065,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4520 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1410,(R Z5191 u120 120),Z1410,Z1410⟩,⟨(R u49 Z2607 49),(R (R Z6611 u44 44) u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3445,(R (R Z7216 u82 82) u94 94),Z3445,Z3445⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4790 u72 72) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u88 Z1649 88),(R (R Z5485 u103 103) u120 120),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u127 Z2850 127),Z6789,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3661,(R (R Z7357 u44 44) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4008 u72 72),(R Z7694 u94 94),(R u1 Z42 1)⟩,⟨Z1084,(R Z4961 u76 76),Z1084,Z1084⟩,⟨(R Z2131 u106 106),(R Z5679 u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3112,(R (R Z6977 u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4304 u120 120),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1305,Z5088,Z1305,Z1305⟩,⟨(R u112 (R u104 Z2494 104) 112),(R Z5963 u82 82),(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨(R u127 Z3253 127),Z7114,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4612 u102 102) u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1452,(R Z5349 u120 120),Z1452,Z1452⟩,⟨Z2658,Z6721,Z2658,Z2658⟩,⟨Z3496,(R (R Z7244 u82 82) u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z763 15),(R Z4815 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1735 u36 36),Z5521,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2946 113),(R Z6835 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3715,(R (R Z7429 u44 44) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4062 u76 76),Z7745,(R u65 Z116 65)⟩,⟨(R u88 Z1156 88),(R (R Z4984 u76 76) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2189,(R Z5726 u103 103),Z2189,Z2189⟩,⟨(R u127 Z3154 127),Z6999,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4385 u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1362,Z5116,Z1362,Z1362⟩,⟨(R u113 Z2529 113),Z6095,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3294 127),Z7148,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z671,Z4708,Z671,Z671⟩,⟨Z1506,(R (R Z5394 u103 103) u120 120),Z1506,Z1506⟩,⟨(R u113 Z2739 113),Z6745,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3553,(R (R (R Z7278 u44 44) u82 82) u108 108),Z3553,Z3553⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z4850 u72 72) u102 102),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5554 u102 102),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2984,Z6871,Z2984,Z2984⟩,⟨Z3773,Z7577,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4118 u76 76),(R (R Z7782 u44 44) u108 108),(R u1 Z195 1)⟩,⟨Z1236,(R (R Z5023 u76 76) u102 102),Z1236,Z1236⟩,⟨Z2327,(R (R (R Z5789 u102 102) u103 103) u106 106),Z2327,Z2327⟩,⟨Z3199,(R Z7037 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z472,Z4462,Z472,Z472⟩,⟨Z1394,Z5147,Z1394,Z1394⟩,⟨(R u49 Z2546 49),Z6438,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,(R Z7176 u82 82),Z3392,Z3392⟩⟩,⟨⟨Z708,(R (R (R Z4748 u72 72) u76 76) u120 120),Z708,Z708⟩,⟨Z1522,Z5426,Z1522,Z1522⟩,⟨Z2779,Z6764,Z2779,Z2779⟩,⟨Z3614,Z7322,Z3614,Z3614⟩⟩,⟨⟨(R u20 Z978 20),(R (R Z4877 u72 72) u103 103),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R (R Z1918 u102 102) u103 103),(R Z5578 u120 120),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R Z3015 u106 106),(R (R Z6896 u44 44) u108 108),(R Z3015 u106 106),(R Z3015 u106 106)⟩,⟨Z3854,(R Z7633 u94 94),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3885,Z7674,(R u65 Z29 65)⟩,⟨Z1063,(R (R Z4943 u76 76) u102 102),Z1063,Z1063⟩,⟨(R Z2002 u40 40),(R Z5637 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3080,(R (R Z6927 u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨Z267,Z4184,(R (R Z7846 u44 44) u108 108),Z267⟩,⟨Z1293,(R Z5056 u76 76),Z1293,Z1293⟩,⟨Z2367,(R (R Z5818 u103 103) u106 106),Z2367,Z2367⟩,⟨(R u63 Z3234 63),Z7080,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4536,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u20 Z1414 20),Z5328,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2622 113),(R (R Z6655 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3455,(R Z7226 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z744 79),(R Z4797 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5491 u106 106) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2880 u40 40),Z6808,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3677,Z7375,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4020 u72 72) u103 103),(R Z7708 u94 94),(R u65 Z62 65)⟩,⟨Z1094,(R Z4966 u76 76),Z1094,Z1094⟩,⟨Z2141,(R Z5692 u106 106),Z2141,Z2141⟩,⟨(R Z3120 u108 108),(R Z6982 u94 94),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z320 15),Z4318,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1311,(R Z5099 u120 120),Z1311,Z1311⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z5987 u94 94),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨(R u127 Z3259 127),(R (R (R Z7123 u44 44) u94 94) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4622 u103 103) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1492,(R Z5364 u102 102),Z1492,Z1492⟩,⟨(R (R Z2695 u84 84) u120 120),Z6728,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3517,(R Z7249 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4820 u72 72),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5527,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2955 113),Z6840,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3722,(R (R Z7448 u44 44) u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4072 u76 76),Z7755,(R u65 Z127 65)⟩,⟨(R u88 Z1162 88),(R (R Z4995 u76 76) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z5731 u103 103),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u127 Z3165 127),Z7014,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4398,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,(R Z5129 u102 102),Z1370,Z1370⟩,⟨(R u113 Z2533 113),(R (R Z6191 u82 82) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,Z7160,Z3317,Z3317⟩⟩,⟨⟨Z688,(R (R Z4733 u72 72) u76 76),Z688,Z688⟩,⟨Z1510,(R (R Z5400 u106 106) u120 120),Z1510,Z1510⟩,⟨Z2750,(R Z6749 u82 82),Z2750,Z2750⟩,⟨Z3575,(R (R (R Z7285 u44 44) u82 82) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u20 Z925 20),(R Z4854 u72 72),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5559 u103 103) u106 106),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2990,(R (R Z6876 u44 44) u108 108),Z2990,Z2990⟩,⟨Z3814,(R Z7585 u94 94),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4130,(R (R Z7809 u44 44) u108 108),(R u1 Z213 1)⟩,⟨Z1264,(R (R Z5028 u76 76) u102 102),Z1264,Z1264⟩,⟨Z2338,(R (R Z5794 u102 102) u103 103),Z2338,Z2338⟩,⟨Z3203,(R (R Z7042 u82 82) u94 94),Z3203,Z3203⟩⟩,⟨⟨Z483,(R Z4478 u102 102),Z483,Z483⟩,⟨Z1398,(R (R Z5162 u102 102) u120 120),Z1398,Z1398⟩,⟨(R u49 Z2550 49),(R (R Z6475 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3397,(R Z7182 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R Z718 u94 94),(R Z4753 u72 72),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5440 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2801 u120 120),Z6769,(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3618,Z7333,Z3618,Z3618⟩⟩,⟨⟨(R u20 Z985 20),(R Z4905 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1929,Z5586,Z1929,Z1929⟩,⟨(R u63 Z3019 63),(R Z6902 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3861,(R Z7639 u94 94),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31754 ok31754)
