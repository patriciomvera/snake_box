import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s25790 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309933) (lf 57349) (lf 57349)) (node (lf 12953329817) (lf 15033172044) (lf 12953329817) (lf 12953329817)) (node (lf 1053962173196812426) (lf 1062972119552196658) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974511) (lf 8707809059874974351416) (lf 1974511) (lf 1974511))) (node (node (lf 13490004101) (lf 16107462768) (lf 13490004101) (lf 13490004101)) (node (lf 61026049810471) (lf 1135017069474971702) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798001593970114710) (lf 1044956066809110620) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846250203)) (node (node (lf 1187983) (lf 119856968712216) (lf 1187983) (lf 1187983)) (node (lf 66524816023605) (lf 860264503768612872) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843423) (lf 7231952416195958210572) (lf 1843423) (lf 1843423)) (lf 17249018081)) (node (node (lf 14698111123) (lf 8043708243428550230044) (lf 14698111123) (lf 14698111123)) (node (lf 11806208975238779568160) (lf 860285396368900132) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1621361844068098150) (lf 7231952430489609371686) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3359031))) (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 1315079680977813508) (lf 138553498501216) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 12322920488879339945998) (lf 882810542942093372) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1990867) (lf 8707854098070271393852) (lf 1990867) (lf 1990867))) (node (node (lf 11476787339) (lf 7084234350616960499728) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 8265123235300205346880) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 7231862342004387381256) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17249050861)) (node (node (lf 14161207443) (lf 9150404799263056248856) (lf 14161207443) (lf 14161207443)) (node (lf 33539064487979) (lf 909801897895477256) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 8560172032700990390284) (lf 1925349) (lf 1925349)) (lf 3178761)) (node (node (lf 14832345243) (lf 12214255668) (lf 14832345243) (lf 14832345243)) (node (lf 1663171) (lf 1062954526426628132) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 6936777505910978658346) (lf 7181262891) (lf 7181262891)) (lf 3195205))) (node (node (node (lf 1155205) (lf 963877532842246168) (lf 1155205) (lf 1155205)) (node (lf 1368229) (lf 109963645501492) (lf 1368229) (lf 1368229)) (node (lf 16174882961) (lf 990899676537126980) (lf 16174882961) (lf 16174882961)) (node (lf 8121147479) (lf 8560280153176907939914) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321394720907) (lf 117657408552976) (lf 86321394720907) (lf 86321394720907)) (node (lf 1089973376418857106) (lf 1135024767264325718) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332555817037) (lf 8707709954294892953608) (lf 53332555817037) (lf 53332555817037)) (lf 115457138689183988937637950)) (node (node (lf 5838921751) (lf 95667980976156) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026781) (lf 1004393985764278284) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258149) (lf 6789167521225479897124) (lf 7047258149) (lf 7047258149)) (lf 3391773)) (node (node (lf 778267) (lf 117659958689846) (lf 778267) (lf 778267)) (node (lf 113812943986823) (lf 1004423674323501094) (lf 113812943986823) (lf 113812943986823)) (node (lf 13429788191944845590604) (lf 8560118010396182773810) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3408207))) (node (node (node (lf 13355901063) (lf 12214362166) (lf 13355901063) (lf 13355901063)) (node (lf 58827831894059) (lf 119852807847988) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089990970752647314) (lf 1004418179181199434) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16712130793)) (node (node (lf 13892706443) (lf 7896134284241535614992) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669479) (lf 1135026961187029068) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241755165) (lf 8117306059743079727116) (lf 6241755165) (lf 6241755165)) (lf 2105473)) (node (node (lf 101715094462601) (lf 1008892084880834588) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565801365660) (lf 909804096918732812) (lf 105565801365660) (lf 105565801365660)) (node (lf 7047274567) (lf 8117414159328276348964) (lf 7047274567) (lf 7047274567)) (lf 3227943)) (node (node (lf 8191210140627507527822) (lf 119859653066816) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15638012041) (lf 1062972119015325738) (lf 15638012041) (lf 15638012041)) (node (lf 16040943823) (lf 7231970454783723536440) (lf 16040943823) (lf 16040943823)) (lf 3473761)))) (node (node (node (node (lf 155655) (lf 3408241) (lf 155655) (lf 155655)) (node (lf 15101075617) (lf 123159127523406) (lf 15101075617) (lf 15101075617)) (node (lf 42336231399437) (lf 882810542673657912) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248952557) (lf 7453367414664683094076) (lf 17248952557) (lf 17248952557))) (node (node (lf 7379382255801213173892) (lf 117660831105076) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745452175) (lf 1008916280176803898) (lf 11745452175) (lf 11745452175)) (node (lf 8120967255) (lf 1062977068226936936) (lf 8120967255) (lf 8120967255)) (lf 2072701)) (node (node (lf 10805715085) (lf 138548666662936) (lf 10805715085) (lf 10805715085)) (node (lf 12953526455) (lf 1004392885984198664) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 8117396131735627300876) (lf 1843297) (lf 1843297)) (lf 17248821441)) (node (node (lf 8043618171440365453450) (lf 9298140883638609985564) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705568800) (lf 860290893927120932) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257865) (lf 8117414160427787976742) (lf 15638257865) (lf 15638257865)) (lf 3440955))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348927598900822020) (lf 864786790262145070) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893197967) (lf 945860937725395004) (lf 13893197967) (lf 13893197967)) (node (lf 16846315731) (lf 7748542345840383574084) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624500363) (lf 7084252365015470014480) (lf 13624500363) (lf 13624500363)) (node (lf 32439150206995) (lf 113263120072780) (lf 32439150206995) (lf 32439150206995)) (node (lf 121510733439131) (lf 7231871349203642138632) (lf 121510733439131) (lf 121510733439131)) (lf 141304224653501)) (node (node (lf 10537345171) (lf 8265006119719660945432) (lf 10537345171) (lf 10537345171)) (node (lf 103916399648939) (lf 990896930509520904) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 8117477196528920117260) (lf 1925351) (lf 1925351)) (lf 3326217)) (node (node (lf 12684894365) (lf 622644) (lf 12684894365) (lf 12684894365)) (node (lf 125357748953282) (lf 860288695038050342) (lf 125357748953282) (lf 125357748953282)) (node (lf 15906726059) (lf 7231970447087142141994) (lf 15906726059) (lf 15906726059)) (lf 3162439))) (node (node (node (lf 13221798021) (lf 10469531676) (lf 13221798021) (lf 13221798021)) (node (lf 1908903) (lf 927847081589604404) (lf 1908903) (lf 1908903)) (node (lf 131955221397648) (lf 1044957722250641476) (lf 131955221397648) (lf 131955221397648)) (node (lf 16712130791) (lf 8707908158857985982556) (lf 16712130791) (lf 16712130791))) (node (node (lf 79174300680324) (lf 136349106503696) (lf 79174300680324) (lf 79174300680324)) (node (lf 33538661834789) (lf 1117015866312949856) (lf 33538661834789) (lf 33538661834789)) (node (lf 8389369947) (lf 8117450172732132589576) (lf 8389369947) (lf 8389369947)) (lf 2105567)) (node (node (lf 14429659287) (lf 105563585773596) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860061) (lf 860288693293219852) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906709733) (lf 6936777502612443775012) (lf 15906709733) (lf 15906709733)) (lf 3440927)) (node (node (lf 1319063) (lf 136351656640566) (lf 1319063) (lf 1319063)) (node (lf 8486466157489772093634) (lf 1004400584847409194) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1135039063399416036) (lf 7748479285549995622450) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3162451))) (node (node (node (lf 13745036271623) (lf 13087801408) (lf 13745036271623) (lf 13745036271623)) (node (lf 10994736881380117200906) (lf 1008923970718318644) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6241804357) (lf 1062960575552520266) (lf 6241804357) (lf 6241804357)) (lf 16712016057)) (node (node (lf 7600842263877932630150) (lf 85772107743256) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 8043744299713359953998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890977949) (lf 6789149493632830849036) (lf 123709890977949) (lf 123709890977949)) (lf 8658067521)) (node (node (lf 828750302635278472) (lf 109961632383004) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138551150198940) (lf 1004418175020449804) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577798375) (lf 7748515306650433257508) (lf 16577798375) (lf 16577798375)) (lf 3244331)) (node (node (lf 6509830173) (lf 138551351017536) (lf 6509830173) (lf 6509830173)) (node (lf 58829174317131) (lf 846774592856358962) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040714415) (lf 8117414170323392626744) (lf 16040714415) (lf 16040714415)) (lf 3162467)))) (node (node (node (node (lf 1138821) (lf 3539313) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 123159664394326) (lf 319523) (lf 319523)) (node (lf 59929625468997) (lf 909828286174543928) (lf 59929625468997) (lf 59929625468997)) (node (lf 1974505) (lf 8707746011679214305340) (lf 1974505) (lf 1974505))) (node (node (lf 2885787659) (lf 123158725681248) (lf 2885787659) (lf 2885787659)) (node (lf 1581231) (lf 7896134307331279798330) (lf 1581231) (lf 1581231)) (node (lf 794649) (lf 6936606350433440595976) (lf 794649) (lf 794649)) (lf 14020102025499227422780)) (node (node (lf 1204243) (lf 109961363750936) (lf 1204243) (lf 1204243)) (node (lf 16711622839) (lf 1004400582565707784) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564941984) (lf 7305757406889440149516) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3219847)) (node (node (lf 51131384569869) (lf 102266258800686) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526433) (lf 1004410480049553444) (lf 12953526433) (lf 12953526433)) (node (lf 136905372803273) (lf 8117450189224807006246) (lf 136905372803273) (lf 136905372803273)) (lf 3375425))) (node (node (node (lf 4630585349) (lf 878287698908119056) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 8265069182209072152622) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8781650092016033906830) (lf 891820491177246788) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980582629) (lf 8117513256112264724548) (lf 16980582629) (lf 16980582629))) (node (node (lf 42332338626565) (lf 95667175669776) (lf 42332338626565) (lf 42332338626565)) (node (lf 92487031319406406334308386) (lf 131954818023500) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 120410684874907) (lf 6936804508817045258248) (lf 120410684874907) (lf 120410684874907)) (lf 139104127525053)) (node (node (lf 10470228114) (lf 1008916277895102488) (lf 10470228114) (lf 10470228114)) (node (lf 138001260109995) (lf 1062954524547579912) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 8560235083095773691916) (lf 1990891) (lf 1990891)) (lf 3293453)) (node (node (lf 14832345229) (lf 16107044916) (lf 14832345229) (lf 14832345229)) (node (lf 125357547602052) (lf 1004410480183771174) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846250155) (lf 8117513241818613563434) (lf 16846250155) (lf 16846250155)) (lf 3342663))) (node (node (node (lf 4765048839) (lf 963877533110681628) (lf 4765048839) (lf 4765048839)) (node (lf 1351817) (lf 1116998268757737524) (lf 1351817) (lf 1351817)) (node (lf 1728595) (lf 945864779774967878) (lf 1728595) (lf 1728595)) (lf 16577880247)) (node (node (lf 3154255887) (lf 1008885487811067920) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 981897974504865868) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 8707773004689676255240) (lf 68725718605853) (lf 68725718605853)) (lf 2056415)) (node (node (lf 14429642887) (lf 117658213859356) (lf 14429642887) (lf 14429642887)) (node (lf 68723570810909) (lf 1004406080392364044) (lf 68723570810909) (lf 68723570810909)) (node (lf 1941733) (lf 7305739405685070168100) (lf 1941733) (lf 1941733)) (lf 3178789)) (node (node (lf 1269911) (lf 12482871354) (lf 1269911) (lf 1269911)) (node (lf 8486466157489704943750) (lf 882798991828877354) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 138554573168868) (lf 7305793456577180106802) (lf 138554573168868) (lf 138554573168868)) (lf 3342681))) (node (node (node (lf 1188959098322862084) (lf 1335372) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 129205167022219) (lf 837769591349788726) (lf 129205167022219) (lf 129205167022219)) (node (lf 7986667591) (lf 990907373118521426) (lf 7986667591) (lf 7986667591)) (lf 8389615675)) (node (node (lf 10035172900632860393480) (lf 10200973336) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1515577) (lf 9150593980134220103758) (lf 1515577) (lf 1515577)) (node (lf 123160135155868) (lf 8117315066942334484492) (lf 123160135155868) (lf 123160135155868)) (lf 8657969249)) (node (node (lf 6107144219) (lf 1135017067730141212) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 1044940126306500620) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 8560199067492894195748) (lf 16040911015) (lf 16040911015)) (lf 3457327)) (node (node (lf 4362346513) (lf 14631370842) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233316286277107722) (lf 882803389875388466) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 70926084186217) (lf 7748515317645549535288) (lf 70926084186217) (lf 70926084186217)) (lf 3178857)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 131956025983066) (lf 1368227) (lf 1368227)) (node (lf 12249124504285601153092) (lf 990893079467360312) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8255332403) (lf 8117513251714218213436) (lf 8255332403) (lf 8255332403))) (node (node (lf 9597722763) (lf 1117010368419266646) (lf 9597722763) (lf 9597722763)) (node (lf 1974465) (lf 1117002671636545600) (lf 1974465) (lf 1974465)) (node (lf 1794139) (lf 8559919828922833928200) (lf 1794139) (lf 1794139)) (lf 16980599021)) (node (node (lf 1269907) (lf 7084369463003828371480) (lf 1269907) (lf 1269907)) (node (lf 136902151184537) (lf 882780300131205128) (lf 136902151184537) (lf 136902151184537)) (node (lf 876647) (lf 8560136003903971360780) (lf 876647) (lf 876647)) (lf 3326211)) (node (node (lf 10478164998020038606860) (lf 113261375242286) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 614467) (lf 1004418176631062564) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 8707773021182350671910) (lf 1925227) (lf 1925227)) (lf 3506497))) (node (node (node (lf 9463472261) (lf 10939990040) (lf 9463472261) (lf 9463472261)) (node (lf 12282290311) (lf 963870381587218484) (lf 12282290311) (lf 12282290311)) (node (lf 16175079631) (lf 909834883244310596) (lf 16175079631) (lf 16175079631)) (node (lf 16644980964) (lf 8707854102468317904964) (lf 16644980964) (lf 16644980964))) (node (node (lf 9887797105876965343236) (lf 105562780467216) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 133603213631667) (lf 981902379933450326) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029609626) (lf 7231970428395444469768) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056863)) (node (node (lf 1237015) (lf 8265105198911463276568) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 738667311078342668) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990819) (lf 8707908114877520871436) (lf 1990819) (lf 1990819)) (lf 3457297)) (node (node (lf 270351) (lf 105565330604086) (lf 270351) (lf 270351)) (node (lf 12027736546106338197510) (lf 945860936248999974) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930637) (lf 7231952437086679138354) (lf 68727060930637) (lf 68727060930637)) (lf 3342667))) (node (node (node (lf 13355786375) (lf 11678277678) (lf 13355786375) (lf 13355786375)) (node (lf 1908921) (lf 119860189937716) (lf 1908921) (lf 1908921)) (node (lf 120410953375891) (lf 1044943978019749958) (lf 120410953375891) (lf 120410953375891)) (lf 9150697582724241866934)) (node (node (lf 9731956871) (lf 109960827076624) (lf 9731956871) (lf 9731956871)) (node (lf 65424633258023) (lf 1008923970718318668) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057741) (lf 6789140486433576091660) (lf 68725987057741) (lf 68725987057741)) (lf 2023615)) (node (node (lf 1677910025) (lf 136349911810076) (lf 1677910025) (lf 1677910025)) (node (lf 106115557187741) (lf 891817738975625228) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876133) (lf 8707691955289546227748) (lf 1876133) (lf 1876133)) (lf 3309861)) (node (node (lf 1237135) (lf 138550948364346) (lf 1237135) (lf 1237135)) (node (lf 13490512009) (lf 1004423674591936554) (lf 13490512009) (lf 13490512009)) (node (lf 7449731119) (lf 8560172053591711318066) (lf 7449731119) (lf 7449731119)) (lf 3539291))) (node (node (node (lf 84122371432583) (lf 15033172003) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053944578863022218) (lf 109963377213494) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1108007568553951430) (lf 1044957723190165586) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980599003)) (node (node (lf 1224996691971784712) (lf 13423018008) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35737953558553) (lf 9150593986731289870426) (lf 35737953558553) (lf 35737953558553)) (node (lf 794719) (lf 6936777489418304241676) (lf 794719) (lf 794719)) (lf 17249050865)) (node (node (lf 10537361547) (lf 1008892084881031196) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 1062972117002059788) (lf 1564859) (lf 1564859)) (node (lf 1908841) (lf 8707908128071660404772) (lf 1908841) (lf 1908841)) (lf 3277107)) (node (node (lf 10805813393) (lf 16913072252) (lf 10805813393) (lf 10805813393)) (node (lf 129206509461643) (lf 945860937054306354) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194349) (lf 8707755016679445807160) (lf 16175194349) (lf 16175194349)) (lf 3342697))))) (node (node (node (node (node (lf 90117) (lf 3342701) (lf 90117) (lf 90117)) (node (lf 15100813465) (lf 16107044940) (lf 15100813465) (lf 15100813465)) (node (lf 8634058124478159274122) (lf 860290895269298232) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177961) (lf 8707854095871248138296) (lf 16175177961) (lf 16175177961))) (node (node (lf 10268844169) (lf 16644333688) (lf 10268844169) (lf 10268844169)) (node (lf 11142328850567594852366) (lf 900825491073138746) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 794711) (lf 1062970471157170268) (lf 794711) (lf 794711)) (lf 16846250171)) (node (node (lf 9731940489) (lf 123155503644696) (lf 9731940489) (lf 9731940489)) (node (lf 66524279119897) (lf 630578720997998600) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827035) (lf 7305739392490930634764) (lf 1827035) (lf 1827035)) (lf 17249018049)) (node (node (lf 12550627467) (lf 8043744272225569259548) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705601592) (lf 1004400584444756004) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1621361844068098148) (lf 8707691956389057855526) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3424567))) (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 1315106070263537698) (lf 136355548954736) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 12322920488879339913230) (lf 882808887433527356) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1990835) (lf 8707908141265799938108) (lf 1990835) (lf 1990835))) (node (node (lf 13624270987) (lf 684626313297985552) (lf 13624270987) (lf 13624270987)) (node (lf 32439284441139) (lf 8855446067257749012544) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357895706) (lf 8560027915313891016712) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17249050845)) (node (node (lf 12013756563) (lf 900825488791437336) (lf 12013756563) (lf 12013756563)) (node (lf 67623924949035) (lf 1004413776705437704) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 8707745985290935238668) (lf 1990885) (lf 1990885)) (lf 3211529)) (node (node (lf 103914386186381) (lf 12482723892) (lf 103914386186381) (lf 103914386186381)) (node (lf 1728707) (lf 1062972118612672548) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 7231925411090868355114) (lf 16040960235) (lf 16040960235)) (lf 3227973))) (node (node (node (lf 13221601413) (lf 1008913529116033048) (lf 13221601413) (lf 13221601413)) (node (lf 15637733541) (lf 1008908577555300404) (lf 15637733541) (lf 15637733541)) (node (lf 16175079569) (lf 1004423676336767044) (lf 16175079569) (lf 16175079569)) (node (lf 8121147447) (lf 8707854105766852788298) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321394720901) (lf 119856431841296) (lf 86321394720901) (lf 86321394720901)) (node (lf 8929061901273685835922) (lf 1008926176720978010) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 7305793433487435923464) (lf 68725987057755) (lf 68725987057755)) (lf 2105595)) (node (node (lf 10268893331) (lf 10469408796) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311931) (lf 860280996711710732) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 6936741473815424745508) (lf 7315693637) (lf 7315693637)) (lf 3490077)) (node (node (lf 778255) (lf 119858981978166) (lf 778255) (lf 778255)) (node (lf 127008023060679) (lf 1044940128051331110) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429788193594314358860) (lf 8707691962986127622194) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3457359))) (node (node (node (lf 13356032135) (lf 12483584058) (lf 13356032135) (lf 13356032135)) (node (lf 10994520702000933650442) (lf 123151745384500) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8929206034056095482002) (lf 990902975072010314) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16712130745)) (node (node (lf 11745222791) (lf 8043708236831480463376) (lf 11745222791) (lf 11745222791)) (node (lf 100617327796375) (lf 1080987063388209228) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369885) (lf 8560027917512914272268) (lf 8389369885) (lf 8389369885)) (lf 8658067577)) (node (node (lf 10805780617) (lf 900825489059872796) (lf 10805780617) (lf 10805780617)) (node (lf 138551351550138) (lf 1004413776973873164) (lf 138551351550138) (lf 138551351550138)) (node (lf 7047274535) (lf 8560136017098110894116) (lf 7047274535) (lf 7047274535)) (lf 3309863)) (node (node (lf 2214830105) (lf 123158187999296) (lf 2214830105) (lf 2214830105)) (node (lf 1044945627757707400) (lf 860288695843356722) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943791) (lf 7305757431078695960632) (lf 16040943791) (lf 16040943791)) (lf 3490145)))) (node (node (node (node (lf 155659) (lf 3457393) (lf 155659) (lf 155659)) (node (lf 8265006124671490523280) (lf 131955220676686) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 59929625469003) (lf 882806688410271800) (lf 59929625469003) (lf 59929625469003)) (node (lf 1974509) (lf 7748515319844572790844) (lf 1974509) (lf 1974509))) (node (node (lf 1138699) (lf 963877535123947578) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 1135017069743407162) (lf 16040452267) (lf 16040452267)) (node (lf 6510272537) (lf 6051162634893771505672) (lf 6510272537) (lf 6510272537)) (lf 68726792364093)) (node (node (lf 1187981) (lf 8264925054926368129048) (lf 1187981) (lf 1187981)) (node (lf 106115288719513) (lf 860278797419986952) (lf 106115288719513) (lf 106115288719513)) (node (lf 12987084341976450695200) (lf 8560117989505461846028) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3162371)) (node (node (lf 1286173) (lf 9298167905236374257692) (lf 1286173) (lf 1286173)) (node (lf 12953559225) (lf 1004406082002976804) (lf 12953559225) (lf 12953559225)) (node (lf 136905372803301) (lf 8707709970787567370278) (lf 136905372803301) (lf 136905372803301)) (lf 3506491))) (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (node (lf 125355399856260) (lf 109962840342574) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040714439) (lf 990896933999181884) (lf 16040714439) (lf 16040714439)) (node (lf 16846315699) (lf 8117477227315245695044) (lf 16846315699) (lf 16846315699))) (node (node (lf 7453250302387237781643) (lf 900805697044971536) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225878454323) (lf 117661166649420) (lf 63225878454323) (lf 63225878454323)) (node (lf 138003542139083) (lf 6936777487219280986120) (lf 138003542139083) (lf 138003542139083)) (lf 16980484317)) (node (node (lf 10537345157) (lf 9150449835259330035736) (lf 10537345157) (lf 10537345157)) (node (lf 103916399648923) (lf 990866691188293640) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990887) (lf 8560199054298754662412) (lf 1990887) (lf 1990887)) (lf 3178765)) (node (node (lf 14832378013) (lf 13825065012) (lf 14832378013) (lf 14832378013)) (node (lf 109964384813188) (lf 860290894061338662) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040943819) (lf 8560136020396645777450) (lf 16040943819) (lf 16040943819)) (lf 3211591))) (node (node (node (lf 1105927) (lf 109964250284060) (lf 1105927) (lf 1105927)) (node (lf 15637880999) (lf 963875879145439284) (lf 15637880999) (lf 15637880999)) (node (lf 131956429406352) (lf 1062957271447494724) (lf 131956429406352) (lf 131956429406352)) (lf 16712130775)) (node (node (lf 85771571798154) (lf 138548129792016) (lf 85771571798154) (lf 85771571798154)) (node (lf 33538930286629) (lf 1135030264822464608) (lf 33538930286629) (lf 33538930286629)) (node (lf 6241869853) (lf 8560172030501967134728) (lf 6241869853) (lf 6241869853)) (lf 2105535)) (node (node (lf 12282159251) (lf 13423050780) (lf 12282159251) (lf 12282159251)) (node (lf 35738221977629) (lf 828739303625916428) (lf 35738221977629) (lf 35738221977629)) (node (lf 1908965) (lf 7231925407792333471780) (lf 1908965) (lf 1908965)) (lf 3473695)) (node (node (lf 1319055) (lf 138550679928886) (lf 1319055) (lf 1319055)) (node (lf 7896134315035445444742) (lf 860288695306485802) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131957302051044) (lf 8117414167024857743410) (lf 131957302051044) (lf 131957302051044)) (lf 3195219))) (node (node (node (lf 13745036271621) (lf 1638563) (lf 13745036271621) (lf 13745036271621)) (node (lf 102816082649227) (lf 1008926169741606964) (lf 102816082649227) (lf 102816082649227)) (node (lf 761925) (lf 1062960569982378058) (lf 761925) (lf 761925)) (lf 1153058410315186360)) (node (node (lf 1187857) (lf 7084252369413516525592) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 8265105228598277226574) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766813) (lf 6936723446222775697420) (lf 139103053766813) (lf 139103053766813)) (lf 8658034801)) (node (node (lf 1269787) (lf 963880281889751068) (lf 1269787) (lf 1269787)) (node (lf 138551351550108) (lf 990896930777956364) (lf 138551351550108) (lf 138551351550108)) (node (lf 15638257863) (lf 8560172045895129923620) (lf 15638257863) (lf 15638257863)) (lf 3309867)) (node (node (lf 2214797329) (lf 1638476) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233317385855918146) (lf 1004406082942500914) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8855513644349823500462) (lf 8707709980683172020280) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3228003)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 131955757547606) (lf 352291) (lf 352291)) (node (lf 51132458639373) (lf 945860937456959544) (lf 51132458639373) (lf 51132458639373)) (node (lf 2105585) (lf 8117477222917199183932) (lf 2105585) (lf 2105585))) (node (node (lf 5033271307) (lf 131954818441328) (lf 5033271307) (lf 5033271307)) (node (lf 1433745) (lf 8265069188806141919290) (lf 1433745) (lf 1433745)) (node (lf 991257) (lf 7231754255613330292744) (lf 991257) (lf 991257)) (lf 114852675792889672121417788)) (node (node (lf 5570256915) (lf 963853888912785432) (lf 5570256915) (lf 5570256915)) (node (lf 136901614297241) (lf 860288693024784392) (lf 136901614297241) (lf 136901614297241)) (node (lf 843877) (lf 7453331359479384997900) (lf 843877) (lf 843877)) (lf 3285391)) (node (node (lf 10478164982626875817996) (lf 105564793733166) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9445602264933595545760) (lf 891817740586237988) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16712081641) (lf 8560172046994641551398) (lf 16712081641) (lf 16712081641)) (lf 3408193))) (node (node (node (lf 2483134469) (lf 10939924496) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 9150593962542034059310) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15101190345) (lf 891820484734795844) (lf 15101190345) (lf 15101190345)) (node (lf 138555110080740) (lf 8560235113882099269700) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 42333143965709) (lf 9664102416) (lf 42333143965709) (lf 42333143965709)) (node (lf 92487031301390908245950482) (lf 136352864600140) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956933029675210) (lf 7231952413996934955016) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9445872513899808129212)) (node (node (lf 10201743492) (lf 1117002668952191000) (lf 10201743492) (lf 10201743492)) (node (lf 7010609527555859234970) (lf 1062924286098661384) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925315) (lf 8707809035685718540300) (lf 1925315) (lf 1925315)) (lf 3326221)) (node (node (lf 14832607389) (lf 16643981364) (lf 14832607389) (lf 14832607389)) (node (lf 1630279) (lf 891817740720455718) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 8560280135584721895466) (lf 15772246187) (lf 15772246187)) (lf 3162443))) (node (node (node (lf 9597689991) (lf 981891931620196380) (lf 9597689991) (lf 9597689991)) (node (lf 1908901) (lf 1135012667535654964) (lf 1908901) (lf 1908901)) (node (lf 6107619411) (lf 1004418178912763974) (lf 6107619411) (lf 6107619411)) (lf 16577781975)) (node (node (lf 5301739535) (lf 1134986279256490000) (lf 5301739535) (lf 5301739535)) (node (lf 31339772796967) (lf 1008919572671742028) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321741) (lf 8560280116893024223240) (lf 6510321741) (lf 6510321741)) (lf 2056383)) (node (node (lf 14429905047) (lf 119857237147676) (lf 14429905047) (lf 14429905047)) (node (lf 11658900736126696767540) (lf 882810539720867852) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 15906676933) (lf 7748461263454904713252) (lf 15906676933) (lf 15906676933)) (lf 3195173)) (node (node (lf 1269903) (lf 119859250413626) (lf 1269903) (lf 1269903)) (node (lf 13490512069) (lf 1004410480452206634) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 7453367409167124955186) (lf 1957999) (lf 1957999)) (lf 3359067))) (node (node (node (lf 1188963496369373188) (lf 13825761358) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 837765199679471754) (lf 900825490804703286) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 135804116164807) (lf 1004423677276291154) (lf 135804116164807) (lf 135804116164807)) (lf 8255135803)) (node (node (lf 10035172900632860393480) (lf 100065759117336) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558581) (lf 8265123247394833252438) (lf 35737953558581) (lf 35737953558581)) (node (lf 1135030266232520860) (lf 8707610877302113878028) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8657969217)) (node (node (lf 3959644179) (lf 927827290380402716) (lf 3959644179) (lf 3959644179)) (node (lf 516151) (lf 1044912086343999500) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 8707773020082839044132) (lf 16577781959) (lf 16577781959)) (lf 3506479)) (node (node (lf 6509830161) (lf 15034024032) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233317385788735498) (lf 1004410480989077554) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200723052) (lf 8117450199120411656248) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3211625)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 136354072559706) (lf 1400995) (lf 1400995)) (node (lf 12249124504285601153036) (lf 1044940129259290680) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7718199347) (lf 8560235109484052758588) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403029131) (lf 1117015865977405536) (lf 10403029131) (lf 10403029131)) (node (lf 1974417) (lf 1135017070146060352) (lf 1974417) (lf 1974417)) (node (lf 51133398278219) (lf 8707493781512778776584) (lf 51133398278219) (lf 51133398278219)) (lf 16980599005)) (node (node (lf 1466515) (lf 900819991233216536) (lf 1466515) (lf 1466515)) (node (lf 16711622809) (lf 1004410478170505224) (lf 16711622809) (lf 16711622809)) (node (lf 942187) (lf 8707709956493916209164) (lf 942187) (lf 942187)) (lf 3350935)) (node (node (lf 10478164998020239958028) (lf 123156980039726) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 680003) (lf 990896932388569124) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 8560280133385698639910) (lf 7315742795) (lf 7315742795)) (lf 3522881))) (node (node (node (lf 1122437) (lf 10201096216) (lf 1122437) (lf 1122437)) (node (lf 15503646887) (lf 1008906378532012084) (lf 15503646887) (lf 15503646887)) (node (lf 15101190289) (lf 1004413780731969604) (lf 15101190289) (lf 15101190289)) (node (lf 16913416420) (lf 8707908145663846449220) (lf 16913416420) (lf 16913416420))) (node (node (lf 9887797112474236461066) (lf 13422952464) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 837769598262853778) (lf 1008923977697722454) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956382669815962) (lf 7453331357280361742344) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1007727)) (node (node (lf 3691192343) (lf 9150548914451132366872) (lf 3691192343) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 1004392886252634124) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 6936723459416915230756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490065)) (node (node (lf 778273) (lf 13423263798) (lf 778273) (lf 778273)) (node (lf 12027736550504384708614) (lf 1004418176765280294) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314408036) (lf 7305739413381651562546) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3391821))) (node (node (node (lf 11208351879) (lf 1335348) (lf 11208351879) (lf 11208351879)) (node (lf 1908873) (lf 123158724870196) (lf 1908873) (lf 1908873)) (node (lf 1089990970954113218) (lf 1062958376529264710) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 2039929)) (node (node (lf 11745239183) (lf 963880281084444688) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 1135024762163740748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555702301) (lf 6936714439023520940044) (lf 53332555702301) (lf 53332555702301)) (lf 1958111)) (node (node (lf 3825410057) (lf 138548935098396) (lf 3825410057) (lf 3825410057)) (node (lf 139101174472891) (lf 891789698409218060) (lf 139101174472891) (lf 139101174472891)) (node (lf 15369543845) (lf 7231970443788607258660) (lf 15369543845) (lf 15369543845)) (lf 3326245)) (node (node (lf 1564823) (lf 13423345728) (lf 1564823) (lf 1564823)) (node (lf 128106595147913) (lf 1044940128319766570) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194347) (lf 8707746006181656166450) (lf 16175194347) (lf 16175194347)) (lf 3318163))) (node (node (node (lf 10268778631) (lf 15033720928) (lf 10268778631) (lf 10268778631)) (node (lf 8633913991695749628042) (lf 963880283634581558) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 999917328870719638) (lf 1062964968028889170) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980598971)) (node (node (lf 1224996691971768328) (lf 10201169944) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 66524816023607) (lf 9150666047623862812768) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 7231925394598193938444) (lf 778331) (lf 778331)) (lf 17249050849)) (node (node (lf 12550643867) (lf 1116978477548535836) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 860278799299035172) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860044900) (lf 6936777503711955402790) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3375413)) (node (node (lf 12953329821) (lf 13825065036) (lf 12953329821) (lf 12953329821)) (node (lf 1053962173398212802) (lf 990896933328093234) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194349) (lf 8117477220718175928376) (lf 16175194349) (lf 16175194349)) (lf 3178861))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 12953329809) (lf 16643981388) (lf 12953329809) (lf 12953329809)) (node (lf 51132458688581) (lf 1004406083345154104) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177961) (lf 8707908139066776682552) (lf 16175177961) (lf 16175177961))) (node (node (lf 13490069641) (lf 16644595832) (lf 13490069641) (lf 13490069641)) (node (lf 11142328850567594819598) (lf 109963645648954) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 991319) (lf 1062970465587028060) (lf 991319) (lf 991319)) (lf 16846119099)) (node (node (lf 9731940489) (lf 131951596797976) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023577) (lf 1004379691844468744) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827031) (lf 7453313345080875483148) (lf 1827031) (lf 1827031)) (lf 17248952545)) (node (node (lf 14698111115) (lf 8265123215508996046876) (lf 14698111115) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 860288694903832612) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136905372803303) (lf 7231970444888118886438) (lf 136905372803303) (lf 136905372803303)) (lf 3277113))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 1315106069256880132) (lf 138554572243056) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893198023) (lf 891817742196850748) (lf 13893198023) (lf 13893198023)) (node (lf 16577880275) (lf 7453376426261984362564) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476885643) (lf 8264825971336519286800) (lf 11476885643) (lf 11476885643)) (node (lf 30240126951443) (lf 9150593972437638709312) (lf 30240126951443) (lf 30240126951443)) (node (lf 121510733439179) (lf 8707601867903835865096) (lf 121510733439179) (lf 121510733439179)) (lf 17249050813)) (node (node (lf 14161240211) (lf 864774696439644184) (lf 14161240211) (lf 14161240211)) (node (lf 67623924883483) (lf 945860934235734024) (lf 67623924883483) (lf 67623924883483)) (node (lf 1876163) (lf 8707754992490189996044) (lf 1876163) (lf 1876163)) (lf 3227913)) (node (node (lf 121508719730843) (lf 12885426228) (lf 121508719730843) (lf 121508719730843)) (node (lf 1613893) (lf 860280998456541222) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 6936804527508742930474) (lf 16846266603) (lf 16846266603)) (lf 3293509))) (node (node (node (lf 1351813) (lf 1116999920173121560) (lf 1351813) (lf 1351813)) (node (lf 1515687) (lf 109964048203828) (lf 1515687) (lf 1515687)) (node (lf 131956429406408) (lf 1044942878508122180) (lf 131956429406408) (lf 131956429406408)) (node (lf 7986896951) (lf 8707908148962381332554) (lf 7986896951) (lf 7986896951))) (node (node (lf 702640716170477700) (lf 123154966773776) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538930286643) (lf 1117012567778066522) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332555816989) (lf 7453367386077380771848) (lf 53332555816989) (lf 53332555816989)) (lf 2105591)) (node (node (lf 10268893319) (lf 100066027552796) (lf 10268893319) (lf 10268893319)) (node (lf 33539064504349) (lf 765688908842614796) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315693605) (lf 8560054952304818077732) (lf 7315693605) (lf 7315693605)) (lf 3522845)) (node (node (lf 86441664369572614215221262) (lf 123157516910646) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118210990497927) (lf 1062954526560845862) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104396091627) (lf 7231970451485188653106) (lf 139104396091627) (lf 139104396091627)) (lf 3490127))) (node (node (node (lf 7305658333200028598407) (lf 12482797626) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736881380318601250) (lf 138546787221556) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 761939) (lf 1004423676739420234) (lf 761939) (lf 761939)) (lf 17249018089)) (node (node (lf 13892706439) (lf 8043744265628499492880) (lf 13892706439) (lf 13892706439)) (node (lf 135801968418983) (lf 1117015860944044108) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718491165) (lf 8707601870102859120652) (lf 68725718491165) (lf 68725718491165)) (lf 8658067569)) (node (node (lf 12416458905) (lf 8043645193033766928412) (lf 12416458905) (lf 12416458905)) (node (lf 1135012671898730652) (lf 945860934504169484) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6912794663) (lf 8707709969688055742500) (lf 6912794663) (lf 6912794663)) (lf 3326247)) (node (node (lf 2214830097) (lf 131954281152576) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 1004403883919212594) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 7453331383668640809016) (lf 16040911055) (lf 16040911055)) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 136353267253326) (lf 1335331) (lf 1335331)) (node (lf 51132458688525) (lf 1004410481391730744) (lf 51132458688525) (lf 51132458688525)) (node (lf 17248952553) (lf 8117450201319434911804) (lf 17248952553) (lf 17248952553))) (node (node (lf 1006739467) (lf 13423108172) (lf 1006739467) (lf 1006739467)) (node (lf 16040452239) (lf 927843783054819386) (lf 16040452239) (lf 16040452239)) (node (lf 8120885273) (lf 6567671468958578475016) (lf 8120885273) (lf 8120885273)) (lf 14020102025499227553884)) (node (node (lf 1187977) (lf 819738698689445912) (lf 1187977) (lf 1187977)) (node (lf 136902151184567) (lf 860280996443275272) (lf 136902151184567) (lf 136902151184567)) (node (lf 17248821469) (lf 8707691942095406694412) (lf 17248821469) (lf 17248821469)) (lf 3187075)) (node (node (lf 33537051025421) (lf 11677368366) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953559201) (lf 882810541331480612) (lf 12953559201) (lf 12953559201)) (node (lf 16712016101) (lf 7305793449980110340134) (lf 16712016101) (lf 16712016101)) (lf 3277117))) (node (node (node (lf 872488965) (lf 3539327) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 927851486078681134) (lf 1368103) (lf 1368103)) (node (lf 13893165199) (lf 1044940129527726140) (lf 13893165199) (lf 13893165199)) (node (lf 16309182643) (lf 8560199085085080240196) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155085) (lf 8264843985735028801552) (lf 1155085) (lf 1155085)) (node (lf 32439284424723) (lf 119860189937740) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510733373595) (lf 7231925392399170682888) (lf 121510733373595) (lf 121510733373595)) (lf 16980484285)) (node (node (lf 85772108710020) (lf 9298023787849274884120) (lf 85772108710020) (lf 85772108710020)) (node (lf 103916399583387) (lf 1004423672310235144) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892547) (lf 8707773006888699510796) (lf 1892547) (lf 1892547)) (lf 3195149)) (node (node (lf 121506840682637) (lf 14630469684) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026930679425286276) (lf 882810541465698342) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943787) (lf 8117450191423830261802) (lf 16040943787) (lf 16040943787)) (lf 3227975))) (node (node (node (lf 2617319431) (lf 107212853313564) (lf 2617319431) (lf 2617319431)) (node (lf 15637733513) (lf 981890277923356724) (lf 15637733513) (lf 15637733513)) (node (lf 1080987069697294480) (lf 1062972120760156228) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 16712130743)) (node (node (lf 85771370446980) (lf 864770297587728400) (lf 85771370446980) (lf 85771370446980)) (node (lf 1387141674337476658) (lf 1135043458961997944) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 68725718605901) (lf 8707745983091911983112) (lf 68725718605901) (lf 68725718605901)) (lf 2056439)) (node (node (lf 14429642899) (lf 10469605404) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311925) (lf 860290892316508172) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638241477) (lf 6936804524210208047140) (lf 15638241477) (lf 15638241477)) (lf 3490079)) (node (node (lf 1564833) (lf 105565599039546) (lf 1564833) (lf 1564833)) (node (lf 8486430125394151096454) (lf 1004406082405629994) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 138554573168874) (lf 8560136024794692288562) (lf 138554573168874) (lf 138554573168874)) (lf 3227987))) (node (node (node (lf 9739988966106397196292) (lf 1638595) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129205167055019) (lf 1080987063388209204) (lf 129205167055019) (lf 129205167055019)) (node (lf 1761367) (lf 1062972121162809418) (lf 1761367) (lf 1761367)) (lf 2056315)) (node (node (lf 9346855575561) (lf 8264843990133075312664) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651826838) (lf 9298122896727891165262) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218653) (lf 7231871351402665394188) (lf 139103322218653) (lf 139103322218653)) (lf 8658034785)) (node (node (lf 1946378259) (lf 981894680399265820) (lf 1946378259) (lf 1946378259)) (node (lf 1564735) (lf 990868890211549196) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 8707745998485074772004) (lf 15638257831) (lf 15638257831)) (lf 3326251)) (node (node (lf 4362346521) (lf 13826064462) (lf 4362346521) (lf 4362346521)) (node (lf 99739700883462732043010058) (lf 882803388063408178) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 7305793459875714990136) (lf 1974385) (lf 1974385)) (lf 3309923)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 136353804124246) (lf 417827) (lf 417827)) (node (lf 59928551661581) (lf 1004418177973239864) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 8560199080687033729084) (lf 1990771) (lf 1990771))) (node (node (lf 2885902347) (lf 123156241842252) (lf 2885902347) (lf 2885902347)) (node (lf 1974447) (lf 109964048302144) (lf 1974447) (lf 1974447)) (node (lf 8120967193) (lf 7453115184498247565320) (lf 8120967193) (lf 8120967193)) (lf 14020088513050138345532)) (node (node (lf 5570453523) (lf 1008889885857579032) (lf 5570453523) (lf 5570453523)) (node (lf 12953526425) (lf 860290892048072712) (lf 12953526425) (lf 12953526425)) (node (lf 876645) (lf 7748479264659274694668) (lf 876645) (lf 876645)) (lf 3293443)) (node (node (lf 10478164998020239958042) (lf 13423198254) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 565315) (lf 909832139095752740) (lf 565315) (lf 565315)) (node (lf 16712016073) (lf 8707745999584586399782) (lf 16712016073) (lf 16712016073)) (lf 3440961))) (node (node (node (lf 4630618117) (lf 878287699444989976) (lf 4630618117) (lf 4630618117)) (node (lf 12282355879) (lf 864791188308672564) (lf 12282355879) (lf 12282355879)) (node (lf 16174932169) (lf 1004411581708681284) (lf 16174932169) (lf 16174932169)) (node (lf 138555110080740) (lf 8707809066472044118084) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 42333143932933) (lf 100065222246416) (lf 42333143932933) (lf 42333143932933)) (node (lf 92487031319405306755432466) (lf 138551887888460) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8191345281055680184474) (lf 8117396129536604045320) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1056891)) (node (node (lf 10470178948) (lf 1008889885857775640) (lf 10470178948) (lf 10470178948)) (node (lf 9224227824150620029098) (lf 1062972116733624328) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925283) (lf 8560280119092047478796) (lf 1925283) (lf 1925283)) (lf 3375377)) (node (node (lf 8117414157133615939724) (lf 16912449588) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027736550504854511682) (lf 909832139229970470) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9224444023324234301610) (lf 8707908131370195288106) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195211))) (node (node (node (lf 10134560903) (lf 1080971123422527516) (lf 10134560903) (lf 10134560903)) (node (lf 15637717129) (lf 13422395444) (lf 15637717129) (lf 15637717129)) (node (lf 63227757748243) (lf 990900776048754758) (lf 63227757748243) (lf 63227757748243)) (lf 16577781943)) (node (node (lf 5301985295) (lf 864770298393133072) (lf 5301985295) (lf 5301985295)) (node (lf 31339772698647) (lf 1135020364117164108) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389402717) (lf 8707854069482969071624) (lf 8389402717) (lf 8389402717)) (lf 2023663)) (node (node (lf 7896026202252887867526) (lf 123155772080156) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11658900736126696767516) (lf 882782499154460684) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 15906676901) (lf 8117396144929766834212) (lf 15906676901) (lf 15906676901)) (lf 3227941)) (node (node (lf 1564827) (lf 123157785346106) (lf 1564827) (lf 1564827)) (node (lf 110514274869385) (lf 891817740988891178) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584211023) (lf 7748515314347014651954) (lf 7584211023) (lf 7584211023)) (lf 3391835))) (node (node (node (lf 1188963496839159814) (lf 14362632278) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1053944579064422562) (lf 8265006136212335362102) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 118211661586583) (lf 1044950575089516626) (lf 118211661586583) (lf 118211661586583)) (lf 16980599027)) (node (node (lf 1224988445433233416) (lf 102264782405656) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339772813337) (lf 9150593984532266614870) (lf 31339772813337) (lf 31339772813337)) (node (lf 138553297944732) (lf 8560054939110678544396) (lf 138553297944732) (lf 138553297944732)) (lf 8657838145)) (node (node (lf 6107389979) (lf 963856087936237596) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 1062954524816015372) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 8560235096289913225252) (lf 16577781927) (lf 16577781927)) (lf 3162419)) (node (node (lf 6510092321) (lf 16107765872) (lf 6510092321) (lf 6510092321)) (node (lf 129207314800843) (lf 891817741525762098) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723048) (lf 8560172056890246201400) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3228009)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 131956428636256) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 1062954527768805432) (lf 1695823) (lf 1695823)) (node (lf 2023667) (lf 8707809062073997606972) (lf 2023667) (lf 2023667))) (node (node (lf 11476770955) (lf 5756068777307456864272) (lf 11476770955) (lf 11476770955)) (node (lf 16174817425) (lf 1008911876090331200) (lf 16174817425) (lf 16174817425)) (node (lf 67626206978123) (lf 6789140484234552836104) (lf 67626206978123) (lf 67626206978123)) (lf 16980598973)) (node (node (lf 1728659) (lf 7896026202248525037592) (lf 1728659) (lf 1728659)) (node (lf 1116998273120780440) (lf 891817738707189768) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 106994141370981130044981282) (lf 7453367388276404027404) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3482023)) (node (node (lf 10537361549) (lf 136351119769646) (lf 10537361549) (lf 10537361549)) (node (lf 1614019) (lf 1004423674189283364) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 8707854085975643488294) (lf 7315742763) (lf 7315742763)) (lf 3547567))) (node (node (node (lf 11074084997) (lf 13087473688) (lf 11074084997) (lf 11074084997)) (node (lf 15503515783) (lf 1116992771199516724) (lf 15503515783) (lf 15503515783)) (node (lf 16175079625) (lf 945863680263340100) (lf 16175079625) (lf 16175079625)) (node (lf 16913465572) (lf 8707908146763358076998) (lf 16913465572) (lf 16913465572))) (node (node (lf 9887797112474035109892) (lf 9664299024) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1089973376620322978) (lf 1080981571735781462) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1810525) (lf 7748479262460251439112) (lf 1810525) (lf 1810525)) (lf 1007711)) (node (node (lf 5838675991) (lf 8265123213309972791320) (lf 5838675991) (lf 5838675991)) (node (lf 1548349) (lf 860278797688422412) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 7231871364596804927524) (lf 7315726437) (lf 7315726437)) (lf 3522833)) (node (node (lf 221207) (lf 12214435894) (lf 221207) (lf 221207)) (node (lf 98531217821735768159698950) (lf 990896932522786854) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429734148749317144652) (lf 7748461271151486107698) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3539277))) (node (node (node (lf 13355835527) (lf 548916) (lf 13355835527) (lf 13355835527)) (node (lf 1044936279761125512) (lf 138551887888436) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 981902380672499858) (lf 1062972120894373958) (lf 981902380672499858) (lf 981902380672499858)) (lf 8121147497)) (node (node (lf 13892722831) (lf 1008916277358231568) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957911) (lf 1008926169741606988) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057693) (lf 7231862344203410636812) (lf 68725987057693) (lf 68725987057693)) (lf 1958079)) (node (node (lf 10268893321) (lf 900815593455075356) (lf 10268893321) (lf 10268893321)) (node (lf 139100906021021) (lf 1004411577950584844) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 7305757420083579682852) (lf 1892455) (lf 1892455)) (lf 3162407)) (node (node (lf 1826967) (lf 12885524544) (lf 1826967) (lf 1826967)) (node (lf 15638012101) (lf 1062954526829281322) (lf 15638012101) (lf 15638012101)) (node (lf 16175194343) (lf 8117513246216660074546) (lf 16175194343) (lf 16175194343)) (lf 3375457))) (node (node (node (lf 13490004103) (lf 15033172035) (lf 13490004103) (lf 13490004103)) (node (lf 1433647) (lf 1008916279908368438) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951382) (lf 1062972121699680338) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16846315739)) (node (node (lf 9731956877) (lf 113259898847256) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136281) (lf 105012488036360) (lf 66524279136281) (lf 66524279136281)) (node (lf 778327) (lf 8560090967907697573900) (lf 778327) (lf 778327)) (lf 17249050817)) (node (node (lf 14698127515) (lf 1134992876326453276) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 860280998322323492) (lf 1564847) (lf 1564847)) (node (lf 1621357445551800420) (lf 7231925408891845099558) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3424565)) (node (node (lf 15100813469) (lf 14362001484) (lf 15100813469) (lf 15100813469)) (node (lf 981897982089117834) (lf 1044940128856637490) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194345) (lf 8707773031077955321912) (lf 16175194345) (lf 16175194345)) (lf 3195245))))) (node (node (node (node (node (lf 90119) (lf 3375473) (lf 90119) (lf 90119)) (node (lf 15100813457) (lf 16912449612) (lf 15100813457) (lf 15100813457)) (node (lf 59928551710789) (lf 882806686598291512) (lf 59928551710789) (lf 59928551710789)) (node (lf 17248952557) (lf 7305793462074738245692) (lf 17248952557) (lf 17248952557))) (node (node (lf 13490135177) (lf 16912769148) (lf 13490135177) (lf 13490135177)) (node (lf 11745452199) (lf 963880283903017018) (lf 11745452199) (lf 11745452199)) (node (lf 712729) (lf 1062972122370768988) (lf 712729) (lf 712729)) (lf 9298289549712696230074)) (node (node (lf 10805715085) (lf 136349643374616) (lf 10805715085) (lf 10805715085)) (node (lf 11511308769138242404376) (lf 860277697908342792) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1827023) (lf 7748461250260765179916) (lf 1827023) (lf 1827023)) (lf 17248952513)) (node (node (lf 14698373275) (lf 9150566931048665137180) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705601568) (lf 1004403882979688484) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16712016103) (lf 7748479278952925855782) (lf 16712016103) (lf 16712016103)) (lf 3359035))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 10773348927598900822020) (lf 138555109113976) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16040714443) (lf 909830485197799484) (lf 16040714443) (lf 16040714443)) (node (lf 16577880243) (lf 8560181070686570725444) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624369291) (lf 85771570872336) (lf 13624369291) (lf 13624369291)) (node (lf 63225610018867) (lf 9298167925027583557696) (lf 63225610018867) (lf 63225610018867)) (node (lf 138003542139091) (lf 6936723444023752441864) (lf 138003542139091) (lf 138003542139091)) (lf 141304224653533)) (node (node (lf 14161436819) (lf 7896071238244798824472) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 945830694914506760) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 7748542315054057996300) (lf 1876131) (lf 1876131)) (lf 3293449)) (node (node (lf 10805813389) (lf 1638452) (lf 10805813389) (lf 10805813389)) (node (lf 11953940561512599404548) (lf 860285396503117862) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906726091) (lf 7231952432688632627242) (lf 15906726091) (lf 15906726091)) (lf 3342661))) (node (node (node (lf 1613957) (lf 10940022812) (lf 1613957) (lf 1613957)) (node (lf 1368201) (lf 105558217064500) (lf 1368201) (lf 1368201)) (node (lf 123159128375440) (lf 1044942872669577284) (lf 123159128375440) (lf 123159128375440)) (node (lf 16712130803) (lf 8707908153360427843666) (lf 16712130803) (lf 16712130803))) (node (node (lf 702640716170477700) (lf 131951059927056) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339638579237) (lf 1080987069293920352) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241869901) (lf 7748515291257270468616) (lf 6241869901) (lf 6241869901)) (lf 2105583)) (node (node (lf 12282175639) (lf 102265050841116) (lf 12282175639) (lf 12282175639)) (node (lf 68723570860085) (lf 860285394758287372) (lf 68723570860085) (lf 68723570860085)) (node (lf 6778560549) (lf 6789203550022498926628) (lf 6778560549) (lf 6778560549)) (lf 3359007)) (node (node (lf 1319067) (lf 131953610063926) (lf 1319067) (lf 1319067)) (node (lf 127008023109831) (lf 1062972118746890278) (lf 127008023109831) (lf 127008023109831)) (node (lf 1135039063399416036) (lf 7305757427780161077298) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3539279))) (node (node (node (lf 1122313) (lf 12886237248) (lf 1122313) (lf 1122313)) (node (lf 10994736874783047434250) (lf 1008919572671742004) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 680005) (lf 1044946177043005514) (lf 680005) (lf 680005)) (lf 17249018041)) (node (node (lf 13892968591) (lf 8265123208911926280208) (lf 13892968591) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 1135030259721961548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218715) (lf 6567788564747913576460) (lf 139103322218715) (lf 139103322218715)) (lf 8658067553)) (node (node (lf 12416393353) (lf 8265006121918684200988) (lf 12416393353) (lf 12416393353)) (node (lf 1135012671898730652) (lf 945832893937762316) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040927463) (lf 7453367401470543560740) (lf 16040927463) (lf 16040927463)) (lf 3162411)) (node (node (lf 4362346525) (lf 136352327729216) (lf 4362346525) (lf 4362346525)) (node (lf 50033081294923) (lf 860290894866645042) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911023) (lf 7748479288848530505784) (lf 16040911023) (lf 16040911023)) (lf 3539297)))) (node (node (node (node (lf 1106053) (lf 3506545) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 138552290541646) (lf 303139) (lf 303139)) (node (lf 59928551710733) (lf 909832140437930040) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248952553) (lf 8560172059089269456956) (lf 17248952553) (lf 17248952553))) (node (node (lf 1812045835) (lf 117661167542358) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 963872580610654266) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 991329) (lf 6789032397843495747592) (lf 991329) (lf 991329)) (lf 14020102025499227553852)) (node (node (lf 1319057) (lf 864774695634239512) (lf 1319057) (lf 1319057)) (node (lf 12416639129) (lf 860285394489851912) (lf 12416639129) (lf 12416639129)) (node (lf 15101304993) (lf 7231970430594467725324) (lf 15101304993) (lf 15101304993)) (lf 3195139)) (node (node (lf 51129237069837) (lf 100067235512366) (lf 51129237069837) (lf 51129237069837)) (node (lf 17248559293) (lf 882795693293994020) (lf 17248559293) (lf 17248559293)) (node (lf 15638241481) (lf 7453367402570055188518) (lf 15638241481) (lf 15638241481)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 1335363) (lf 2483101701) (lf 2483101701)) (node (lf 30239724199943) (lf 1008916279371497518) (lf 30239724199943) (lf 30239724199943)) (node (lf 131405532717255) (lf 1062954528037240892) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980582643) (lf 8707773037675025088580) (lf 16980582643) (lf 16980582643))) (node (node (lf 15944059559947) (lf 8855139796094808195088) (lf 15944059559947) (lf 15944059559947)) (node (lf 92484965266054652776169490) (lf 123158724870220) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 138003407855819) (lf 8707664918298619166728) (lf 138003407855819) (lf 138003407855819)) (lf 16980353213)) (node (node (lf 85772108710020) (lf 963880281621315608) (lf 85772108710020) (lf 85772108710020)) (node (lf 138001394393259) (lf 1044940126038065160) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 8117513225325939146764) (lf 1892515) (lf 1892515)) (lf 3244301)) (node (node (lf 12684861581) (lf 15033172020) (lf 12684861581) (lf 12684861581)) (node (lf 1026930679425286276) (lf 882796792805621798) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846250187) (lf 8560172049193664806954) (lf 16846250187) (lf 16846250187)) (lf 3293511))) (node (node (node (lf 4764803079) (lf 927848736091652124) (lf 4764803079) (lf 4764803079)) (node (lf 1515685) (lf 1008911876090232884) (lf 1515685) (lf 1515685)) (node (lf 131956429357200) (lf 1004413780866187334) (lf 131956429357200) (lf 131956429357200)) (lf 16577880279)) (node (node (lf 85771571798148) (lf 109960826880016) (lf 85771571798148) (lf 85771571798148)) (node (lf 1387141674337476644) (lf 963883575726948428) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 51133398229021) (lf 8560199052099731406856) (lf 51133398229021) (lf 51133398229021)) (lf 2056431)) (node (node (lf 12282159239) (lf 113260167282716) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311901) (lf 846753702135431180) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241445) (lf 7231952429390097743908) (lf 15638241445) (lf 15638241445)) (lf 3522847)) (node (node (lf 1826977) (lf 13423296570) (lf 1826977) (lf 1826977)) (node (lf 8486466154191170060422) (lf 882810541734133802) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 138554371817700) (lf 8707709977384637136946) (lf 138554371817700) (lf 138554371817700)) (lf 3178841))) (node (node (node (lf 9739988966106397196292) (lf 622627) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129204361715851) (lf 1135030259721961524) (lf 129204361715851) (lf 129204361715851)) (node (lf 5839151175) (lf 990907379560972370) (lf 5839151175) (lf 5839151175)) (lf 8389615707)) (node (node (lf 18143082815497) (lf 95667712540696) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653868811560468630) (lf 8265123242996786741326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553499295962) (lf 7453232280287582666764) (lf 138553499295962) (lf 138553499295962)) (lf 8658034753)) (node (node (lf 3959660571) (lf 1008916278163537948) (lf 3959660571) (lf 3959660571)) (node (lf 532543) (lf 1004423672578670604) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 8707755005684329529380) (lf 16040911047) (lf 16040911047)) (lf 3359023)) (node (node (lf 6509830169) (lf 14362935382) (lf 6509830169) (lf 6509830169)) (node (lf 99740291179273090748661770) (lf 882810542271004722) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856946281) (lf 7453367412465659838520) (lf 62129856946281) (lf 62129856946281)) (lf 3342691)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 138552827412566) (lf 1351843) (lf 1351843)) (node (lf 59929625468941) (lf 990896933730746424) (lf 59929625468941) (lf 59929625468941)) (node (lf 7986896947) (lf 8707773033276978577468) (lf 7986896947) (lf 7986896947))) (node (node (lf 5033517067) (lf 1008923977362178134) (lf 5033517067) (lf 5033517067)) (node (lf 1581201) (lf 1008916280579457088) (lf 1581201) (lf 1581201)) (node (lf 1549304248956272664) (lf 8117197971152999383048) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 14020102025498287898684)) (node (node (lf 1237139) (lf 1116976278525083672) (lf 1237139) (lf 1237139)) (node (lf 16711688377) (lf 882810539452432392) (lf 16711688377) (lf 16711688377)) (node (lf 942181) (lf 8117414146134136815628) (lf 942181) (lf 942181)) (lf 3318163)) (node (node (lf 85837127663781805736280076) (lf 11677564974) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 945860936114782244) (lf 581699) (lf 581699)) (node (lf 9150666052579048063176) (lf 8707755006783841157158) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473729))) (node (node (node (lf 4630814725) (lf 10200834072) (lf 4630814725) (lf 4630814725)) (node (lf 11745419399) (lf 109963377033268) (lf 11745419399) (lf 11745419399)) (node (lf 13893181585) (lf 909834889686761540) (lf 13893181585) (lf 13893181585)) (node (lf 16913465586) (lf 8560280149878373056580) (lf 16913465586) (lf 16913465586))) (node (node (lf 9887580933094851559428) (lf 102264245534736) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816619585683) (lf 963883583377424462) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675162) (lf 8707691939896383438856) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056879)) (node (node (lf 10470228100) (lf 8265069170114444247064) (lf 10470228100) (lf 10470228100)) (node (lf 9224227824150620029082) (lf 860277698176778252) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990851) (lf 8707854071681992327180) (lf 1990851) (lf 1990851)) (lf 3408145)) (node (node (lf 270363) (lf 102266795671606) (lf 270363) (lf 270363)) (node (lf 12027664488512300269574) (lf 909818390569893926) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1941613) (lf 6936804531906789441586) (lf 1941613) (lf 1941613)) (lf 3244363))) (node (node (node (lf 11208302727) (lf 1116999920441557020) (lf 11208302727) (lf 11208302727)) (node (lf 1515657) (lf 117661166649396) (lf 1515657) (lf 1515657)) (node (lf 102158438020456222074355730) (lf 1004423676470984774) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16577650871)) (node (node (lf 9731956875) (lf 8265006115321614434320) (lf 9731956875) (lf 9731956875)) (node (lf 30239992635415) (lf 981902372551442508) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321693) (lf 8707908112678497615880) (lf 6510321693) (lf 6510321693)) (lf 2023647)) (node (node (lf 1253401) (lf 131951865233436) (lf 1253401) (lf 1253401)) (node (lf 11658900736126696718364) (lf 1004410478438940684) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1876165) (lf 8560118002699601379364) (lf 1876165) (lf 1876165)) (lf 3260709)) (node (node (lf 1826971) (lf 131953878499386) (lf 1826971) (lf 1826971)) (node (lf 15638012103) (lf 909820589593149482) (lf 15638012103) (lf 15638012103)) (node (lf 7584210991) (lf 8117450195821876772914) (lf 7584210991) (lf 7584210991)) (lf 3490139))) (node (node (node (lf 1188963496839159812) (lf 14631067738) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1053937981793255562) (lf 9150449851752004452406) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 135804116066455) (lf 1044950569250971730) (lf 135804116066455) (lf 135804116066455)) (lf 16980599019)) (node (node (lf 1224996691971784716) (lf 105563317338136) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524279136309) (lf 8855446081551400173658) (lf 66524279136309) (lf 66524279136309)) (node (lf 138553499295900) (lf 6789203536828359393292) (lf 138553499295900) (lf 138553499295900)) (lf 17249050873)) (node (node (lf 10537361555) (lf 981870486714155036) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 1062926485121916940) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 8560280132286187012132) (lf 15503777959) (lf 15503777959)) (lf 3227955)) (node (node (lf 10805813401) (lf 16644636792) (lf 10805813401) (lf 10805813401)) (node (lf 120410416439435) (lf 909824987639660594) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507192107241) (lf 8707746009480191049784) (lf 132507192107241) (lf 132507192107241)) (lf 3309929)))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 136354475212896) (lf 1351717) (lf 1351717)) (node (lf 12322920488879339946054) (lf 1062972119954849848) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2056435) (lf 8560280145480326545468) (lf 2056435) (lf 2056435))) (node (node (lf 13624254603) (lf 83572547584016) (lf 13624254603) (lf 13624254603)) (node (lf 131954281660560) (lf 8265105220901695832128) (lf 131954281660560) (lf 131954281660560)) (node (lf 104575551798932480008470554) (lf 6936714436824497684488) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 139105067180221)) (node (node (lf 12013723795) (lf 8264961083723387158552) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 909832137216704520) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 8117450174931155845132) (lf 1892581) (lf 1892581)) (lf 3383707)) (node (node (lf 12684861595) (lf 138550143057966) (lf 12684861595) (lf 12684861595)) (node (lf 1630403) (lf 1044940127917113380) (lf 1630403) (lf 1630403)) (node (lf 8255266859) (lf 8707908129171172032550) (lf 8255266859) (lf 8255266859)) (lf 3178821))) (node (node (node (lf 13221568645) (lf 963859940656201752) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 864793387331960884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101141137) (lf 1004418178778546244) (lf 15101141137) (lf 15101141137)) (node (lf 2023543) (lf 8707809069770579001418) (lf 2023543) (lf 2023543))) (node (node (lf 9887797112474236461060) (lf 113259361976336) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1089971177395601554) (lf 1117010368754810966) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510321755) (lf 8117414143935113560072) (lf 6510321755) (lf 6510321755)) (lf 909407)) (node (node (lf 3691175955) (lf 9150593950447406153752) (lf 3691175955) (lf 3691175955)) (node (lf 35738222026805) (lf 747674510333100044) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047258181) (lf 7748380198661611896868) (lf 7047258181) (lf 7047258181)) (lf 3375389)) (node (node (lf 221199) (lf 113261912113206) (lf 221199) (lf 221199)) (node (lf 118211393167559) (lf 990883183862710310) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429788193594314408012) (lf 8117396152626348228658) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3359055))) (node (node (node (lf 11208417415) (lf 12215148598) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 113254932774964) (lf 1400875) (lf 1400875)) (node (lf 1089988771729391762) (lf 945866978798223434) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 8121032761)) (node (node (lf 11745222795) (lf 1117002668415320080) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 1117012562409111628) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369933) (lf 7453223273088327909388) (lf 8389369933) (lf 8389369933)) (lf 9445859000902036996286)) (node (node (lf 12416393367) (lf 109961632186396) (lf 12416393367) (lf 12416393367)) (node (lf 139101174472861) (lf 909832137485139980) (lf 139101174472861) (lf 139101174472861)) (node (lf 7449944167) (lf 7748479277853414228004) (lf 7449944167) (lf 7449944167)) (lf 3211559)) (node (node (lf 1564815) (lf 113262583201856) (lf 1564815) (lf 1564815)) (node (lf 13490495625) (lf 1062942977796333610) (lf 13490495625) (lf 13490495625)) (node (lf 16175194319) (lf 8707908135768241799218) (lf 16175194319) (lf 16175194319)) (lf 3408225))) (node (node (node (lf 10268778629) (lf 15033983072) (lf 10268778629) (lf 10268778629)) (node (lf 25841409253391) (lf 1117002670965456950) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108007568553853078) (lf 1044956072647655516) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16846315707)) (node (node (lf 9731956873) (lf 117657945423896) (lf 9731956873) (lf 9731956873)) (node (lf 35737953542169) (lf 105014367084580) (lf 35737953542169) (lf 35737953542169)) (node (lf 778319) (lf 6936804511016068513804) (lf 778319) (lf 778319)) (lf 17249018097)) (node (node (lf 12550627475) (lf 7896134290838605381660) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 1004396186398179364) (lf 1581121) (lf 1581121)) (node (lf 1621361843598311524) (lf 8707664934791293583398) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3506485)) (node (node (lf 10805780625) (lf 14630469708) (lf 10805780625) (lf 10805780625)) (node (lf 1053955576127045770) (lf 1062954527366152242) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194345) (lf 8117513249515194957880) (lf 16175194345) (lf 16175194345)) (lf 3244397))))))
set_option maxRecDepth 524288 in
private def p25790 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdec177445b8746116a19dc37906750cd61bc833486670de4199423f843208fa13cc21b04f10aee10e82ba857f087415f44638746118a22ec3a308b90f3e1cf83ce89031414240447f8a0a11fa23ec50508f90b9e1bd82e68587087416142bd843a0af2160c21d058109ee10d827a87a30e7c1e843cd873e0f321e4c39f07910f2e1cf83ca87ff0e841ff440187421002230c3a308c111e6282847888f7141423d439386ee0e4a288c5010a2112ee28184ba896f140c25b44b58a0612d225cc5030971396e1d08e5a9e370e7c78d42eb86260baa783c3a31e0d34a610d8d289d1314147444eb5843a3ad2748c37b1d2139ce0218e729e57011c7384f298a9618d2793c1b302613c9629586348f0720543c14f238512028413b4f21840605a278fc185026d3c7602b806307c53c6e031857707a1038e07180df00510bae1bd864d028e0baa22fc3a308bd3c560a48f148fcf07a43f381950e8b1e743a244a182ea19cc22984a09e3319ec19a49398926123c24289389e2f17742ed853a88bf18b422f4f158a0a194c1e1847e88bf049c22f4eb78df23adc782853a9e270f8c21283d09e2305c4229849e8b8701042e14f0f8a02080c37d8510866f0de419b4f0d84061442785c59d0122147413387ef0edb1e3c3b64f09823a1182783c5030a0a116a782c5750ae21b7a159c21505653c0e1d1811d08bd3c0633d83369d6f1be475b4eff8dfa0e4a77ec3a308bd3bee2b0804f0afe3be60398e818fee1c9e3ed87268edf3a043b74ef781a20a1219cc379067134de1bc867b067134b60bd81b49a5316cc05482789a3f1b8c348422b842e15641154d1d8a7e15fa2f3c5e70bc614ea528c213012209a251ec3e308560f4251ac48d09162b2248bc917146a347c2038d36946b245c51a84051a4528d620589179a5a34a42088d1c921b24644868917146a0c1451e491785f20bf4528490d9232245c48682fb121d3bd636686c30cd53bce0a4847c9de30de430f8623067538e620684091c713bbe109809704d11e963ed87a48c1f071c0e881688bff183c2ff86de8fd71abc31b47698822104c64d46878a5214ac343476186ee1c2410483928e731bf4359464583e61bc427c85d706ea034418f87dd0fc2209440687470ede208c39c880b1dda0a1407b80f90be617d412f8563009a0244016859d0a7a09a43b587690fb6204c38a87eb0ec2003428e8233027e19140e286c102d619b419c4eed8bae0dd406882829dd71b9433785b9099a1a4c2f98809903620744044ee989f21bc42854ee78a8a167410980911d3e099c73e87509dcb3b3437b86de9dc70e7c283850507a11dd640b87749dc328042dc8a2085b70dcc16d4edf8e461e8275dc36f1d753b7601883a69db7027c1fe4ed982fa05e41fe4ed7904a1dba76ac7df0e8320743a04ed384023b460a481689d9f3a043df4ecd8cee19d429d40cf8b5617aa065c0cb0022033a765c09f07fd3b262d783ff07f6008433e853a9d8f06fc07b4ec58cf213ac3594ec3813e1002760c5490b4e172a75fc4f903ea3aec2858ebd8f321f8e3f287e29d7707d41c4430b828e080418581689d7319cc0ba83269d6f176c36f4eb58c5a049c15f4eb38c3a14ec3248638844f15041134eb18aca01441dd4eaf83fe05a2756ce531d5701c440cc7530e4720643914ea9808206bc09a4ea782160322752c7ff0ea93a8e07580709d431c343cf4e9f841e00cc1144e9d8b3616f274dc0390206032274cc59d0b793a5e1d385c11d2b1e8c3ffc8130ffd1c5e3d287171d271d647294e918cae054c1754e8d81363a32747c7511ca51ece3d988170ea1089601a82130a8e0892746c0190022026408280891d17058c0ae81e09d13195c0a9847c8e571ecc40b872a9d0b198433286de875b010c1d641378cf212da098c137002604c22e1c09d018916fe1d08e848a2b170c28a85be9d0f3a1c0b2812c9d0f39fc0f0815f02593a162d980a907fd3a0e34183349cff046408b81e08ebb39fc3ae4e638a0e17a421843ab873a0eaa3b2c21d1cc51c6e38d87648ff71d8c3d7c7db0f5d1d9e3fd87669d03209440347a9902e1eca386c70d0f5139fe40b87f09cfb205c3b34e7b803e04d21d8c553076139e60a481e08fe715841dc4779805639da388c7110fe51c4e38987788f571c443d54e778ab639a23e6c7b710261f321d7c39d075d39d61ce83b08ff7205c3fd475f90321d7a739c54d073a0f741d64e71873a155c1d84e6f823604d2736c8170eb91dde3bb8e6b90261da2734c2170455399e08e813494ef1f844f0c80d0e7117460a68151005117362e885210b99053e0a7814b005124860a2814300511c7e06880f8870f0dbc1c3471d8bae1bc427d80d103e6142c3ee87e10e3e1c743e987391016128c07b840f0be518f608d82be8c6f18f42918636923324844f0830305ee24624f0c92114ee0bd4495492186020bcc17f89209277124424784831275274e4f0833f13a612fc4ea49e193c212fc4f14e6588ca11ac6f84e638236188c15f4e61839207440da4e5f9cbe37cc2048dfa9cbf10342098dee9cbb07dc0a381689cb705e40be84009cb339646fe84151bdd396620784091bed395e20a8e089cab072c0e981b49a2f345c68d84131c41345e20a84111a2d394e10782249ca3016c02f81e09c9f010c1d84e4d808204d2725c1f50709) (q (ReplayFast.packedGroup 6 0x188478450198bae17ca541ca83148a0d0c5204a83868e0d345414f5583e23d52313c62b0c4d1a4e3388692832f02cc0f28196a02f080c0a485110d8a11fa80ac5a90b8d3e3606a8f8ca027061c34284b6a023035c06c8028a01f1c04804500d9e6a0e22805c16f0ce20c9a804c1fd0a21401e3e3879b02b63aea802c1f31f39400e2ea85f2a0033b8450e4a35926228d455d4fff891e24ca7fec15309013fee3378ebe9ff33fe455f8495125d3fe6244848b1265390e48b880d1c5610547214121824a04840f04ff78b72289a7fac9090b7224127f9c1b51a5a05e413c4ff187be00fa7f7c37902f607827f6c17b06713fae0d48e7e9fd3011c0994fb59f6a0e9a7cac35d1f293cce0fa8f329fcf05ec7804fe58c4618e27f1c1f11dda1bcc76b879107113f860b884cb03293f7e0e98f2306713e663f48f989d8f079439d87431d8d137605984dc9fbb034c26ec1e509ba3f6e53b80f68e971d2c07b4fd9807203127ebc5510c693f5602682329fa716c413c4fd183d213727decfbd03293f3e01d80889f9b1f0c3f04fcb85463ae27e4c11b05753f1e0a9847e9f8b052423f4ebf8dce3afa7e1c01b02593f0603380f89f7f3bdc07c4fbd8e861e2a756c04d0ac63ab27ddc1491c713ee639987a69f6f09a402687150ed53ed62bf8fb38e221e827d8c6d30d653ebe02183b09f170de47c543ab80763adc014403f807e0eaa7d6c573079d3eae0be84e903693ea629085310c713e9e14d85cc9eef3ddc2104fa58a9618e27d1cf351d753e861c381971f3f1d0c3cc4f9d81a603da0bbc17702f200a27cdc17d03691f563108f028e9727843a547c18faa1f027ccc8070be53e5e38485109f2b05ec69b471d82ea19cc38e4f938d8a1b3435948038e66200a7c8c64f0dbd3e3e1f38f8d8bb210827c5c67f066e189e31386de9f1317641414f8783f634b27c2c0451cd13e0e2bf8f818e221d4a7bfc03501793df634183389ef719e427386b29ef303442eb8e969e930d3c7a44f779dee03da7bac0d101ed137626e86e70a153d761a78f5c9ee716a413a4e798a0a39e27b8c6e9070e3dbe3498f6d900a1e4a7b5c12b025200a27b4c1f51e613d4e2eb8f528ffb1c443fe4f538de63d4a7b3c1bf1ea93d967768f639dae1cd27b0c67307ce128a7afc0d50845392e72580f69ebb079c26e8f309eb71a1425d4f5981a23d527abc041018d3d561c38f3501ed3d4e79c8f519e1617ca7a7c7d30e7d1d163a288209e9b051c1764ebf9d7e142a763cec7032d3d2e79a83869e931ba41c34f4782fa12e27a2c5d508413d0e33784a29e833a7c79fcea50b813cf676b82829e77061c34284b89e73079c79bc6f3070d3cd639d87989e671bd41c34f318dea0e1c75ecebd0a153c4e40585f49dab065c76a850a9e2319e425c4f0b8f3620423ecc50b0fc6203a39ec73d0fb13bde3df87349dbb17641424ec983b205a275fc693100a1f7a75bc05300aa0782756c7150e991fbe0e287ee9d2f03dc2f98e4b8e7a204271cc3bf08fd20b606980f89057049c31682c09053003c00d81348c8b0de4322482784323ada412c3a11e2520761098f0a90370e5474b471d89821c7240bc02f1d59205627d8f1090270dbc75f44a189f61282406c40f1c711fce1ba8ef68fcb0e5476e47db872e1fca113c20f044d1f5e1d08ec8855f08541574221841e08821c4c36f07110a0e1ba828284cb084c1324269842609a2133c21304cd0fce1cc83f28e3f07c438f450b89f2142a1dac39707690eee1cb83ba846708441194231842208c2142c37505090fbe1cc83ee8447083c11142638426098a114c20f04510ad610a82b485630854158479d86de392a1c2c36f07090e0e1b7838287030dbc1c043a7872a0e9a1dbc397076d0ee61cb83b8877b0e5c1de44578736115a24fc4fb093d128e27d84a2884313fc21047498f3a1d223cdc79d0f351cf63ce873c838b1f940e247438fca1d0a3e2c7e50f891e3e3f287d68e771f9439d400d8f1e00323adc78f0eb51cce3c787328e531e3c39447158fb61c52398c7db0e61202e406880a8f8720343e14771901a1dc23bec8150ef9201640e881a8fab20743ea47bb903a1eea3f4c8250fd11c6641287188fa720943e947bf904a1efa3c3c8250f0d1e0641287808f1b20143c64785900a1e123dbc8130f6d1cbe409872e8a3b205c28e470b902e1c2a3e4c8170f911b0641486c0904720b436047ef90561b023f6c8270d811fa641186c08a3b1fa428e474f8fde14723a6c7ed0a3907163a681c48e971d2c0e247498e9e07123a3c74903891c663a381c4801b1c6400647158e2a0032387c70f00191c2e385800c9e5f10942014371808e39d2193c371064d107e27f841e884713fc21143ed87320fb21f8c39907e10fae1cc83ea9e47086c79143b1873a0ec278fc5031e3d3c661bc8f18826f140c09b4eff86ee3bfa786c5011e19393e1ce8e4e9de714147794f0186f23c02784c3a31e113cb60f98ee89d771bd475d4eef8b423bba76cc3a11db13b6e1d08eda9d870e847614e9f8a8a3a7a75cc3711d713b2e1d08eca9d630e5c75843ad873a0eb2741c3791d050a3e1be828e8863141c2184273843609ca13bc21b04ed09d610d82748967140c25943a9873a0ea2201c3a108050ff61d083fc87f70e841fd463d843a18f2174c37b05d10bb61bd82ec85df) (ReplayFast.packedGroup 6 0x14c42e34a718a3e14a42e54a418a62173a38bc5510d5618ca02bc71700ae2e345ff871700ae28dc5ac89b3171a2e7c5ff865f17091d36027807280af1c5c5ac904b14e2015c033874d1482076c36c847f07c6295c23787d518e9290602780370aa20dec1bb8c5904521aac3ac87530e4e1c44039902902ae196c18e8639121a188460b846918251d36033874d16b2412c5d28bd5209629046148c2494830de419083e31481015e8258b1d00ae411258ec247165d015e5388b1d006e0e542a8820f0da607541bd837d04521d443ac87530e1a1e9438883a72052196c31b86390d5614ac30a85310c4208fc28e84b70096006402b83b908020fa458f4a71a09630c46228a710ac20dec1bb802f009e08a43ac87530e4e1c44039857f02ae196c486831d181131662b0855104521d4c388857d0afe17b432d8c2b8b8e2fee298863496b331645ac8b8d17de0b241638c21181215443568bfa97eb055c8184b5996b231645c08bf517fe2e12614c6ad20692ffe2a88bfb0d5611ac5cd4bf586f20ddc162901d17112d663a682c90aa22d6481a8bf497f70dec1be863b0c6e14ac11f831b17f3003c00d813297eb119c31d862118512d6635686ab08d630aa3edc6ad0c751d3662c904b16b22ff401b8e530aa21d4c38890290cb618e431b86210d562fe42348bfa8e2f1c5c3a6904b16b22fd462c8b8117fe00dc72987db048e2c3a62cc37906f60df415e82bb0a56006c11f4bf586f20dec7e48bee96b30de41bd8fc917e91d361bc837b1f922ff238bc74d188a2e7c6448037048e2cbc5ac8b71082a1c5c3f24b59806e2d6463384070fca1e9c3ad824504520b1c60d4b59a0963164027803706f60df462d8e53001e1d4411f870d16b1316e04f904b18b2013c01b8e530eb21c9c3d280710fca03ac20880c7036231fa5acc5290aba3b2c20e83b88e9f024405c474d8e9a2d643a78a71848e2c5a3a7c74f048e2cc23a7ca7120ce417c3a7859d18b51d3e53890670e9e185430d9062a0cf091c58f50658e2215f2831c03706f60df41238b251ca61d643d283a708221054594906516011d3e01b8395163a08543a74a71806e0e5458e8215080e166c8318a710e9f41843a74b1da0960dec1be855d0ac208fc02b8b1ca0c7101c82cc03704521d643d283a6a08b091c58e4a7186f20dec15582a714e1316e1238b0c96b31d341238b068e9b412c3a68c3117262d6462d4b958e2e0e9a5acc03720960df41bb8e530eb21d4c39387a50e221f9420a8b59172a17b48224b9586f60df42be85830aba08fc025849300e51d3682d8b8d174241643a68b94a0b300c42b0804f080e0e9c3cf87a70f421c3439490588e9b00c42b0804f072e085482f8b7d0b3a418c3fb874d0afe185430d8b9720ce0e9c3cf87a70e1a1ca41dd848d00e5419e1bd837d082210545cd8b3720cb129404f84610802006c294823ea0c700c42b0804f0f5e1c9c1dd848700e51f6e01887590f4a1f9420a84070fb5416e2b0804f005e416c72950618eb6394a3edc561009e1d443ac87530e1a1c9c38887db00e601c42be81eb01a617bc7bb505f86f20df482ec5b3015209ea82dc7510eb21d4c386872720b31c441dd8073091a15fa82bcf810af941562ce851ca0a714a41ff5051847e003c73a42278a823e0c11348199032394a827c7ab0e1d413638a8758a0970dec1be90498aee018c11f50478032031a822c10b053d410e7cf8194a083056c039503f8c2211122a6c54d06e140f604987590e6202f281bc4250b7d0ed62b083b49d871294761503380b20f3a7b9c0970b420fc25e2c09301792f0e30285cc86cf1abc1b34bbd8aae393a5dcc3dd07512ed6310863297670de41bd81270c5a0b0a5d6c5a70b8d2eae3ff85ba800b000c00282690eee0ad25d4c611053d2e9e1bc837d20652e961bc837d1ee52dee0d78360967b0d044d1491192222dec115c04504552c2e04880bc9223407c5d38911058e0b245d48bab16160c6c3348bc30a8204c40d78b3d0066394c5d2872f0ea92e961bc837d031606cc0d78bbd167a2eb405e808b0122024c5d28bb50b6609ea5d6c4131e562eb2585d01f174e24441648bab058e2ea41bd8377063a059c585802f17661d647298545207a2f125d9d01f174e24441638ba906ee0dec18e8167161600bc39387a517662eb42a38bb89767407c5d38911058e2ea41bb837b063a059c585802f02ae011c2ab9037075d24464888259176540f63568636a07718847d24bb3978615045d98bad006e089c3ac87a517730e9c233846b17722ef408e86211e1212945da8409167a40e60d88e4ca05f1884355863a97672444817902b17861504488837b06ee00bc11387590ea61c9c3888bb30cb60c740ab9036976715fc2b08bb2a06f01cc0278bb387a62eca81ac37906ee0d8a819c09d04e540c632d831ca05f095c585502b8aae0ea2811c561009e0eea488c21f1222408c5d6902b04ba021c01f502b83b60734815902d810e05a2815c54d075140a62b08d1ca04f0df41bb829ea04724445d490231366197c5e1854b0c7218842338bb8a047076c0e681690d961b6412d866a92232ea41bd8377121a408c2ca8910a04b0474099502386f60ddc5d4890d146f1b2c36c866a92230dec1bb8a3712220be45225021821a022280fc37906f63f221b2c18b06c940763568362a037))) (q (q (ReplayFast.packedGroup 6 0xb245f24b998e521ec25bfd0b516ad200628085070c161d3e085844a8567084c29e9054842b0afc19d41d78c161732004c009215e08540eb8009189208ac1598b9d0e9e431c5c8474fa16611a45cc42b3a1a62dfc2ce853d218e2e4401a841510361a2486442158012075c5d185030a0e0fec2908f8483af0024624821503ae0acc400874f216631f2400c5050a0e158c2b090f88e9f140c283820f0a8220043a7859907f5200601985411d1d1de600f812c8e9f0e6c73e851d14a2186c18f90cf1801118e02688168567075c004803318921504281850708c60ff41fd80190a52148477182b31ca6167428085070eb21d5439887ff0e9e43a42de42b3882a0dc40198541041e30d48758c3f072e3a3c2ce8e7d0a3a2d9430d831f219e2fca0ebc009042a434c5f08c4903ae1de42a085030a0e0fec2cc85210a620acc3aa87ff0b821a2431d47798a02140c20b84f117b1075e019854121a6140c283818b03ae06cc5ec84171ca61d6439880bd01160ff20ebc18b0066434c36881d706722f343bc87591d3e0b248678bc88ef31cc486985030a0e0ff41fd808b0a4202f41b8841517a5126e14f8245051d0ace0198778842b42bc004c49b0a06140487880090566103c10a80930b36312429e8bc70d1217044008731017a062c2784bc7a192126a3bcc53d1ca50ace8598c6108ce3cac61d4215806600b401a821517223fc458442158ef243ca004c009005a00cc59a8251174500260048b3521f631b4049839918920acc3cf87a70e521d6c84c8ba3008a43f4088811b0e16085460042b380122cd46368c4921f6024c1cc81dd0dae0acc73690f7174601141278241183e0bb45e3821116be1c2c1698111180241b415f50f7a1f6024c1cc820f0a821c2c72981110eb21c9c87e80471f723132159c751056643ec022824f0482307c5e3821121fe044408d871518021d8c87b50ff8e4243f687d813302ae01ca004cc4900121d4412882b3a1322e8a004ce6d0eea002462481dd0dae095c1238c1f05da2f1c3b2856304660b4c6004009a16631f40ee86d70012095c60f8251048e2e8c1768bc70eca3004163861b05a60aca87dc5050a0e013c02690f998ba3c6c5e350cb8366140428190caa1ef0b4c5af50f58ac615f2879c251163543c686c849aa1df16a413c50618a824182876c62320fd3ee620483a695cb3ee41d3497b92f6131457250eb8a0a141c2b1856117623c6c61a50e981d617b422550e797823c6c62b449b9e56439c24d8c43081242cc63985050a0627fc22989fc8937439c235840d2166140c61f849b13fd439e8598c6118ca11a461d50e5863605a2871c287047d43860198e52a1bf046c160403d8ab200f47344c798a06141c76d4c4998f23cac6244c79a16631e21dcc0510aca0ee286ec10b088d436e223829b08890f56282850707a9304e28f8c1287ab01641ea83caa1b31aac86450d78aa60dc286ac38b06d5118e28285030a0e0ff41fd801f0a62118a869c5030a0e434605485b30805433e08d90cd8c460b02865c6af09e54326280850309dd431e281850707fa0fec00890c58a4239d2861c11b02653e2606a8f88a18306c40654c7988ce31e285fc6f30baa07c485ecf13071142ee37983829e273c4c3cb50b99eda1a4285bc81900ed42d62338b692167188478350b1823a11725aecb5d1e362d02857c5030a0e42b62d383fa9f431bec27690089ecf139405981e50dca0d3c7b38fa0a1571a140c38338a1531bfc33550a7861e0bb27d9cfb30af9429629f8c5a8463014411850a38ad60f32749c7311d2542861948d28a13f19e4259509d8b52173a84dc5a90b9542662a08e52a12f182c2e550958b4e0ffa849c5b308014246049840f0171423e277817d09ed42360be84baa1170c7c16150898ac6013411843ef8126166c1f74ffd8ac2013c1dc4b658b3a29425afc5631fa92d362b0857e8ebf1d7c38743ef881e0fba5a3c415074d1c4e32b8ffc8a2f148428f8425079a00641ff400b806600bc6494005800a145c11187511cfa1dd4005400585620014389875704412d0e5a38b4305922d325a1cb43169b2d341b3846b16d50d9e1bc837703660d9a5a1c547006e08a43a887591cfa1e945af8b4308d6119c5b58b650c4241fc5ba8407074d2d7e1908eef16be11ac2338b6b16ca421e31082af894a3c22005c2b1055e146c0058268a10b151c01b8228a107079c7d050818216032a760c6051d8141fe355907d8aa218ea83dc5510b4e173a83cc343134940be2a8902ea0ef148431c4b9b8642268a5cbcb8d166e01042338b97023a04d423581b1173541d63778388a0e70dec4d04bfb8a422fea838c11d207141be1eb8596a0db148c734506b9cda08c2834c0190191419e009801f018d418e00f8013019129062918a40a097015c116825ca08b18442cb5035845a019c12e50318026006c810501d8216409a752cea50b7931d60388e810af9316e32f857e98b316742cd8bdb20be319a61bc7f10af92d0e5a1905f16bd30c62b0857c9223188477e48b585f222d202bc9110492015a615c03700622c1a539ca7305fa2a625d9cb8117662e5a612c09101262f3c82f8c3680af24441208056982714a42e740579e56015c5ffcbff0a8214fc5c64bff988a151c5cf40579e56015c48847478f061d1a5eac5290b8d2d662a88c2a963b) (ReplayFast.packedGroup 6 0x3ce079850aa367049c230512180a244828d8c039011146be3738422a35b10ac7e24819903201ca8c5c493231546ae00a8021018d451e36786d5228d3ef61518fbca353381468584151be9469e29785350bd546963778384a34704740974ebf8b723afa8d0c623057d2a8e37686ef1545467e0fa81e903de23aa497c92f090a24ca550c4cb154145ce2a59172a33b15bc1e45199840e14427fcc51f233128d67fc8a34a2a3455c8a8519b9252078c4b34a3d947a15bc1f151998a4217aa8cbc5ab07fd459e0f39166a32b026c04c81e0a327003c00880e8a32301741e6518f8b5a09da8c6c0a503c144b636386d51f8a14442b7912c9cd3003c734518b89222b228c4c0410ef20332177c13905dd1d1633784d102e21d128c3c5ad04e946161a58fe0a307124447c49b985ea26e28c0c86d10d614ea8bfc01d079945f60418147061e3aba8a6c11b207144b6896914c933303444cc4d1f8a5614c42f54745832a1d1468f517785fe26ca59ed17d167a250a413c6dd0d9e1b6c36a8f17104e086c10e9176a2fb0d2c19f8946a2f7060c13b5177a2ee0bba8a2c4e32289453e8a789070922287a8bcc16f068a06528bbc1d1067545d62d185c8a017138c7ded00b069205bc7de51738ace165a8b8c5a30b953aae0178eab21f141b62f2906ca2df255c1a78a24a213385c8848e10a2db0be44e5516b86a225228b4c9ef090a27da8b3c4e10dd616e41a786971eda0e128b2c9f722c7124c47c5161846a0c4488f515f808204ba8aec31b0d8e1b548aa515b88fa11e40a883cca2b3276c17c89baa2af0e8c1cf8478a2ab1654335483d907220f429d48859106221429d487f90f621fc29d515389b6142a8a8c5d108fd453e249848f120545361e483cd00362d0c0d08134a2970c6c85448a983d222a289ac47f226a11e28a4c0a104ed1f067b087c11f1d451e25d81d10901451634887450329450e8a18305060223c28a1c8f7060626928a0c4eb1e8d44fe059894aa27b3e3c4f8513b82a60bba3f3c7e70a1544e60279023173201c289bc763046144d60a68460a267007c099513182760b6a897c0710e1f1c8c387512d801e0f3275ec4b90966060477e479d8dea3af43ce512b89ce12e2894ce7f02a942de01790b6a24f0bfc17c89a0a24b39646868d01080e3412667ccd7199e103c64c512393260c1447751218aca0ef288fc15305d9446601b8d00a0d741ac3a84bab803602225cac037172929de5d5875481e729dc07942318aca08c23d9ce451a72102471d41b78246446205dc0331d2602ea0cdc7b307e106660cc81b7033535ce00083a68347026c0d14aa59ada33942048d72898707bc261492b92561244552511d830e0cea885c04d2215446e2b190890ebb1d742be511986560b027ffc4911ffd445e321813b0fdd411e0079046a21f443c4e482f313cd068e0d180c48ec71d8c3d78eb0a22b103c21051038022440a889c9f7060a276a888c70d07750cb61968278a21f0bdc18089b8a21b26d42dc89a8a14f3a0403840bf846a429a05dc0bf000602ea885c03122150f6e1ed80592145442e0388edf9dbe1f924ecd10b069a0cfc4ec510b939a0d1c4f44d139a26101c6874cdf99be359c2078cdc99bf10542038cdea213102468d5107813a0322882c9d106862772881c0190111440608f82bea1ff00c40269089179a01c2765c4271d9543f602c83cc9f673ecc1d3406d805e01b27dac53f1f69206e2a1881a9083407c4204fb9806a3ee27fdc035168d130e2618ffa9eb307c47ac493b927224ea830c1f320c130062a88c00a1f7158c8524f8f81aa3e3a7b0c1751ec13dd60f88f749e6307cc79848158996205287cc02f2131429e0a390a6801700dc005500b8692402a7a4c1e71e913eae0fe8faaa1ef080c768479d8dea1e72879c36306d605ec19d50f18122167413350eb894a1002874ce7f02693f1e32b8fc69f9b159c2b486de85b7190c16d44238a163f3421141ad803e004c08481ad018d434e03083ca9c2715bc1e64b438dba1b54282815108fe2bd602e81e0800b015c60d8bdb17fa0c84169800480db2064036484196862d4a41fc83f108214ea49fc93f0822101c709493f9c1a102c704493b927624fc49d848715e9432615182cca16b16cc05484eb080141b62f0853aa0c303447ed8f2c90271bd44094f9781a617542114ee384123e5a747c0a7095a100261fc1fb072530d6386851d07d23ff25a0cf2b16812eee2628ad696d300245b44b418af200245a090b521662d04280850317a62eea5e0c491090e2aea5ddc46708d631ca5c8cabf09062b225a0c46904562e448598c3f08de15042348b41076614042828579048e2c6c1f1802f157612442478efa9763186c1594b41986a2ec45dd8b411cee11ac5e04e778a02140c5e94c3597762ef45a04bbb8af200225aec0491ced11a62bc800916ba140428285030a0e42cc5dd8e8f1e363cac61a846917a6315a747c57921662eec0048b5d0a02140c5de8bb108d22f4c5e04c53805e307e83087f88453415c1144c018d5a17225f5c1af1ead2f860d7813097b315842b190b317b22eec23390ea97b315842b1857900122ef45ae4bd3836213c25ddc5050a0e2eec78d8c5296bb14142838b5c979b39b43904bc9808204ca3edc5510fb52dfe0048f2b10022dfa5e3cbc7058e0b2c5f54bc7980a)) (q (ReplayFast.packedGroup 6 0x2d4c110886113420aa41638c0904b2095c6228b17009a1d7c5af422184220ab4151822f10ba08825a9c37b06fa2634151898e932321941bc837716a6407c5d38bef179e0c845bd8c2090cb2ee41158b8d00ae08441bc837b06fa2644432822f188630940198fc913462fbc15282c70e1630243a8825917fe394a621c37904562e345a9901f17de310c61082c91345310e1bc837716f52ee61bc837b136d2e762a28ea522812e5673f803b21d204cc0d08e8a914b07b40f888a496df16742e04b2d813e3a6a1eac3d504562e722adc21301221c2a024c0490ab50f56280850707aa11145b78c4907aa2e5462185010a0e0f7c2258b2d01d62ee47554b6f96de2e547398c4287ab0f542a28541190e181462443d58bda2dbc5ca8c4307aa39cc62443d5972a310c5ec857d0fe21fe4386875b1ca643e40008b2d07aa42cc62b8c7308de0eea5cacb6f0a8e439c82b8b950a06141c76d8c650c06101c6435057a1ce17b48648b2d0a8e31245ec905721f1439e5b785010a0e1d3a864c547006e2dbc8648c4917b2394c3a987110afa17b42808507020a112a864cb6f0a02141c08283e121912ee62828507009a013c8734b6f96de2ee49288c6508123cac6215251a15e321c20a90c71885493e237902297734724621855716de2ee400451bb813a3a6a864c611089941ae04e81af02163d5a7a7cdd10c5237523c0c54121f23e045a6477ba0d6394a0dec67105460bdc0de877b219106f63c0878703791e268dd87888943132c7f08f4f09414936068874a95e3192c23c41858b2a13fc27c849315e106060c28180a497028c1ff52498cfa48ac25c52478aae18ca8d2c6911eda4692922c5510b8d490e27e8974a483061c3428336a47f0c641008392a47b20843cd8386a477192c71c522b874215449155239a42a188430e81db08f906060c08028a46f09640b44f6f9ede0e1291ac03b234512060ec8480a467074c25d4f5b830e3d6a33ec67d0d0214ea918c015004a04ba3bcc0110ef148be2b4864f0a7548b614d80ca800713fc27d8002a457169c29d45fb8bf61b7a914c4ff09f6025c2d083f2a44f027c1f6c0410191000e3d6870d0f6e1e7c1f68003074d488e27f84fb244548960d88f5687d713fc27d859b07d50ed627f84fd0769488e04983eca4430474014521f809e0eda04ace7d012a09a40b9870a9d5f197c2c1445d8952118422e864f1f8901e603c8eae87e3166c1f8521d805a01c2826c0d520991e760fa879ca43718bc318906ca42f0dec32686dea12702a4849458b80c6485a2c2c58b0b0a14ea90cc01500420322728ce51047d485e2bb83cc9fa70cbc7e951378c4e0af2314c46f226d189631486250dbd228e0f181e51145485630f861d0dbd484e2ac863aa42319ec19d4edd81aa3b72907c5490b2d48363a087930701482e32486470a7519d60f88674a413433c1754f4d86263d32806c59121511cae848872b07dd19d680680f8817f193405f43c38cf219d43668631226a0f0c76643f787ee10c203bc64b08fd01d603b800100e9481e28f852322b644d4230801b079946761e4919d240b15cc36f52039f9a165a545ca831515156e2ad83aea4031c0428851ff825604a41be80e303c205e47b551fd84320a3a8fdcd29051d47e61878e5c953707c41c34a8b95360cfc545476f8bae17cc3b78284a09b17647c6904d05093d2e80680f681e307c47a580f0a3ef14ac2cb517f8a5e45fa8fac9a713b60d344fc51f38baa4702436c86b10da00a25eac51f17a93b5610e8143028e3b5283cc9a320f226d28f8c5af07f547be2d285c8a3db16342c38ecca3d7162c2c28ecca3d33e247c6904d8f8a1dca5a0cb4118913d463798f51070508868268220a3b306fc210496589ae12fc4b24fb98a7e3ee27fdc5431ff5475e2fc91d8a3a7151c8eb51d18362474a551c6eb154544ae33c912aa2c319348b0513185fa44c27afc5d91ebd45062a290e0a23f19e48a04fe78cae447a765c5ab1d95384e1ae8fe6947b46fc51e4b91a3a22e4256fc42b1c2525ee4bd8adea3a3123c8e848ff8906124447f51e78b560fea55fc9dd157e25328f2c5670bd5478e1df8fc6a3c3014482750598a8e41623ecc6f10fb217ca785cf0b2395477e4ed881313e5206e20a881aa3bb15bc21585eaa3833cdc785cf0b2381476e78f9094a3b3154c8b851d78a8614fc6bc51d58a8215142a38e3aa3a701048d151d1890a2aea8e7c54108c546ce026806c96870f247099113236612a45a151cd885e033a8dec92102d146ce709911300361182316c62d2365462e8e689da9e7346f48c54f138de63c4c79c51cd92960d044e751c7940a125447d519f83da0c148e5492b9256466e24991c6a317467c8cd4abf86822742066c01500420332497c92f0926121c55f51138daa15bc8ad919ca217444c47c4fff8a8e442a498cfff231624c28e5c6f3071147262a38b94a38f123c49451c58ac6089a8e1cf0b1e6d45ee78c917b1e01470637985f2a37f0e7c1ce83e2a37b467c0f681e711d946b636a91aca3771df486451b989b2142a76ac2bf0a6e2482721c1d103b202ac4904e2f8b56109c1fd41bd85b606f4193491783e63b52406c9171c86203420b84131c5d3b5605984db1da946de0288232a36b13a47a347fd9bc237ac2038de48e8b0d443a2468d900a1a322ddc7fd0b75) (ReplayFast.packedGroup 6 0x1d6439382db1bb20f5c12c862885b710547958d4b22821d4473e8161001a103c6e9857907c640dc2128da321e209f416d82f104ba3c740378f1a85b745043a88e7d21e22d943ac87271cda1514795841502c232b40168bed17e236e41228d7d0ac601347ea8463050209fc2be857f00e604ec16d80ef0be219743a38783064a1fb21decf2b082a0ef43fc8f2b082a094c1208dd91afa14f4385c56318b5145e01685168c5337446dc857b82b61d3228bc241049e35f46dc8455809a41020b0c00d082a3cac0b043bb884e033a0b0c3d907c237446ec853d0ac2094412b8d4b1b7245047c08c5a80df15dc1228e91047d003620a8f2b082e375c2078dd300de14f41dd800d0a1e05846e8810f088e113c20e85ed08aa32b47fe870d186d1156006810f08aa07dc0b9d13f117505862878425021e111a006cf2b082a103c6e981730146029c00c822117e6105c6eb81e1001a37442128adf0a2e0f3423b852907f612ac36f850d0c261112006cf2b082a15ec6be8161195a103c6e981730152368c00f806f082e375c1d98fbf1baa11bc006457b9e5610540378161195a103c6e9903f1ba209041228d4b1b72197c3c0416180de3cac20a840f1ba605cc05380a304422fcc0f0845502c236e432f83bb0a7a15fc3fc875b04a2488228bc42521a511560b98019002240821ddc5630ac235f481f8dd082e701bc79584150e2a35f41dd8cad009a00b42b1853d02e611542bf865f091a36e403987230ea643e41278d4a88ab3cac20a83bb195a01bc38a8d7d009a00b43fb87f90e4e1d6c03990f902b6352c1dec24f1b7105ce7958415077632b403787151afa103c6e984171bae18a46d18173210e003421290da82e71054795822117e6105c6eb840f1ba6143c0b984a512d604847df4173882e10547958dd70a1a0eec656840f1ba601bc38a8d7d0c52368c82b822117e6003428b8425233a444c1fe8c430dbe139c3258632801b10547958dd5073601340168091042214f45f68bf11ba23d3c811913904fe1ec438680ef0eda1c6c394800d0fe22d945af874d02e61d1c5a643bb80de3cac20a87151afa158c29e84171bae103c6e9810d077a0ff41ff8449088e129429485210a6217b42738dd521fa3744028846f07761c3431987f10cb615ea1dec4151e56103c6e984171bae0ef425290eb0a623c221decf2b082a1c546be840f1ba610946e88051072e107420b8dd700de18a46d180910ac608446ea82511a9600cc8a087510e1a1c2c1598455077918a62d9903721d637448058dd504fa18a238acf2b082a103c6e9903f1ba208b40378241048e352c65691410eb21ebc2b083970a7a105c20a8f2b1bae103c6e9802d009e3ff4811841d209a16fc1fe8da3094a084c048881d1baa115438a50578b5e12ac200503f884a162a805c0a90b6609da399c62508c101be20a8f2b1bb2103c6e991291afa40fc037896b0e66374421290a300320ff24b5c0a308520ff2399cf2b082a105c6eb903f081e374c5f982210a1a35f40378e2f22623754237850f1cfe1ccc0538e8f07fa14842d7843912d62e54901831b0c1d1cce20b84151e56375c287822117e639fc2078dd30a1a01bc71791311baa11bc8498da3012247f44b591f123da062c8648cad005a3ac43d88733016e03ac82b496b80a2159420e83bd0f621d6c0998f2b082a0114910406f9e56105420b8dd70a1e14342078dd3094a12ac25684e709d2375403784250852374423791fd026101be20a8f2b17e608846ea840f1ba616fc19d91791ba2014423791ed03b211ec8648cad005a3ac4543896b15821ec4059900b0e52078c03751ed9baa2fcc11091791ba211bc7e68e7f23da47f40978779125e003c8cb9217162d47f61108bf302ae3a2c656802d1d622e665cc874ca3db11e473c864b0ef20ffc8c8c521208945e67e6919d214646440a881e0a07f3cac20a822117e6105c6eb840f1ba645e425591fd1d0a105479584171bae103c6e98d7d22f212946ea84ab04422fcc8f6903f083a10946e8856500a211bc1de87b10eb61844901854f244345046a551fd8bfa109c22251ed8d8a1834222842508f22e428bcc4151e56105c6eb84ef0d4645e28c6c52b0a46165a8bcd1791e5610542078dd3082e375c2778e2f04422fcc8c6869b0dbd46362b4854b208945e633084151e56103c6e984171bae2fcc1108e2f09de1bdc1d086df0b5e100401091eca26318941575129882a3cac1248dd8a1cf12ac8f850c9821a415e3088448a0a7145c21283af001e004482983cca05b004c7384ff78d5e18ea7dfc6211f2312942304f4d8406051c187902c9d5719347a64ea589ae204a3a3c13b0e8e44c2739c1e501663de23b3c5c10ece3bba643c703247d31ce29085310c753196127816898af096c0b44c45854636da621c5051f210b0e31382c2984b13848bc4c2188ee0f420dcce13066e19fc31d40fb8076488207ac0f5037203ea604c37302761d225f7c0d31f7e3e5a5e7c51f0a5618ea0dec34703792ee60be911f09d6489c0da4b8d84e602848c64b7b861a2d4e326866a966f1504111458d8b0e163429d484190822cda58bd12903c126462a385411be921967fb8a2290c3086c8fe485d86020d34166475f8b261bfc188866a855b39f43a89140844308ac5c6899100663094432805704220de41bd8fc917de)))) (q (q (ReplayFast.packedGroup 6 0x245c42f82d7064e1dbc6bd854505463d02193cf7710be083437e86f11022175c06884f9043a086c78c886306ea14e429385350a5e1fbc193813b05aa20f418a8db6864f1bc427c8719038a1f74403878b1e5a17cc19384bd0b6e19b435942d7902203441ba821d043233ac67c82d70e951ce610e821b041a3c647a14325907208344088297053220cc423887b11023bb42eb86f10ee63b5c3f188071e5a0c942f984bd10ee16dc33c8738907321ec10e821b041a3c6443388471c2e20be43f88708f0f204431fc27d053d18d63cc838087070cfc622420d90b618d443388870c7e0e0c423820d1e921e4c402821d04323de48ce888f10be21dc622884f10c508367a487910f0e1e643a181e704ae096442d820d10c6213c7f08876870718d4443863f10ce1ba48108863207e0bc412b825907061e443c3885b041b19c4417821d0432083442f82db1c420c3c43a8883091a20e2106c811043a085c106821904360a8c6d08d491af637341938cab04c208bc87c802f012a1d4281fd02110c618d4443863f10ce087410c885b1ef231148ce885e988b0bcc6225021843a086c8bc463f90ce087410d863f069e0ccc0bd88469c43087410c8311233918fe710886685df18fc17746418c821fa27cdc035161518d67cd8539004a149c00a86350e06321c61f812c9f370c5c7bcc5270a7218d27bbc21d04320c2417482e70d8a07241c94f6382de45127a2c1fb1f3521661008efe9023216414988109e87216c4318345108d21860a48076902321644308811052a112a445c2170432222a3f7c32305ae0b643f74edfa1aa3b5690883609c53034c33a4e218686218a70bc8470682218a49fc1f12395204642c8871052a204244dc6c3201122660f891f290230a4c29a886100420ffc29392190b96204444088971f4220cc42388610166079443988770baa034c1f38f76912f149c00a84e71cea2032408c881112e21844198873110e034c3729003101e20443e2879b1e8a0f9c43b884f10c62264148886691330d0c54d48978b72221a430c0e70bd221820bac67302ea07ac3759116912313ec0b881e5237d223e26891c691170c6c444c59504b921fe26d8f68909f061c42746978a4e14e431d45e38bc60a3a34ac6970d6a1a52434c1b1013e3d5a42bc5f90c0e485242ac5630a8215fa429c6e921720e0a2c2c0170cfe1a0c2c2485183d2079c0f288d6909f087410d8685067503ce0f484db016603ca25ac4bb096a19e427b484d802e076407080e501f605a2422c6f32179210e0f98f78907f134c40948358d56173a29bc5d70a6d20c638f8f630fe51c3e38186ff053d1a3638091548a6f08b414245338c9a0bb2296c0311dbd14961ad829e88a7397c68443a3927e385c70884051c410e863878072873f034c418439d881e03da013c7c50f1e0f9c8ec8f4280471a343ef40178046005c84a903f1069008e1cf83a3002e11ec0e4802322ae1b142888842802f47b4013801708a6008c8078483073a2242013c5370a4a18e200bc0230a6e1494299852d109a0e8441f8897002e403c4274017804e005c09743a1804e005c09788450046403c1d04023a042008a427c49311311dde30d8776906b124441a484d8a1214dc29285330a5a0e84248883e908740fc84a889b0926210a425c6f30be921162429220906b123c422483187ce3d12229c88f073b021c8514023a36e474c8fe839d10a2457c25e85370a4a14cc2968fa1112e1244247883f1132321c4348f690a6614b429285371f42225c248883f091e226464388690dee07dc0138023002e222419f888b1c260afc76a864d06263aac0b4824d0cd50e86241848710850e768db91fd10fe0e741d083a3090e457c7d090fd106a2134429848508a6212c42b843f087a10cc643883110aa213c43483e70de638a48648d26a443121c42251fd831647b60138017026921fe29b85250a6614b4241887e9e9f05c47a74e0788de381a8ead043153541860599060a3a7425401380170265471e33786e90d2146fe059874aa36f14dc2928ff6a33b19341744777822a0c8415a87771ddd45e60bd8332a10b0b2c842445789fa13ec22b515f8a6e149431d513f8b36101c2de475f8c9a1d7a89dc5430b7a3a543f24edf9dbe01ca89cc565236d44c626087c0a25307cc07b4fdb83e63f6c28550fd89ce43f2889c1fb06be3bfa87ec3a10746427a864c0d3081210547a28ecf2005428e2ca91bea12b0e7c1d19065829211ea820c203240140fe3259156a043042c01180170191398e0738e628fb316e43ec4cdf83ee3fba552ccdf15493ff62a885ca834b004c00881a503113f5636f84af0e653ece21290949f0310b48c94f4f83d213143f34b71991210545b8469386861a4a634c415081231a26eac5730c9640ca6e9c5a30b4a1b7a6e8c6f70cd5368e8e38a0098b705341de4c378c4211825f9c0a1014616d25f6c6d50d8e19aa5bdd1d523a635b429e8d6a903b18bc318853a8a331d4c28c90648fdb1c0c5bd47838b620cda3c0c5730c960f42003c00704cd1db60d7915e8173024c05c471b8a7e158c7d947158c4248aa32ec6ab175918a635592448a2f05241dec64b08f90c960f484c50a150b6e32b913a82c31294316400d882a3cac0b08cad001a1ca43ad91410a2e352a006c7f91e5610540b08cad005a00341de8d4b2282) (q (ReplayFast.packedGroup 6 0x22431f825d0cc219b480491ab075d19b603685390a4e3fda31fc06d102209f41c5829e8a4b16e478543af8a72149c31d80150a4e04e438083af0a220734283806d0d3a1b7c213880d111912760f2874485df19a47d242d789b6418209cc69705ae01b409c835f108d04e640881390bda18fa16bc83305de079440880d105ae03dc39b874110b621c4612886288e315fc5fa8072827b04ec09e876285df204409c82ef0bda01b413e8525110d0bbe09c86e5063e01b419e883303ca0bbc0b8866f22890bbe431884f10ed04e609c8299110104e609c883310ce21ec439881100da0cf437a8f591e661e6439d871f005a1e4476b87c51ed217647c68f5f1f123b742068471093a0bba238c06d067a3ccc3cd86f509f220441ba882308e23ac43d687b7097e3dca246c48d0e990bbe7c68f5f1f123b747b987b90f6a1ca43d5874d09163ac209cc8810cda3114177853500420ffc14c8021002a0314036833d10220dd4419884710e2219c06881e5112e21dc09c8890988b19b414c836b00d919b6622883310e221cc433866d1f42221a336c81100da0cf43748f5915361e643c987c5100a3e3c7c68877081e1034427866d10c53116036835f0d2d30862a5863a97d3295c2418a5a91ff23fc481848714212bd60308af4977302cc7634b438dca0c043478f6d21751e263c48fca81cb039401449218ce23d8a452c0c101861ce2447c54b0c4219a431c488b88f23f1c32782be899b01940144027899a175401347d989b21f62442c04720491d8e3b191388b0700c4811804f0f621c3439487f100e6124c81445818b06144c2c048838ade481240ec249051d005e00b881c81f7005c07d458d802e163243fc017249119f600b867c90eb005c9174181802e06020bbc01702ed0f0e00b83c290bf005c8f5484b802e482a421c01723fd20f600b921a9073005c8de482f802e390a413c01720d9201e00b88268fdf005c80847e7802e3daa2f3c0170bcd0eae00b83aa8f17005c78b4787802e3b923b7c0171d651d2e00b8ecc829f005c0a74739802e24822e8c0170ba100a600b80288a77005c29d472b881e10546c745918b221a4e32590a88ce707c41c4466d8dd21a4a037c5d71095018e031806e8a5f141491c422f840608ba276c573184101e60a28078888707d4452432787a6414a071c01704fa204407143258ade2d0a14ec1e90fcd08be8d6912c841b079c8c241758b26452a036c175053a01b421c887b10e20a6443384d31ed101b6106806d0a6a00841ff911f02ea08bc408887110e621dc898887b03fa13b4221860b24320c8a0bac17500da0c940fc85270a6a172c438810b06450c96106806d09da12f4192829d10ce3da443d4325852e05d214ec8710a6a149c19285ed0b96087410d820d1e32218c036829d03f2204429c852f064e0c8c25e84eb10ee1f044398437230119066ed800d19f50c9e085829c864b220414d829c864706d472d8f2b10190bbe2938535212d0a76117829d067e216a14ec867053205d610e821b041a3c64431820d00da1e1c88981fb177220441ba85390a4e14d42978317062a0c24419888110ee221441e885f01a2175c27d817482831bc442140b5810e222a036c847028220cc14e814100da087410d820d1e32219c70b81e7043a086c1068f1910c605bc43888110a4e14d414d85cb110209843798f3710ee1e6433984cf0f1e128c8418f61016a1cac7a9429d852e20cc0a0c06d10220dd429c821d0a4e14d429780d103ca1ce40a08761045e05bc7bb8317062a217c42d8885107a0a8c5f48746845f087410d820d1e32218a0a0c21d0436083478c8863045e0bbc433873900da05c427d881103ca03441ba81390e32071414e87910ee61e2c42f8a9b07023ae435b82d30fe504e624c821d043204e40a0885f05ce0bc41c087990e86461442d4141827214e4012814110ea10f4230843922fe11ea177c22f00da083443b860b04c10a7640880d106ea087410c87190f222a6c1c086ef05e2467444142618df63dea117c81101d618fa066c5d7238101b639c887b09f2211c0f4821d0436083478c886302de0c944088375042e08640368d3b1a920a0413f80cd11021bc43f7885f1eee0c9a066c21d0436083478c8863042e35241918811043234ec13f8281019a217c33684f910220dd410e82190dea3ccc3cc8791038a0bbc3f440cd902209fc14084f906ea1d2a036c87b108e07a410e821b041a3c64431816f064a0984036822f053a149c29a8219002a033443885cb1cea33ac6c584151b090b560f48ee8845f211c417886680db03ac27c821d0436083478c886310220dd429c85270a6a14bc140827f0c82217c117829710ce1bd479987ef0f32071409d82d5107a36dc0418259195637342a0806c8c83204413f8297064f087410c82db10ea13e440883750a72149c29a852f10ce3ccc3cc81c5027204f4173830f1079098643d884703d2087410d820d1e32218c0b783250042005441980c504c20c9c32082d719f1190640882811066034427c83750646190442f874b8fde1bd4336c29910cd190627c881106ea087410c82db10ea0a6443386f51e6638843c8864111050c9e00a8021018a20cc423821919d60b5e059887084c3204441980d110f613e40f4821d0436083478c886302de0984344827d0432220414f86f11eee) (ReplayFast.packedGroup 6 0x6f456448a183de2282624c6830a753116098820110e5195644183cc8ca31954328853a987716bc2814ac78dd61bb456346a98cc6199c28145a98b5214ea34fc69f0d52140a5bcc06116f130d605080e88c4f08b402b862705ca25dc29d44b5896a13c241ac551106930c635088808aa7154c2e54c25809a158c63a4c15910e0322606c5930dfe3bd43af8c05900208fa600c17703c1041e08d802881fb041c07e81e094db29b4672853d19c529b62a085451a71052e86682bd02962e8a533ca6712c229b42ea8f1297eb0adc13880289343443c4d089a505f626ca5f4c181096d2f960558028974714cc17685690b2d292e5d18d28817300cc74980b89473292c48982f9147117462e8847a817300cc05c4bd98c96456a5e9c59b1739066e2cd819a978f029c05188709747404c8684b958c4e0afa28ac68b0a291d9e2ce8766971b060c0bf802896f311dc7d640c7808205740b1888716f2031c0ce884e971715245d64b8786f6051c0f04b8381c2035c2264b7f87ea1a04919843096f3007444380410fce031a5b4c6fb09ce14425b1c473094e12a4281800915bd1a56271869496af038c1474b51850e402a5a0c4251e352cee02f805b03c12cd64398b23833a078258dc47d1de605340994b17814a0782588c9f513d616e44fc4b0987fe0ff42d784b6960b154483e8c730c3a187c2fd85c895eb192c3354ae78c6629d430e861f0bfd29d68fb86328013002457a48838012220a2fdc0090bf5215e004885694d3002489b49778012374a49cc0091fa91cce0048732924f002466f489780122c5a448c00917190b0e00482c2911b00245ca488b8012480a421c0091085221e00491948c4b002431248818012485243dc0091ca121de004921690e70024874487180123a2a436c0091f9917fe00485fe8c4f0024313486780123faa431c0091fdd04860048120875700241d5485b80123e2a427c0091d6d20060048f048f0f00243c347b980123a1236fc0091d191b5e0048e868a0b002473f450380121b7a0f0c00903c108360f3834b241a0832280c31522250f564948483124d0bbe35885cc839f002457a83cc8087402c79d4009839e00240218e7707a90026004846721662da2113c5650a39002602183d50a02140c795800917a62d5a0eec1b10261002600481cf85de14042828be907c21b5c0e7804307aa089c5828f2b163611a40ee42278dae31e45918227177a2c6a113c6d7039e0bbc02183d520b2101c0eed0d91669073e11382f1045607740e78b0902d2056c3dc46c98ea61c4461842278d921b5c427822b16120bbc32d866918922d045ec8855044e1fe401b875b163608ac58482ef177a435c5828e9f16690ad630d82b48daf1b5c400884f85de26cc17785010a0a123c2428a689003165432d82ef18922f64400802f044d1b5e17785010a0a2fa2364d0b3182a077436485010a0a073c36b8169127619ac2a68467181920ce2c4853a8f730bbc2808505122a120c489474f8a5618e2234c41523910bbe3a782570e9e1ee402183d508d22c44311811b20722c14177800888d320cc400883318922d045ec854108d2314c2bf44698a8211a45ec874f0a02141449c8315004920ce12c874e8f6b007c13c474f8e9e1ee45f281dd0dae1ed45a0822d05da1d923dac74f0f722f940ee85010a0a073c36b87650f6a0bb23dcc74f0f720b24419822b170d20ce12c880180860f542808503045600245e98b3a8f7320043dc4823801e3f0a400c04321960f523dcc7b900860f54280850300122f4c5a847b98e9e0964602474f84561d3a3dac8ff049a05a23a7c2f10dae07743a782ed0f6a09245a047b585e21b5c0ee822d05da1d3a3cec03b02691d3e178804307aa1d948658bc717060b145c546db85ea29d2368c03b0259141e2378eb08993141c2648adc8087010c36880430a0a140c25f848315ad1b462808a0089931324573450789aa12fc570444589ae12fc4bb43ad8a62148c2e540438e9e1b6c1d686d107ba010c280850708891d3e02185010a0e1114202840b081a1d3c626880116ad1d3e1ee86d196fe1b4436dd0af0f390eb61d68c3b18da104c4008b628da3010c28085070e9e1ed2021c5010a06141c2f6804307f61b443088c490c161ed4636810b075a14f422383d307be313c5918c4917b215f43f8870d249e42cc6304469809a013c23446d18da2141c281804307f6140430590dd0f691b46305840b080a31341e98c5d07be2cd430885ed18921b445ae8ba28da32f642a086d10afa18543f8870d249e3c1c63e46d18732083c2a0857d186a1fc2021c60b00851106007906880871b6c368879d0b6a1ed402183ad18da101462643ad8822102c61d4043808614841d68441220d1ed63da8b79081a31b23dac41708162d8a3cec5030a0e3b6c863879d189a105c5ab479d8822104c5bc460989b2204a2fdc6090bf51db626c879c8e8b3f9408d87651d5604ca38fc11b0ed919b63f88b4c8c7f222c0a6847a88e3061c34290ab066e402c75a8f5a875f1ba47ac41398bae1f6205ac6e50b724062012d0f9005e1d443ac87531cda1c9c3888b5f05a211c200ec0b5027210d4012801d0042005443640b58a4e14e431c80b5075e113a05ac0b5004a005409943af827210cc03685390a4e0ebc7fb9040875f1c0429a806d1802007410b8219002a))) (q (q (ReplayFast.packedGroup 6 0x73e00481e1039e038401449fd940a12144fe50c7956612145554b1781422c5a85ec8871ead42e60b989eaa1671844857c22b04b942ae21481e0a1472e141648be2a12b24248b689e8a0c323a417c8944916b22d444f44efa48213ba4ccc82d133203e245ac8b511713cd68ac88f88c8f19243234e95882a3322655c09919550bde479890705ee23c253cca79191d380e74a83a69a1b19cc79a8f749a1341846848413082a380a684cd0d08223422834c295201540164a480b3117137f67f690ab23e1345e69b90ab1d71320e68b8d0f1c22105c706489da25240144cc4405880a41a42088c82880b37dc70184051bf907a60f981e9113941f6018803719392476179891ca0f342a4836c64b17813be677c857ca0d337cc2058deea0c337dc6f984171a013ca64408f28899b37842088dea815702ac41784cca0b326cc2478493122929de53b8e52a0a737848e48d4ca07f1aac2e6502991f2408624389eea03322f44fe894d13fe26a44e881e508b9162e2c587608c3f187c3dc50119f4217322c5cee30c160bba176c58b05d93fbe08f82be9fd7011c4394fe18d3a3f5663685029b6f36dc1f1470784021c1c1c94fcd96f210c2452c1af00da22927e5c0110269258610d8f70839b07340ed81688c8f1b3432389609f8716745ce4ec983963b227d6c5e91cc6039c8fd4f9f9ed227721e4c86d0a750bb67f383c921a615cc1764f91a13645c41474f8b8bd2039c14746518ca20ba2767d0031d9e3e5a7c1c3bf08953dee2a883ad0c713de6145918e9eef192c47f4f718cca19847b8461f8c3e1a6c6104f718f0e22046104f6f82460ce257dc703187d0816102870307252a2e8e5838915462bea343c687079d2a0e5418a8b14b93dae2378762845315042b182289ec7179c147432f865e0d8a16ec2dd06560782742ce850922275651089d513c51a1e343888298a71a8434c8c52893f05c424f4f53830212ea7a1c06d035e48c209cc1ef02712dd6014811f823e2dd27a0cb7f0b99397e28281329aff1c04682c6fb0c6d2d4e3808b5288a7397c2298d7f080a34122e4c55112ee1a642e44f378a823e0c7294f2d8b560fea792d0eb0a623e426edd1a10c46048c08f8ddb057910062d5840089e7005c27944039f7e129400f8c7308053c1631d8c3b9a3e22022d5c5ab1875307e8cb8f0490ab307c42a469f8f0e1a7c0364f178b6216b43544f138d562d626bfce5f1a01339e673800d1afd3c1e35d8f709cef39dc4ed4c5386f6314a782c7d70a051a068cb83ff07fa1a04354497189ae13544b84dfb920a121c5094bf588fe11e40a68fbe96ff154435089770b95248610d8bf4868f0d1c490484d839621323a3c4150e8d210e0fb8842903b17a440e44ed8bc22dfa030c06109d9339625285210802007c2918460954f020403e8085003a00a2400c22d100129360f291d494770d448a247478b3a44ea250c3730e8d06e60bd81b8812b084c04a445d868a1282092c12508b9262e5028a01091227f24b0c29b003a33921a7c98b14760d341a78960949301b43f34a3b949e0d444b3498b93162a9c1a58a6e94531b8c8d2491f945228fc5268a4f2262292236dc6db14762454179891e94770be417f8a3a9907101c6fd4b75824607825b5cb6b0822104c5ba4b6b990610545b5421580da1fba0c1c01f0306085253cccb3082a32da0deca5515662a1455a81bd14f13bf63748f6e9ddb3e7c0cc4a5b94b62b2a672c78b19c933460f78924992b334464a84071935334620a840919a125f626984d509ae25f2011c6e70046142a774c9db13ee0c044d342fb93ee276c17d89ba87b721840a483db02d13b963258dd09db7450c483917713cd3b564818a1f060a278a54fca9f0a05390e4f989f913b647d47214e8d936a3a344d24ecd93b241e2742ce8511ed285650a916b13d11be637c86b29d73029c1fe40c18182030c0144eb793d213644ee4e7f9cfe23da759d18313e53ac60f383889d3f22047d24e9393e6123c4fb4e8d869e250a745c6cf0d653a1e48484d911f53a16484834311e927561a189d49cff24241a788e89cef27e41a7894a942b0d341a5895a90eb1b3443a4a11942a287c2428a10942b123c2418a1497832f0447c4e5b9daa0daa72bc9f3090627ba728d01308be1a12400c0571001286e4f38959041a286a721c76d13d50cd647d89fd091628020bfc33902fe2e5419a4e178aa2385a710c44515ba132c4bc444589a61112262c4cf098a2aba70bc8810c65376e1bc81e09ba701b400b4dcd808221ca6dbc06102920f423aec5630eba2d7a6bdc5411849344e28f8f2494ff14140144a739a26103c72b492385b6162c7e3491b955e3da454a432d865a24cc48d82fb124505563258154865b29cc17c830514fd0296052832c9a9311cc2814ce58b6a14ea66fc0a504f131262a485ca9117152c34e888a8cff0cec33f8c489957027c218454f8a9e3e12584c3291d6a2c242da4c4d8cfe1a0c2c648758b6a21d2342c6852239215e2a888570c752a263818af494fb189477e4a5b951229f46268a5a98fb147c43d4c7980120f3a63ac01f01d131b644086390a3e1962630c80110f53176584880c88b73af422d4c538ca2140a627c6f710ed18fe75a863e8db7293c36d89289887169433f853a953f310c329853a87ab0f542488487153d2f365e68072989b) (ReplayFast.packedGroup 6 0x41dc06a843f086e163c2ca81ff02d2050c7688911028e1d941298297052615e4307829b0c6e44cc21186a5026d25ee0ff8b5d12f639d283bc0d503fe05a40a3860f1d9245ac12e82931fdf21ec28f852b0aea1d3c7f5cdd10c7539266e88bce9a0b405c0929064958f1bec8cc49a391060f3a238c9dd140211ac40940d5821603520c4d18d1f49035606a843b087e0c6c8be81ff053611c40808293031234144d141898c6e2da437d8e49023221cc0088ac70311392673c91689547228450dca6713d511c606a831b062a07fc1b586fb0fd6144206ac1ff01aa04047f540d584b20352211cfa50d4630ea06ac31b1d260c6c63e808307c60ecc21b84230526040418d831522fa0bc40ff829b1fde057c43981e1002211c475c880d088a460c50d8aa301a911c60b5847120ee203455f8a01129a135c72450779f520ffa7f7c24f16f6108c1498101048a0c548be808305e207fc14d80eb097a13c4238915f02be07840b584ad23063ec455f8e489f63375c5338aa51c1b0b246734423863631f418a8361067a040418d81ff1c1a057c0f081870536108a706ce0d062a0d8419e810103fe0a6c21b815f03c205ac0c384451d722034724ce491401383618a8361020207fc2788187222d375e5528463192b325485147779be638346eb82c50eed3d3e8948a5487e3024c1f840078b3a001a4bec97d1442138c4aa433980da0ce2746c5552135029e05383fe9c93253450186f105391d3e28f874e98fb0a6c7bd4aa19542259a617c221177730bc2348b88958f0de48bd8c3b20ed29ce31181229347047c4d149858d963ec24baca151d19247e4a5834b13b522868c58f011ced04de09b8f011142261448f917f1ed225d24c2c9a11aa92286450898494c7094c7c2851f1b6d268e7f78d1f1345273614b836a939336dc531825c92d312b475c491b9392103c71644c5923625a42628aac868b27341a289488847252c4fb89f313e22b1c7a740d5932e27ec4ee8a03129a28042eb80d503ce108a533ca732211261e4c38d211a72104469a4987930e38ec2098e48930f105c20a8e368cb32d641d686588b931b3436185c892f731f412e497594ce293a46bcfef22920af2450c8a1091214244c3897a914322845dd89749143136c26089828887110c45048a38886228c0f588d6a2ab1e0441181a1001125e60e3867e9147110c450892883d3228c0f48978a1b307ac86c50a3999a33142078c928c7f3f1c31f4b0584ae182c00e8259204e154458286a10d3239a4331862f17020f8a734c60b1ef51966538865916fd2e567438902914307cc45049ad8aaa39a24d1d15517291f064d589a9131a26b43e089a28b7b032c02085bc970325dc5c05051887a1732096c19f025937a606880d5117d36fe828917695d713e427e84ff15d535566f48d55059236fa400c801047d299632f8fb494c715dc1f148cd919a293a269c4d314de137c53144d389a613545324dcb8e0219aa6b0cd611b960b1c6f440258a820092547c349151d37f62df8dfc8f6b1ed48514d178b7e345a7c3c3591f0d3de63808af4903b039c40e4b09897a2032083c21d020d16a610d85a89127007414d889286570cac584414b8c46052a636c6c518d921d636a887491171a944454627843a189a59ac04116692b9e2a58ae696870d345a1487f8aa221fa622c37718890cc67bc83308c9f193c7844a27944e2422518c5d5146105de0bb81b4944f289c24a8a20a32b09147c5829e9edf3de428142bd857e3dbc15e447788ee0782198c3310a05461618a8858a30726944d78ea5128507a60f781e882470afc15e81231a6d460611a829ea2ff2cf44d25179851a0a7a831c04120c604ca621d0df0c7a051c4934c158d8a3052466c1f3119922a60f988a8930f136c26089868673310c19c51779e3a08fa8b6c3e308660f426dbcdb702d145ae0228872a2bf047c15d4f518d763d42570c31b0261132e2658ae080cb31d472a8064a2b7193c58d5159823a17428abc1a9033e213a5d5c013175545561bc82baa29701641ec8adea223013c40b921d0a27144c8888720a277072c28850e980ba03a263ac06d21d125b637585f2898f131c4b484cb1559131e26384e112d929ae414887318ea04d2312c62514d544de168831c84c70c841314a479c62208a48fc91f148d44ce61d8638888b11144c251318982136c4b6512d885a0f8a072c0e101c90b0e08f82c2a2532a541a58968a23b476c85650ab9d1e42aa88bc15f03c138c60d581a103c138ae12c83e297cb00448994a6b9e12129c6a48a6a90a70d0c42943c1878210b42128be49b5b3f2431e862b8c563fb2535c6251e051dde6eb8dad1c621ddc715498989be1384263898894c329ac53084bf14c543760fb90dca1fb052423e8e218d8a43f24c2ce21098e13844c250fd8d9a1b5454f4a6b89a6131c53550e9836a05e43f350dd9a5a437a86cc37524992c762a88d7f0a2241fc3558b1c94d3436415e8d1f14d1436619c817f03a6347c7f747fb8ff644e260ac6cd0daa1b6454f4b81910614ea4e4c409082a39122dec1a718290c0e70185bc85ef0bdc17a830313911da63b48ccd082e324a3dac2c505962e02198c5b106621ed416150d38cfa12ea868ca9515660c0452a50cd93ba204c5004ef9809a158c77c50cb918a02cc4aa50c985323ba2266c4cd1bd1)) (q (ReplayFast.packedGroup 6 0x1e644a587c516d210cc4a68953073e253a1cec3c312aa009c47490f712a20e7424289590b2a252a1cec3c312aa009c47490f70df60e74243894906ee1d842ed86af2081121e1e18955004e23a487b89510df6080c24289592082374434d81cd02d218bc324822b0d5e051424390e304b9177612490b28787009c4748065114e07cc284848f090625644a8894b0c9621840a4923b0766253c06983c312b625f437391af0a161aec2ea87df12ae2014806831912ea1a421e1c02711d2145c325839d108e1bdc1e188770a06250c75a894506ee0de44a48947167a0d841518be6804f009c53145db9fc218da243c943128a0e7415e817f0706251a09dc64d0d19009e013848712a1009e0138291097e255c4a58847092625641ce87010c96009c1be85030786256c21f88a70866253c0f58157129245848308069883a2532013c4bf12ae124c4ac894b087e229c219894f0baa034c27f81eb0c9621244a08375004e2524379868d05e20c443398fe31c5242fc78589450f3201a4035853d0b3a04ec3e281c51f2e02543364027873a10cc4a7843f114e192c380884706ee3b8c281894d0786256c2dc86e5016a3b3c40783b3004e11e425389528a4b0bb47e344bf887a252a20ec5d50a490e764a586c70daa211c25f839d12ae176c2ee843d12aa10744ac900d05e20c6400b8ae51026252220ec39d12ae10f42478954873b12fc3638b6b12aa3c342f686d5073a2a8c273901b1de50e7625f894d0bda0e74375841d129e019445386d512b62c742dc8fc507663b3a5b5c5ed091e0e7258ec5ed15472a8c1ce4ae5897a3c344be4aa3890a254225fc8e9092612fa550c0d303d60c148cf8a759e161e6439d87c5222a03da25fc8e914c610f41cec9590b2a0e7220ec6d51f7610721cec95712b21b3c36385d30daa211c53a8065114e19ac178831912921bcc0f8893f0f321e5c39d87c510160e744aa881309063c2c25e84bf12fa25442db86b312a618bc3188fc51e2a0d842f391cd1e750e7603288a70ba610cc4a7894d01a610841ce900294eb255c4ac86d5108e23a4531843f1b96229c550895b14ea2532550c62f0c62179c18b829e94eb07ac17885d30b723c2c18b894894c712444aa441d92a21074219895514c62564245915d11d1298e24a894f0daa23a453a8a6312a929d6219894a94c7252c7dd848912a129262d38ffc946b019419a49cd9f4204c24dfcfd31edd263e2ce826892f71ee4794491d806a2b947bf406fa38601ba489c91d122524d64bd8a9d03da24d24bdc1f519a125964df8f8d131d249e5a48413182d24562a58a74921f39946f984671bfd18363638e8a8bfb18342fe8624914b04847df481989d240223c1c07b0c1d1d1601788188437086c39c827904ee038c49346d3848242ca34bc60b204d196602980e88b634044227456f8812365229cc0711d022d3210ac215122a07b4527452f81ba051a277c5b104ed0b8628182e1180911c66998e35081238fa19ccbd5202a0ce21e7c3451e750f164b28aa0868b15bc8e6421583de07d448741ff85b628d20dcc0651d6506264d789a5135218244da40dd887e0372021c0430d09051e032914e8287125480040dd80ca459206dc4e112ad03668b789e481af2cf41a2917e81870e5c027912e8157158c119400d991a00346574083a14e15fa032c0c3045602ac04180150252019402b822d0da61b2c0ff829b04ba0c6c31b80d720723dec35940d78c6e3e840ea86d9036a13ac80d8ef31421030e041806504b20732055c065002a06bc04181cd18520bc436581b320120ddc795822116d611c2032c01503fe019406180d680f3067c88b4065802a04a4095806504b2092404182930536040406c80db00da152c3a281b90312161c7b880790c1e2b7c8c383bb0155036e06c8065002a0a6c0d981892082036400a810103fe067c73c8e5681b3019412c8595087e07fc0418ed114210196041806481af04a40a340658216050c0ff806501ae01e40b48ed1079e2de4724874e81af050c00a831b0c6e3e847494065802a04a409580d700ca183c00a8e5d03fe0a4c1158fef04b9035e00a829b01ae036406d80dd1d921fbc52485270a72469c34b86390d3a1aa20edce1309dd019600a8129025607fc0af824503b607840cf806483b706cc10a8e308287050c0ff843703b63cac6db83e30a3e14ac2b98fea83b70c6c0a14147914a2cd47548214828707fc0a18ed1002a10dc149812b028e097478d8e5d07c6183c4bd4147886e07fc5ae8a6282870c3c00a81ff087e10dc0af810b0202091471881e1033e3b640a183d300c9050e0ff801518ea0a6c1f183c50cb220344c54137a2921e0c44840d58a8a3cfc8a04015821a005406a81ff03b648da06ac10d01aa00541bc837702ae03ac1b081372056015c1bc837717fe462c58a91b3171104de0ff801503b6319206ac437087e07fc00a81db02d2015c1bc86dd0d961b641bb80eb063620a48408361049e03541f18bff0e9e21041e88ef30a5e047431c81350a4215440088c2f07fe375c55f40d587a63f145084015821a042c83b854d20ee152c0ff80d502d2051c3b28137052e0a4c768860f1d920a6c4398011002a050c72b843b1afe2c7461d91330b1a19842d58aa28847299c16591248287152c14b829b139a1a9472d888b0d3a21b48c78960826f) (ReplayFast.packedGroup 6 0x44142e0439f839a32240e6822b04422e7c234832d83aa21020e6c25304b2249c110805706f60ddc5c2825b160e0e7c0e684550e420cb43868e6d07ae2e4c89c850705a62eca1cfc92704b22e141bd83770b2a0e7c79a492783aa087c420892704b62c7a592c46923922cc42098f1316512c7e110846b08ce2ca459291c9203610242528b1e9717169c314492784b2088402b8547006e2f2c72987590e4e249c22a8c1c924f08842a38057006e075472987590e4e08b403390b308aa472449384090d562e2c607439f80ca0e7a5e5c46904412e9e436866a972f1bcc7584b7f8b4e425a29cc04f0a71089e1cb822696f3283c826899e96eb136c0134b6fa0da24c25b5c6231fed2d366728e750022004c7924b35823639bc09990df036637f40728c42825f2a8c13b40fd825e101c20780fd1e56348207ec12f080e2ef41108b35169a03f481c4b4d83622cd60978407081638dc2078bbd1a69246e62d8e89057d04be0978d2b0b6e3cac48d4b23964601948338c371222129c59a81cb0a1e113c86d85df1a9210c259ac149110e0052591c50d0d4613da2c2c601089d04be5de8e2d0822390463380410362161409780fd823203f48334ad780ca0a6c7fa4a978daa2a5a550c1d5166903562a280d4914716b4550461f8a8644fa22ac03108a916f60ea85bc86cf0d9c30f40c783aa031a36fc1d50dbd19b636a866c87ef03841fb44439146142422140c580820314454c1a703aa2c8a341c1f50a123ce403288a886571a0c1954ac9911a06d2545cebb15152af62a58f708297152c0a543038a860c0a0bfc37902fd2a5e36c8c6c802b00547ab4a2983aa42f24b0c54b12c1187e30f87ea8ff7154462946e38ff60ee2360ccd923923402321c66f14510dce1b986e30c861b0251bcb1704ed05de03681f702ed20ce0238e668b1f163c41949858aa2426a4a9c0651b4522de032844e8b47168c2f543cd88fa11ec2b983cc9143228437686ef152d228656486f51531134677a8bed0b6906b676184a50a6225ac23081ad0241066e55e8aab0b722b0206ac40f012645040cd859b081e212426880d49073197c0ad8efa8e67056c3a246a7805e42643a987110a82158c68e8493129116c62d890b88a47169c25290eb1c5e007c23087330a461a9c3038bac8f0f013c82790228903451c84684310d9a12021a0d00501660d0445b46279d22189c7f3470f8ec2113a174cf1b05d1164e7c9860d0f0d121e0d8908083ab08ac0ea444d8a8e118a1cfc25b073e409a0eac44d03aa0dec3b2810b04b6409c0e68593090d113612c81d586f61d94226870f03aa20e4032831b12a640e431b89851f5e2c1241cd01d0f6b0a6c831470f889a0dec3b28057045a09740438a37090f2e9c1bc837b06ee07544868be318062f2c3da8b9a889b0dec3b2844d03aa121a2c2c95320711136815822108d6119c2c28167089916161bd8377146e040c17d90c1182d07565d381d506ee06bc72d4487a05608840568b970a8e0dec3b2805703aa0ddc2358467089a055c4a48b29162a06c4450445f98b23222226c04103ba409463743538dca1bcc1a9439d8c7e117a138c0650891060e18d818284d72ad454a834d14a9060e095812902f60de40fb8065003a0eac00c839d090e060c755864d049a1c3c335418386f205ec1ce88710b0a07dc094812b0756026472a8f8700ca00741358f9504e231340c1862321e50e7613581f706f205ec094812b0756161482080651cba2b941ac82710b26165441c881d089909c677a8ef1030509ae0fb837902f604a409583ab0b0a0274050826b04e23fcc7c38b8710e20d7441c8bed073a2f3c43d483980ca164c14f43ab80ca00741d588388b0b05ec032801d0366321c56b858515ca2d34095812906f207dc032801d01c609ac4468838969b019414f4b1d80ca3b24050865895cb05ec6d6833295af04ac094817b06f207dc032801d1d5639745c38b3b01c6039461a824d1dea3fb22c2c5850eca0cda2c2c5851de92a8e143825c95430a2c8f2447788ee140a096c119025929de0c0846094c7078c0f388f69393087482f80a916e925f6019885492b7388423c4959803e00441358b56891b2d342469022902f15448f791750d522d62289c29f07160972237c46f009e205c28980708d93150436490f892af1504027874492ab0194065495380ca04a483346d3849e09443694951812239ac39787ff16ca02f41a48b6e929f10941f1494d8c46310c861491d8a862472211c4231549252e1658a668b1b18bc2c643c98d461a6c44083c8929301343a249478a8a29da4a2c4fd09f62b5a4a1c237053d250610b829f04823d8a401c01d0bce0a7a08bc8031f3503f608b80fc91d309e413985290b5a0df43c348a78daa1b745bf860c909300cc81e90e0908f0a7c18b91128ce71754550466d83b23f322eec315053d176e23f847b0d8a1b3425c8732897f11ec49d448782ba210a1e1c6ab1c2d0e7e12c85dc873b08ac12e854b0b0e25820aac87702a901a628887050891009e1e18955004e12fc4ab40278bda0f0c4aa802711d2252c0438f4d073a009c47483c312aa080c03490f712a212144ac8595045610cc79589c880d3256c4ab83c312aa009c4748065114e0bc418a894903e210cc034894e873b0f0c4aa802711d2080c03288a7073a0bc418a8949127e))))) (q (q (q (ReplayFast.packedGroup 6 0x22e242831b033612147d082b903061c040fb84e921622c5c1bf818b00ca00740b4812b036206cc8158145162a2a0c39c8687011617341a184671c0d0d0e70e8e0b123a34520cdcfa1090a0ae40c18b1709d212f453d8ab9150e066c1798a5683372b041a1866f00ca236c0f886e915560e1477e879903361e3c21c8f61156d121658b84e9097a3e8403291f906fe0bec46f84851582236c52b8ab903e20d3432148df93662b1446f8acd069a07c437483851eda471a48ec41512392c5e4ed831503661d82327c47f0c9e41920e7c14900ca00740fb8a63025204ac0d0805d01ca073c1e6852b1e112c568598bcf052a08fa589cfa10c6d2c3e3cd8a9a961b0c5c57d4889853e0c64043822b111121b672783e288b305241018425085234140f042e1805211645f4414d8c9617a471c83bf1cc605344368af08477151479f8e52847308ec11c874b05c12c1e00e829f0bce126a580c02703ce079445c4005800a2c8a57fc005174d06b600281ac8a4700142914477800a11da57ec0051cbd0eae00283aa8b2700142c94ae7800a2f1a564c00522ad2af60028b16879300141e44817800a205a1e1c0050785176e00285da92b700144ad497b800a25ea4dfc005137d17f600285fc934700144d142dd800a0b72452c00511490b8600282e080f3001403c4a9f800a3f5253fc0051b9929f6002916a94eb00148aa4a6b800a2e0246bc00511ad0cc6002833094d300145644a47800a291a312c0050c4929960028a6894c700147184a37800a43f24dbc00514d50b0e00282c292ef001485541cf800a073a343c0050d0d25b60028abc92c3001453e493f800a2582200c0050801047e002811e8b9300142e44939800a3c5a493c005183d16ae00285aa8d3f001434f4925800a3cb2490c00518751a060028680923f00147a04857800a215a46ac005153d22d60028a7e911700144454897800a31e232ac0050ca922460028c608d530014354488d800a30c2443c00516c5220e0028c0c9103001459d487b800a2b9a004c005001121ce00288828bf700142fd4871800a25da436c0051271219e0028896909f00144484841800a2232407c005110d1fee00288808f73001443d472f800a21ca392c0051cf11c8600288708dbb001443645ff800a17fa36cc00510cd048600281208daf001442746cb800a1ee2282c0050a09140e002850283c300140f0469792121244510459f9bc2119c6f3451b86363742237c1231e310e560088e7a86270c4c643839488bf24847be439f807639ba189c3130c9a0e7c6e887ed089b0dac0c18362873f092475543958ebe3aac032918085730bac189920916a60ae4610427983e217540698a75127d04de00281d3051204da06fc00504f209d466f8011003e037c36b437d83ca079c492806511a90dee2ca8af486f3001458b8a7e86ef00140fb8c0086db00147824353a0923a2478d432d9cde437486142ef800a3a7a16cc02f08dd0ac62a88b7e84ff104c8e442698ff64912131c60b207d089648f89a68443001451b41df8c0247720eac07b00fe2e320e6c2bf1d6a006c48d8a3c838b024c2cd8eac822f150487040059e560012038c07b00fe00a202bc543022e3a62002c1cd00e200145978251173e015c80f825717fa306c16982c720e500160e28071000a095c0ea8c2916610756038822b038a095c5838bcb038a01c40ea8257160107160e282b1045607145c2822103be11a460e41df838a01c416c41c58456249c134822b065a088402b837906fa077c131841518d241745ee81c50449098e01a80570ac629920efc03500ae158c5d0841514c907163a9871121f501c6115832d039a015c1108067000a08b41bd837700e2071407580650a7e196c18e825c838b08840e68bff000a01c40e2806700ae08b41be8512838b015c2b180310bda1c6c2be84150ff21d6c87c860b174101c65cf807101d60712038c071038b02b481386970bda2dc4644845f173901c602b829b1ffe02b45b8841305de31fa002c1cd00ae08b4115800500ce09740e6839f04562e94002805704421b740ef837700e22e7c305849b01d61132038c39f0b6e08ac5d28263039a001402b804d044200c45ff83950dba077c1b6837706a62bfc5c48b7d0122182c24d80eb00ca01c487f853f184a1c84392827f050239b42ad872f12da2d7c09f80b7101e298c0c681c486a7015c2b1804d06ee0092131c22b065900161cf8ba5000a098c16cc26916250ac60ea8b4884d3043434b4263839a0e7c5d28005056208ac2db822100ae0de41b6837b04ae30ac58a8b0715fa2c3484c87510eae39f43c681d5203e2c04587809105920c8413189b704d20a0430582d90b3e275c1a98f9885632cbc12b8c1a800b08ac0e68bff04421b2c6168b9f006e394c3a88775203e0b2c5ed82f100ae2ff400282d30642146c15846cb8d9603ac34b839e8d9708ac0e682f1108222d449382f10d961b64335865f010e237a493c1cd209522d61bd8377116921061788057045a043412e453f809a00c429f80838ac6020a1cfc22b065a08845dd8841174208841cf853f00ae158c01a90990ea61c442bf857d0cb617b44939027164a03ac8e7492784420e7c02b825721f63072420c22106f20df442085990b3a09d42348b7c9083088420a8035073e14fc7018221073e14fc20a837906ee) (q (ReplayFast.packedGroup 6 0x13e455d432d8b4e154488e85ce855310e45244153a10e054c2138425055210cc21c836517160cb21b2c0730042105428684671506314425584e706ca25ec63b432da10e0cb2154c153210e008403984fb09fa13e41548ad915e610541fa8abb086a18a420142a982a610942139087004201cc5fa8af120ca1b141e1832d082a368a0a9c153210e0aa411d84ff15e24194506849311f90aa611d90e712d20aa4287850d07e625ac71784768553008403984ff09f2436c569841505520cb21f9c9690b7e439c19d802100e61af427f81c103761ae4287850d09d2139c004865520a20cb420a8973151a2b541a4c34922890cb62018020847701cc27f84fb09fa2ba457584e904762ada0a9c02100e613f427c821d0eca188c8678153210e43b459a8011065a0fcc21284330e262b6420a840388ce31ea1f9c96907fe16fc2908b6b1ef90cb684384ff09fa0cb47448ab6865b421c27d84fd09f210a4212871315722aec256850f09d22e1c09841538eca433c27d84fd065a054c809845707e62ae2196c765219e0cb40088623092e3c0c32b857f08061d94867832d0022125c2bf839d1f6612a427f84f915a515fe3b28623219e125c8f18f028953008403984150826321224bc4fb09fa13e48098457084a10cc24b432da19e188c737832d21860d740c18636892f1c4c579445789fe13ec27e8e8915d1054e0a980110146253473741538c461d94781865702a6115c212847e88af436c201c3ff1afe16aa1f9c4250e250d9e31087da86cb01cc01080350d0d0bf614d8ac70b990abe212805910ad093627d84fd1306251405988e4847713fc27e843f086625fc56780b311c104964ad8af117f500860398021024a08ea121c0450a1e29f401f8afc824b090c56084ff09f613e40928c4b13e227cc4f684e708722c4211dc02100e6090c5608c41024a312c20b89ea824b13fc27c89f313da10ec21c85b0804301cc121802115820f6458c88db21f20492010cac1004204961158b8e80432b043a887a9024a30e4212824d0f9239f481b8bd1004208ec5b28c4b05531544417865c84770c7c8678bf105920aac1548c2308ae1abc2018c3c80432b043a887a9024a30e481b8bd10122236c1ec8b190a8210943ac87311cfa1d5401684ff09f231040108c4b082e16744c78ad304762544585831f1dc61a241b28c22804310942a88fb3105e2eb485680211e3e1a6435087d50c4211cc535424d89fe26aa121c24304973cac61942439e56090c2a582550f621d6c1268c4b0496180c61c85a7175a18a434c86ad0d4201b436e871524564474213888c84ab295c32788de849b3cac1298a7a84873cac27f8c470ac20ed43d8870d0e521d6c3f8824d189614f41218b19005a43e45c78241049e1d342bf8baf18160bf4371424d9e56311c1da855104962dfc61c424b8f5a1edc27f84fb0126488c1f9840d0b3220d46204243988e0ed43d8875b0a7a094448e412589fe488c91483ef081a2f446258c410aa21aac84e407380e63cac5aa4073824a2d6c03984ff09f211ac2338b6d16ce1f54310901b08ea0abc5b0907f02622ddc53184e90485049609287ad0f6e11ac2338b6d16ce18841578b6107d641fc5bb412594ae193c1da8b3f049a2c0a039c07308d62db2039c12516b6019400e80730f9e1ea4125846716cd092e3ea8621203611cc15784a716c20fac9148b77168a15443558a6b0c0e4052039c07316e604945ad815709fe13f427c849708ce196c32f8b6716961f54310901b08ea05941578717095218dc5b08b7703c2139c121c407085a2b4a039c12516b6055c27e84f90a960f5c2b580730fa2125c233865b16ce17f42cb4073824a2d6c0ab875b04aa2c0c018875b0e520f5c039804b009a2b7c59f83670486092c5a78b39210a2d2a12ac12516b6059c8a5825516960d9c59c9085169d04960ab8af7160604943e7870d14ae0ed459f824d849a2dca092c15715ee2c0c0b38b4b02c600ec1d98065003a13f427c849708ce196c32f8b6716e61f54310811d024a152c7e28725055e1c5c1d580a110e92bde0188b990c9d2b1630d811508ad2b061e9902a9153015402988a891cf027c04e88e69557031c8e84a87820a4302541c4fb155929ee8a08b8e94af13fc27e91209437096c599491da1c22e3a46dc3d307ae311a343c8db0d0d239e5e892291871237e5d7824d163117e62fc917091b73a841da45b7815a16dc84085cd110f1afc27d81bb03861ae427c8fa1223e2bdc74b88e690af436c873850d0ca920be27f84f9087a10d450446878a862d1a327c4ff09fa487a1f5c40707d5190e01785451ca512167798fc504061c044439040870b322c650841519490dde88689b08687353c20a8d58828b00fc508408b83e23d2a01fc12b0252019401f843d1f42007479586371afe31cc5e7900f030610cc40c81b103660fec80d8c870a2e022c0a2815d105e0e148b6828b127d022e53180e3053d00fe045825701160ddc032801d00a61f9c573834303661d840d880e1007e3e848fa827110ae286a1c2c065003a0fec13a882e86ef0d0c1bb82b901150dde0a28a628687022c03d808b03ee019403480e10573019400e812b02ba0dda070c065003a014c07087e6839f019400e807f00f60dda01fc03f0117022c8208b12811713a40458149039e193a0cdc31b0c6d) (ReplayFast.packedGroup 6 0x27c3e0837116f63ec210dc47d11fd08660fb81cf21ca18e2001c00306e5077600190d883b7000c25041c3800630220ddc0030e3106b60018748833b000c3f441858d4a1a7428141519d660dec47f40c583ee2af410d40c18d960bba02ac0551f9d027e47d84911401026e24a889e80bb25c456584e312dd00a61e683ca8043057c0b28aa0802b11048d88dd5007e32ac86d40058a961fec29d40038042000c0d3800512aa1de2002c021034e017401081a70029000e0028003004200a4032801d0136027c0ce80090fcd027e002802900ca0074010804101361ce4514409b8042026404d8b870e4a1d943ea8bbd11ce30f411d8bf0805300a402ed189004100a60018021008206c48128ac1187a119462040038006092a002c0050042188478180c1005203140e485bc805300843108f030182007408e804100060264014805d08d6027c62a40c58042188478180c102a2074404d80c482a300843108f0300060784392847523a211ac62a40c1823a010403291a31e8606740d380c10fde05440f041058a9615ac83740c78dbe031c7ec88a91f9d01de03280c6800b0084233846b0641000e27e81db0006001403b8105164e160c63b410580420104812811d2036188478183b3004201944308fc5003a1b1436686531d5239348388637033a21fc35940778006008403b810503b631dc00280c723a211ac6404077800a076c010810500ee031c23581dd18e101de0108105000a0ed438687f10ac2429412b800500422aac1b34005849a00840018c47076a1eb43db81db187a239c04f824d0006076c61e86210766008427c800507c609540208f032036047431f81331d523f1c0a4901700ee11fc9208f9314b500161268003188e0ed401087ad0f6e239c74d4003800a000c302854b021317e453885c90d96483a001c003030a042450d418582160082002c00307c2001459980210216042632787ad0f6e00840848c6b24522f7c02091068213489c010400580060084056860514922f0c00288870195001627f84f900ca10dc21f8185126d000e12d824d0006001458c409fa3a201949124005849a008432787ad0f6e239c010810b07d9000e0ed8003000a11ac13140058006150c00281db07660084327870d0f3e1f9420881ad0432042462f8c71013e3b2c82b92250d960104032843f0ba224ea084c1ad0ada08642a580210c4214ec838862104320084631809f0b5e0104781901b07da0b842588109110106b632787b10e5200840dd81c3035a0aa20e1c64f0f621ca45db888f08aa30420ddc1db06420082002c5790376070c203841100090c862438c70800b076c002826285532efc447845506cd098e0108b27165606b459040058062193c02787b10e523a8c0ed8021000a317c4348c70800b0084002922718c5001601081ad23a206c400241c3849a2c64126864f0f621d6c1298643171d06ee01080ad0d7e13fc0dd81c30d7213e45578aa9087210ec55888d91c9617d2001c4ff09fa150c20383eb00061ea41db879f1ae50956010810b0c1629242db424d8aae393c01041db88ce008423281db158a3cac620914d17e1076e3e587ab08ce3cac1da8255188d0706252896b1149054e8658a0080e7184c2814021804201cc27f84f902a607041318409082a0fcc63590ed0aa21aac5fb84f70366076c613824d152642741908bd6849b07040a9826307e601cc0108409082a31ac355908f09ee09341548365086a1732154c1b300da154481790d3078e1202131c1c109f22802126c1c109f613e456184fb09f2070427f8aef02a610d41a48adc84771f3456241c180e613fc27d826300ca00fc12681c111c626040598ad083830934131803f0406054c35e84ff038206ec35c823b087a0d245b4897315aa28ec52f423b84c6080c11d86211e06100c5b486368477054c131824d0552139c209823a85533d6c01f909f09660aa43668ef2849b0934219826302a60fd401f820316d20fdc209c6370807192c24243f78d7a07040dd86b909fa1f549218adb1eb62a3c8a243f5849a10e40a9802100e6102420a83f318d6139c2e6424d886610e4131803f040601940a9802100e6406c12685171de61b142888f131506102420a8c6a87e7008403984090826318a131c15309fe13ec1318433087a0d2456883f309fe13ec1fa8ad0869300840398409082a104c635903f18c5098e0a9802100e60d242048415082631ac1318c62869301cc27f84fb15522ab421d834909d242e21a4c4ff155210ec27d8aad02a601cc1a490b887eb13a409843f382620d2644d91b485531af427f81c103761ae427e897f15da0d2454841538552054c6bf83f31e1a04c21f9c153055235fc80443c39afe0cb431b9041201204c2196cfa11e1e04c2154c153055212a427f84f9065a2b4a1b3c46b18310cb62128429084e054c15484a9065a00841d284f906ce406c25784b107ee0fd444a83f31b46192c365915100760f0a1f9c4f9112a0cb47e28721182a152c1e1c94f155d0d9e2128153055212a419684fb09f211e4578847b20ca1b340e884b715f2124c49e432d89fa13e456c42a98b4e0f0c2a882a90c423c0c80d8367095e01b446a878b22e10aa62d383c302a60cb4154843514910f0e2a886a10c0e171a154c153065a109c15483650b4e154483d86ad0d3201b446a436589fa))) (q (q (ReplayFast.packedGroup 6 0x19c14a825704a233fc66d865f06520cac19086e9145603c446c432b94ba2b34179875f15010ca668c8cff0cbe2a64522875f058e1d9467c43218dd20c84455895d01e30344078432189ca3bb47a4430d819642e41b58e77192234642f6830d1a22158419485810afa196c29e83211a350ca63f8870d249e408c68a846d0fa90c865208fd6861b0a5431b875f20922b848594305806a00c401b8c8a85d3283447e830513bd0b960f881eb11ed0b8674883d10ae60ba216ec2f311e50b162aa8e8d12810af604f82bc82a305447c942bd85e2444c76d42b78d361a8c28142a980ca021c2ca88890c1e3bd444842738636019422480870d1a16547908f2b00c20f8a0d1c2a12481040e1008149063248ec1ed8a88813300ec5f0810317d6068c04c872084c7061419786a8818301142ac9213018204d20e8c6c70daa21c462441b9837210ec14981d121b60a6c7d08ff91a3e18ea0e8c29b1ff2096408783a9021609242b385eb0b5a0a5c06785a304e620340e8826306c107462b3829b0b46033c12d8c95224a056c14b806503a2299c59e88f683a3159c2f585ad1ff21b3c3638e831efa07445d18a6484e70a6c14b85d30af2019447d8a0313ba07b4422826f85fe26a2131c6af09ea2dac3424015852a0a6c1318441110642cc14d861104c62fb406590a91d360054043906284c70c6c3da41a787c6155c436408b8dde022a064c43507b20a6c02082632166032414d80cb1e36069c4078475052a0d4a131c04105360324010c09900422f92029c053086109565178d0d11b90936008801915ce0222125c5030cfa100211dc4290cb1087611b8842843705cc5ce41df84062e1a0e6d0db09da13c20dbc8270cb1052e032814b139a051a0a5c11f0c46198c37b8311057e048c00f8330823f046c1cf87650236047c093c30f0261047e311811f1f4a092c09383e30eca18e42ac8fa904ba08d417281df0309047e093862303f218c404f824b024e1a94311821d023e052c7e4835b0476188c35281270496027c08f814b057e1a7435686311f920ca40db801f06b63ad488083bd0d5e08740c2884b0436073414f421b886a0caa0e6c087048e0a3c0e5851111fd06de15f801b1d6a44041de821d07c621cc29d81cd104a16d20a5c6310296049a08fc1b7010a0a5c1f18361023e043c0808437057e086c16e866a8497049c3118557029640b415f414b8c4618e4326831103f23faa093c6af0d3a092c3b286a510ee188c318821d0f16179c0938e89049a0d6c3f6830d0492052a126c313049a0a7a093c12710560e741e78460849b46645e0424b8eca1abc352824b17223c34497424b8cae06147e38e8910561abc311812708c23cec217869d0d4a195400c919684771e2c401411f821e040408f420d9342009c4ee89ff041a26a210cc25d052a20020fcc5951f4903a614680e922f1046e08d835d219d04ce14482728237046c86740e98bbe03a208dc1f90a42188c7ca867b02f6046c11d8219026508ee0fd82910612235a099c23b0266027c08d831d056e188c2308fa1223e345c11ed1e3126104ce08d809f1d120c7208dc17b1f2a07e42ac854b0a42086408d412f8c02140a08dc11b02662f9401d812e843307dc7918b871bb507e604f8fe483571a6435081510a0617ec2a8917082ef0194280829e82a318742a880c18c72027e318809f0d321ab403680c10b8a212c2fd40c18dee027c34c817701821ab403686310d523b9431785030c9248ac88f90b110ee16a415e8f9522261aac7d081511f5e06ac3bb81f908ce38620fcc90f08ce37746d882c5173506ae53089d308d6119470541518d52398472a821902a105de04f863122e1027e317863103f205dc11e831b013e04dc1dd8be50bca1a0209bc29b003a1e2a04fc137047a0c6c0d586af1f423cac04f423d826e18c431781f902ee1b540d586af0d3a1bdc7f58aff0bfe16541dd902b101a27aa0fcc1370d3a1aa431881850dee03040fc423b9f4223fa0fcc6f710ee3e847c281a9033e3ddc032812902560eac00e884b17e61c8412e889104de0a542da83f9089507660ec81f8843700243c041f98db6120c51c41d987aa1b6c17f8483122506ae0d7813682ef09f440885e6826f1bdc76281371c2618b4317891b03063e5433d806d0c623e843b290c317f20dc46278807007620f44518a3d21b504de115821b03f201b431786310dee04dc0d58065025605dc34d85030bce1e2c423417780da164c0bb807b0b0e08f412e41ab826e086c37b8ec51f4206ac5f286f71e56100404fc80d013d06ae10d863100da04dc5f281f90dee3b143178fa1097a1a6c1b884010a0620f42f3809f08461f0209bd0cf043607e437b8ec500da18c436686d50c96212c32486611f2619341b881a1035608ec5fc886703b204dc4b585b4847706ac0d08065025204ac1d5801917e629a412e823f052a2a8c2da882507f2112210dc1f900da1bdc0d88f930d6619dc31786310b1a3faa0fcc1f906361bdc7628fa120362f2462d88fe83f30c6c33186f71d8a01b431786311f4207e43c585030d36398480d821a83f30c5c18d86630dee3b1403686311f4208ec30686b31cc2395433b8be5203611f4474849b03f20c8c51a423b86223f241228257049e0c6c33486f71d8a01b431786311f4212f434d86a9107a179c8f3884701d6) (ReplayFast.packedGroup 6 0x24120dac1cf036a077c32581f7062e372a0fbc1df0b2a27d20dac9e5036a3e8451281f7069a26c20fbc1b51f42289437481ed070e1e4c40281f70926288c3808819238e28620fbc1b51f42289426f8a0283bf124c51141cf892228720dac157026106be0138a2513ca1ba40f389d7068e26c20d0c3bd1405067e24d89a882fb0e3414f417990ca28120bbc76104121c242888253042e1abc3f58c730ab20546425866a828b102c5bc412b8ec200847a241298c1e3b240ef411b8fe63edc14140e58ed20392010c10b00420fb2072cc971d2a3352071c01f22b103167078d85197200962b18024817f046c31b4079825600fc03280bf063601e41d88b051d2501e603c8129017e0c3c06282bb15ca019400e812b02be054453180e501c6068481c84bd062a059c18d82f1028a00fc0fb8157049e091414f8f2b16f63a4c1f180090c02184c3f386250146284477986cd1ea61f040bb8a67192a2a94164894919cd05de4ee89d1067e0aa2062c129025602fc0af815114c6038c0fb8abd09de03120a8c079017e057c18d81f700ca16f46968e55036a05e40a8821d052a05dc0cf863682ef43bc2e688a7051d054605f831b02a218dc305817682a301e40fb8065017e057c2de81b502fa0c6c09481af0c6e1be40a88c370cee11f419189fc835f0f1c05f40c580f202fc0af830f025204ac0fb80c5109e14c40bd863d066d067e03c80bf02be0c6c094812b0c1a05dc1228fa9018a2d5a03cc0bf00f2019400e819f03ee073c00487e7014604ac09480e5035e06cc19e830f06360bc401f90db07a62c14406863706ba3c44154c9a9137a27fc3c489d0839f02fc032801d025204ac03c80e502ce051401f81cf0146436c1f190c507fd073e05f81b3025204ac03c80e30636067c01f815f078e18042ed8a10817f02fc2808637017e0c4c643819f0e060a4414c8145025204ac01f81f708060aa41d584cb17061c8205fc2b9013e075c09482b9028a134c0fb809f00ca02fc0c1812b06c6038c0e78ed11222183c1158aa304ba3b3477a8fc9096600fc14a844f057e0e8e79583e2857f007478d83d307822d040d882bf1ac20e8c26444d383ee051415c84030306433c175844700ca00fc115829f04ba42a4043864b1cad132e0cf87b9215d12ce26582b9030600fc032809f096629bc52988d31d9a3cc2265c4cb0d120ae40c1803f00ca12cc76684d30ce23da451f44d38dce1a4440f87e309a6233428544d390421e6c0fa838689971a2415c8183007e01944688a4f14862754374867109661a445878820896700fc26944478f721e0c11f42b9825204ac01f8065003a132c043807b05720394223421d80ca007410e4145896616540fb808704b20512265c1f7028b3b440a244b38c2200fc45b44ad867a3fb44ec44138696009a197c4131f51021614d80848477103c19740ff81fe08ea070c0e11d91015e20a805686fb192457f42278422089a04ec011013904ce050813283a317dc0e841e383c60df2012c04d00490d060c5834089570e5c3c3415582aa140a254c37f15150f262a583c880f3059403c44a1877a232224dc3bd1165125e7958986890b16e426f84819e0e470223fc4d91d7d11ee37391b888ef11dc01344798372112223bc4e30995118608d8e12813b007c04e8b5688b703447ba8f550e6a1adc79e4457884a436c4b490e70a1e1434004865480df03440f886f3153601bc3c885791dae14dc12e44559f060cd21a9c43706a60f8a217c2ff13d110b68c989b68497109c125442382be05940f04305860a002c650802d19b901560ae8054839f04d40ae81ce882704c404f8c728113022439082b9023204d2201c51f0a5619247f543f98b0e25b21fbc62108b50fd60f883da87e7140c49f8ef487d70e640e243e18dde1bac4f243db8dd248f48e343d58ce2202434743d18b7e16cc4bb43cf80f622d21e6c7610e0e22da029c05900a50716016853d0389030608e862101810f2e29a85270b950f1e03285dc877b02cc01342c1803e256416043bb8d0621444b343b78c9a247a0dbc01d0bce06da1dac0c907c50ea62a28df6873b342476084528353067c0d481e086f71f5c75c83fd23ce2fcc0f043738a524642195d123133900a62168028857f00747a9908d208d0aee15d862b057d021604284370b9a0dcc1eb837b1ba20cac4d6878086f73cac2e6810b0aa2172c2d385f914e2019481f82c506f624ec032829708a62434350862686f70b144a94373810a3cac1f1859500ca0b148a743718aa616941d691d70aa21aa431c4367946247021a4c6dd10e60f8a195c25d05260d22162c43d06e20b1421f83670ec20a7c123903f06550dc6162825706e21ac48284371887e162c162843d053e091c195c43d0aa241447c886fb22750b1682886ad20a21bec21f85510c16172c43883ad16fe0cac1b38761207e14441b881cb05890dc678786fb0a22071c8958761086609748c089431e56406c1f18781121a243a1b3c43f0aa24144305898506ce40fc77143678df60eb458381cb20fe14421b2c0870c1d0cae302854906ca10fc84d8c4906563b8c28881cb053e09242f143658c0a1bec2e643499e3611cc1a9433181a203e477b8f8c865f1514424432b8c0640fa157c3d9055d0ca630583218b9a06ac840430d830a344a078c36b217239dc0658d19061a)) (q (ReplayFast.packedGroup 6 0x90c21f810b021a052c1039201009203940db806504a6261c0ad865f1265052e21f814b2042019447c414b855210fc14b843b00ca0c74491814b0c6d0aa61498207087e10ec14d87010cc6480419185031ff2248419282a906d90c8e14d8701040e4804331869b0646129c903836c86472f3c5ec4155a1ce25a41fe8e2f12d6078400c801f02a90c6607e87b2860310fc81542fd80f20af215ac1150569087610e90c2857f07b424042b18c220ed2138c06515ae23ea136c7fb242508166748d83082a36020fccd090562114a0dbc1b70876342414b808513b620fc4f941b79a12021417e90da82ff05fc7e7416380f605740b1803b00ca091c14f827100ca007407383791f1505fe0b1803b00ca00745738429116904ce31b80e986261d94032807902c600ec0b381350e5e007c08c81f91afe480407484e70c5e18c478086ab0d3625ac0db837d1ba604cc2da40e983f2058c90084bd1afe01e401d8135003e20a43978c87062601940b38c73010e00140748f231dea05fc4e78b01004e269c4dd8fbd13f107e603c803b026a047462d80871cad042628183450971041618b82050b2a184438740058a9609b43088109000a01b408286391f5218844ad410984da07e449d89cd0c6d032e1368109087e032a092c34319b10426092826d0c2204242a590450ad24634002810503f221ec49782612269049613681f912610016002826d019707e48a7400584da18dc136854b1fca032c308888b0d5e1a947d0843f0b1214441b08005003a25e2065c2910196049438482be824b0c8c14b86110196007413681050a960492065c3010d5e3b8c12c81f904da0a5c18c91130a9a032c6d1905905ee0e72180c25904da18440828297003a1d842278fa906010c8e13681f912750c6612c854b04da092414b801d1fca3ea4328430184da07e42a5858f0c42256c49d42bf8c2209b42a58633122a10cc490426d8c220afc2ca81f90262113c2ca8259201e1124793826d15f60a7a15fc59510d616540dc83f884db161c330866504b220742f483f28473042c89241f983f201941368611057e08e48b942bf83f209b415f83730cee1b2a15fc26d0c2207e4032801d07923c3c227426d84b60964307807903f2184412489151d560c0415f826c8603092430889151d561d942c386610cca0964764860f00f2019400e854b04020f3428283690cfe3f2c4df42bf8d9e1d9412c836b066e269c4ed89cf070626ea136c611122a19943fd8c2083f30f740fc825904da165412d8ed30faa08041b285890522042403c8065003a152c2e1900b21a60afc1808ee313150c0603c87eb10b213d215fc80d0fd612d4286839283f3165431b826d0b2a096c185876504b20d94032801d0a96162433f8ed30faa3b24084820100f23bfc37e874b0fd612dc0fc861d188a29fc0088401101a4062145cd8508ce361a136c26d057e165403c8065003a152c81d828b02123f9431c8fa91e02187451b82f301ae284413086fb0866249453389fc85e701e44aa428b80f20964145426d80f20964136828b8c1e04643ce426d80ca01e415f86a50d3a1b741798005803a2ea41b0828b04da0012179c5950a963f94177c0791cb50b364c48476857f165431b42bb977218d20fac1f103ea2312092cbb502490ae60f881e7115d0aa65b491348507151c1d44239803a16341fc85e108f1052614d801d10be1b2a014c14900fe066401480e2845f165418b8a88828f182c0a3421d80f239ba0ffcf3b1e8e0d820efc88500f220ca0a3c1df028e113c2a88085028e0a4c14b80650796173448f91710d42052c331831d047207fa10bc5631f69051e2a881470b9a07de37d86ab2331051e1b88147213611248ca83171ef5077e79581468137026c46440a1814202a4218402990521cbc09a811d005107467068a66839f40cc3078896836b27cc4fc88f9098627c20a8c70302a101ce227858500e506be47b889f113223f2084c6110a9604240e886110b2a2d6435082ee83472e6428341a18196110401f91b0833301e43ce419782e202cc0cb90830e7e1ad43e984a280df1e64037873b1f8105960b2820a828f0214582412197563f3c56486d081ef07840908a76810b021414d80f70d321ab435588a70d5210fc0a340f78536205a06dc67110a5036606d80d91bf5036e06c8a1301b6009c01f81ae81b706d40e78a25034601944638a030316036c0d081e513ea10cc50580d301ee1cdc3a08198839f062c03288c70342280c0f280d91426073c50c89f50866282c06983e701ee1cf440a41cf84062da20dac0d9142606be2418a1c83470d444d8410389ca2ee206cc1b5120a073c50e80d90e123b8c0d1851710c2040c1178624834706d448281cf143a036418a8ee30fd61d8206cc1b5120a00fc03288c713ca036451190410626271c4d884bd004e079420982f307021e640d08ec681b327940da890500ca231c01f802703ca0f840ef8a2501b2138c7a4879507b61df450c81af13620dac18081a30599077e0da8905007e009c1018065118e2da47878a19034212f40b89083082626c20e7c1cf004e135c0fb89e51026077c0da89050626271c17989b083ef085c0fb81b5120a0524100848f14460c6462b851a842f192c0ef41f7944a13544fa81df039e06d4482810313ca03647b441df891e288a0e7c1b500f2) (ReplayFast.packedGroup 6 0xa644ed80150532006c00c82f11c85006614c80150c22006c00c807920f1006e00a8299013e2b840da80730219006602e81b6802b0a5400a808302ea0c6c10183130c9201fc22390b2802b00540ba831b003100560988299002a47d4305843913d6006c7d58be507fa40ac533401b9e4e403a00cc07f216640ac3088f7908720a5437f86cd0daa192432680151002006400d805f00b625840dc850f088e291a0dcc60b2402071c62e89ea836f39dc0864073898e12f42f6889305321844305829b00ba19e431880730df21a4c425836103fe16cc72841b5813e08920d0cfa90c6e3c0413d41898046113a0bcc00504b9028610883ea813709f487890891a860a1c69d40538456014c04d90d70141014e1948e23090e014c70f841102f102860508e0e8307095c01e4179a392358a050c0a108d6387a050cd630a8e346487087510f52182c3558551014240546d540a18c161aac2a88bad1c2a10247b984670932406c70d409b9a32358c7118f2b08d2383a029cf2b1c1d00f601e8087014100f614c817900a601fc308807d0136196c37f8af51dea005414a875f007a0f7c40083350c22182c1028125235221544be9118813705e403f892b00a610d414d80670136043c50680f11191026e14a8053086a01fc14d844300ce41d43cc873b1332026c087417985323b6c3088613053201fc57a875f03b1043e03f8a1f13c61bbc14d806700a63b5421a810e82733f9c49d40f183e63e8c41640e1823e18da050c07900a701fc498861101e1005e7f8805301e201fc86d90a91baa1a4c03c87d5002d014e02980f100fe0a6c00e86931dea01e401d87d5053201ec5f480e9067a1312029c0f100fe0a6c2c290db003a42a46ea8053014205e409c8e63086209dc070884d039904e66948183027105e600a860b20d22032029cef50dfe0df434980f100fe005414d858521b6182c029413989e2129400bcef50dfe0df414d801d09e213b400b84f680a7007403c803b0faa04e4029880d0b6a3d4c279413980f605fa078d07900ff3fc4308829502f203c414d843d027210e414c801d02021d7c79a807f04062c7403d815d06f103c609c843d05321c14305829b02021d7c33586470c623cd401f80f082f30a6c21e861104a20a5421c829907ca06240bc9103007e2c0445d89ed025a26520bcc75f053610f421c81390532007432c81791e69062621e90c9027105e603f8203079d04e621e843905320a6c3088251052a06843058139224a27aa09cc29b07ca276c45d89ed132a07c4096c331206a4132087c9e3118a38a4504410b81663e72037c1f101a201ba080c10102162e42080c10f02020a544ca410f853622ea080c60b0872442c14d89db13da27dc37789db007e04044f590b91f3a3d6439a833d1cee1efc130913c8217042c08784391261043e17d82f10a4904367b489f28217042c17882fb0c163f1c74485250856109481586130c4a2034868410b80f248b2080c1e503e2258a075c0d101a628b2066c295209101be0378a9a801f003c0964083813e04c2011c0230a5e027c04140cb882626ba024c49111ed008e011806511f60124065802304dd032e011829713b902164d782ff12050126024808380ca04c2024c0650092008c14b893511f6020c14d8491155e2a745719001086e47042ea8ad28107043c0858023052e012419e8ecd1a5a12f48664023852e01240328023042a0a6c06c89af136a1f642eb82931319008e14b804900ca0a6c06c8083010a029c01188f712062e541a68f6880470bfc4f18eb703de008c35d87d8814f27a417f8908810b0a6c06c8ad70b7210ba041c29b01b2012403280830b721a5a041c1390cb6020c14b80851e56012408680eb196e37dc085810f0472032c68481c1235214fc053820505260d4a053c9f913e6276c8fa876c81070bc402482970312042c31b865b010a3cac08680050526093c1228101060a05e40538083001a0e1464a8855059206d465340a78c6e042c1788049052e06240028293049e0914080806502f2198c333829b01b202147958319130e16ac25e8e8f036a477c199843713b20332041c0eb021a3cac042829702160bc40248189049e091431b8101000a2dec0db865b060a14e4053804d0105029e31b810102160bc4024829703120014149824f048a05e40da86630cce16ac1f2829b01b202140dc8437014e2de419985b91d9a362a0dcd0db162210946cb41b5852e0124032829b067a0d8c879868523e210dc58881b4836f2034552802503a206cc1b54179821a3cac1828663010a2dec32d82f1052e012414d80eb201624e45848c9506322a9479b846323be15740e884370bd6098a080c10f02020c446ed4139852e0124032829b01b204e40c48a2702f2287c30489e682f3466c0a1cb43069a3d42042c1d70286051c63e8085009201947728bc0828731f47d38549010a06e402480650b0e41b434f41398092050a066c17902723b8406641399ed223dc4c9813913d105e67cf8a00819b278c06681ed12050336066836682870a6c138814302f1052e195904d05d1037637983e113cd012621f89eb009207dc7d3404981ba01240a5843f052e019479a80cf800a2d4a024c7010092052c149810b040e10ec086829b01d60c04684912514f20494873896905060df4067846310ee224410240498202)))) (q (q (ReplayFast.packedGroup 6 0x42c44878017010e076200ac62f0c62027c37b869b010604dc0a488770d5207441288295032e00520e8c6d310520862041c08303a2096436a809f0a3604c20e8c00517d9020e795869b0d961bdc43b86310d56020c35485030c92192c0f781d103da36fc11b8825050e13420f6c69b0d520744115817883a3020c04f8197810e04c2041c0830d361abc3178631013e1bdc03681ed026203a435485030c9604c40e38c8703de21dc76488290c7a3c0c4d1833709da10c41f2819704ee27bc4f889cf08ba009a041c0830c5e18c4141813703a2457403642838d361aa435782830ec2321c37b8f770a050a0e04f81310d361aa437b88770eca1abc0e3833701ad071e0e381d31082183a13dc6450a15072e0e582848217079408540dd8bda0372071c11f14e5004e00980e2825713a409540ff814603fa0d5c1ab1d89092e0d5835f0dfa3b12108c2830311071610881c4847f169c1bd423d8496249a044c03b0111081e11e893a825f184c0974073840e1a0c039827a801f08fc00787b8853f183c177429b83ae1aac2a8860b0246172c787832e852f0b14091427f807e0e7a134c27f1409048e3058551213600140a385cd149240fc1d685c9064206ac3568e69076e3b94795846f02460fdc75e8445004e082c3bb846711fe38646978c8704d106fe0df8fda85273cac6ad4201999e0f7c18c41ad86ea03440d641f58c1617b46fb8da71a9e3f0c68041b584020c540438ed0832f29544af8a59148a06d42678196801345b400483e280e707c40394023804607d2145c023057105fe011817e835f008c0d74165804643a20a8c02302c9007600e815080e300740384029803a00a2090c0230241038e00e80e281ef007407b417d804605f2142c02308590a0e011845484ff008c250424b803a092a044c023011109ee01183ba833f008c0cf424d80460932063c023018d0156011805484ef008c58041538046054a0eac01d03a909d600e8b8c84e3008c8c0426f80463f3a134c0230681098e011851280d3008c03442618046465212fc023088507a601181e884ab008c6f44243803a3d4a11cc01d17d105ce01181728437008c85c421580464012105c0232031081e011885083ff007442641f780463e0207dc01d01f5060600e818083df007442541ed803a20f20e8c01d104d073600e876e829f00740a741c180460a7a0dcc023041506de01188d2836b008c46741998046232a0bdc023116505d601188c4822f008c44f410d804622e2080c023119103ae01188b081b7008c45f40ad804622ea055c02311b1026e01188c28117008c4604073804622b2036c0230891017e011844a806f008c45e401d80460072000c21f0002017402982571fe200dc2cf803b1fe20b1c02f806508ce3722032c03b0439017e2a8860b0a8201b46c28dc50e161d9486790ed0fe20b4473680ab00962e3419c845f114e09a201bcff100bd000602e824700ca014c7f8805f028e167c2a0865f006e361438591c50fe2000473680ab05a20b4c3b28dc4806f00dc8e2828a80cb3fc46ad84671abd017e70884671c39017608e803b0332409202bc0571e5632e202bc0570456327a02bc05d1922015c13f8cbe80af0174002805300ae1d643d28c911f72119c2348cbb197a148c660405d9e5632e42358487197d016e00c80d880af150487c90e1192100d629e8ffb0f421c4423480351962327c3858241194d00d60ab8469082a14f4296804d006a34ec1d280c1051500d6120815708d200d47fd87a70e521d3402b853d082a14b402587a10e221e7c7368e7d00ca357404d8eaf0aee08fc2f6830b2301015e1208d4c803710d400cc6d3052a005600a89f70036006401f91628037005400c80791261006600d833d002a00641bf810105360dac1b090b900ae228412a8813097a047c02191310989015e00c837f053642e400a81010872016a00dc01900be015c056801500320a6c45d89f70036265202bc01500320dfc08086110c1617b402e805700be014c67f8d4d1bd636940198117012216743a88b9d128e39f420b80db131d017e4d3837f23ea01cc1124057934e00641bf805f00ae47d4039c33f08c2273a02bc05f0316006414d805d117607c400a837f020227dc83a87911dae265406886110bda014c02b854100e643843a987110afa43d42af828480af182c2f68d431aca3cac66d80571ab5017e305805d00320dfc14d85ed044a017c6a18d651e56336c2ce8257060a356c0b9830280bf184400c837f044a014c2f6808a80bb00641bf86110bda402c02e822500a603ac02f808b8a8201cc019808b2282146408640738c22014c2a0801906fe00542f68257048a3244675802f00e5043614d85ed043503ae00c837f044a0054080860b053617b467f8d4d1bd637940b98bd280bb005402e8fa904e9017e308860b00a617b4075405d8316402c00a801906fe0404308860b0bda11840bd91f500a6017402f80eb9e562a9412b8245060a356c38d8d3a80bf184400c837f23ea014c805825f002a150402f8033011611a411d8e090c02184c42d924681171844305805300320dfc00a85ed04ae09146608d8b00e73be43ae8157226d017e30880530a8200642f68257048a3244675802f1af6116c88d405d99fe35346f5823b1bc9016e45d89f701d6022a00dc6ef1eb1006614c89da802b) (q (ReplayFast.packedGroup 6 0x438411d8b9d017236043a881e50ac639b43d483ef17de20b40288f65046100ce025807700d2039c14d8df71a9e26446fa8b2d1a0200cc0388da70b3a023407f80a5048e43846c081f50ea21d542b181c11cfa25440288a511bc237b418f838f02fa452c1ec842505da0b0a052c29b1bee16745968d011a9e26446fa81f9055e37b42b08051872e00cc12390e11b021d4402882271cfa39b42ad82330c2a294408882d12115023614d8df70b3a2cb468080911a9e09f4156826680e301dc0738d4f00d22cb46808033009626446fa8b51201642846c0827d1bc2158c3bd80511bda0f6422b8df303f20644046404b80ee01a40738071165a34046dc829b1bee353c4c88df501ea1d4405280f70eea2cb4680804b04fa402c6d380a907362ec2054c05d1be1012e0198ee71b4e2d4469480a91b020c7c3bd82b5009603ec6f840a5965a340407a87511cda37d407b8db9053637dc6a78991041e0b246f0805d1be20e6c30d851d056616646d38f23014a2d4480587211b0209f4090823107b237b207ac29b024a37da038c0771b7201a40738d4f132237bc0388d012376369c07a8223059202646f040f580ee34043a8908100ee37d403480e7053637dc01e80d90bde17c407b859b0732353c4c8820f180e39f428e8eef0c32185c155819d0e6a03d40bd407180ee039c14d8df71bde166c1cc8db91a9e26446fa820f180e00cc72c8093024a1d443ac87550f521cc43ff83ef00e202f48488e9d0b82034c33781e501f217c42f78bef0e6a06742b086170a3904968a08d4e823b0e6c8f0850681ef158c07b40bb9bc237dc6f9868b1bde10143b3831f219d023603b80e7053637dc3458d4f006626446fa90e101761d643ab87550e621e343ff80bd0a2a02342f8867506ae0d54164831f219e36e207bc2471b01039e128806880ef3fc4034c069196639c40348047196501c620783f080d301a414d8cb680d301dc1d2807100d101de2a78241215d01c62358487196901a664e8c8f08d232ca02cc06900520a5c0108f2b00b2080c0ab825900e22a945bd831b0c6e2da480d894908e209142338d9480d300a414b80211e5601a402c8157081e105403b8e2507ae0c6429e8071154a2524122872a80ef00a47958167076638aa034cf2b00520a5c01080691a46080c18d863716d2406c233847080d300a401082031e56096403880690636101c31b8b692036119c693407182ce080c01f80450ab2030453e831b0c72074c3a7915b001101a6014829700423cac02c825902ae2a9418c853d129209146764059805200840b382971e563252014c01f02be080c01f8059005201c47878b6907a201a44b585290a42108c397823f034a10e41ad826080e3016400f803f21a900a68158059003e00840148147101a0e2c3f586af08990166815801f062a007c0148021007e08940a382f1190612f402c40699d1e25dc92581e080b3009c13b80ad0576276a014c01f00e200640af831514aa036401f802705e2080c03b8029097a3c3c786806900b21b0c0738187061e06f2073c1e1085212e203bc02713ba2e5c3ca877d14aa2acc0b78171150a2ab45b48ab510ba0a841b5924080e30c6c00f402993ba009c06c80ab1e9e1bcc526401f8032001401f801f1d92080c53e802880b32ad40558ab3093a2ab2014c059007e00a4013801f0252183c101816900da43dc86387010eca19ac77a866d01b22ad40558a550dca07941a38a8506762d4412e4059803e43dc00a91688053016400a8203003e43dc02c8701032e3cac7648505053600fc0ab8e4d0e5e29f4015800516f600a40b98b111a4a326c41c8d3880b3007c87b9168805329e40928949040a09248d489571bda340c2348df8803f007c8208f0f0c6d007e14d82030076016439086d702ce01fc12d825100ee00fc815879d023a01b400f8429224a2a9418c865f00523bd400a824309e900a63f5894b1365007e02c8721040600fc014816700fe09fc03680e70f3a05fc27a801f002a1a6c35781a10676082a02cc16700b2071c78640598232074c0b386c7037e0164218824d00e1016601d80590302080c0ae8167037e0754212850d0e121bec36286e103a605ac03b803f20560b3407b880d004e277455f81e320860e1a07bcc131482073c07b847c837f01fc036417f80fe1c8410186d704b62da4036817f03fe12ec77a8636832f073c2b585730cd5064e2c386490cd505b624888fa823703440b7816d023504de008823c8197095c1f1408389b602cc0df891680870bc427081e7019605240ab81370106010c10180d90de62e5c3cc879708661e3c3e2880b01b6175420e85f30332103c5b4841f01360ecc24f881508a241940454149831604c2065c2f109c220fc0a4818b03ce0bc406582ba8293079c178843d01b209e415d8433069626aa09bc1e709c2045c041843d01b22e5c3cc8743026e10cc78680db083a0664273809b02e2064a09bc6fb0e0206648b3810081073a940ba404383160bc4021843d1d4a054a021c18b0435005e00c8188802b001404f8131002a1b3428d40158086005c04f8131063605e400a9041024620a437b86b3023e0bac400829115460a7a021c6311f09005e0028257002e027c0cb8015013e06248208130802f005414d862f0c623fac7c9811f0c9a3b9404f829900fe0a547f883610086) (ReplayFast.packedGroup 6 0x36c76e8771007901ae0138023007a27843b8889d077a27ec76e899680c30c4c0c98f2b22ed00de1b78ebb10261e643c8873b0f8a00dc035831b0626064c795917702f100de75d87990f8a204c07580db006e01845ba406b9dae266444e80ed005a01e401383bd04d2063c05789fb10de265c24481bb1ebe3b743b1813f0955014602185ed00b610f400d8a0902ea2804038805100d61e62038c5ed00b610f45008295133605d400d8a0900320bc4859822d1dba1dcc035c73b0216012e03c8026808717b402d843d0046006c14a8043141205d44cd8a0100961e5c042805180460e2483a86e9143e0054510404b8bda1b4c008860b13c21f0c7ce882d1f1a3d7c20784090d923cac6b640438086009c00c801b052a01443b887c3009603ac06d8edd045a42cc178803700c33e341f28f8f0136447c3048198809701444f0801b052a012c44e40518dea010c01385ed00b610f4011801900360a5436980110c22182c3f087970a163ccc75d865f05e20af412e85811d0e08b43fc87f505fe056c3ad87ff166e329428a868b0289012e37a85ed00b610f4011801900360a5414c80510162018403582f1216608b4025840f081a142c3ee8ed700e20cac76e82e880e3006417890b30bda016c00d86d30022182c32d85910b023c6c3fb87f90e4e1d6c84c857b1add012e00c82f1216608b400d82950532052c02582f9200e1d7c4b2406b8dea008c1c488130c121e6420687c500d600548a7406b933e3e34507406180a202c437a8043004e17b402d843d0046006400d82950da60a64008860b133227843f0879708f6142c75d840d082e0af40538b7904523292028c043003217b400d8295002227ec4cb88fb0bb212542c087f70e620144078883105e208b48594051805a401c5e28f8c808717b402d843d0046006c14a829900860144030806b007a278444e80b3002a368a035c18b141221e44cd887d1402054c48185d9021601ac39a8ed70f7e3b747c48f8d1ebe04f42d0809702360772030c18b00c2266c5108153069e0eba030c18b0dea3d74503899f077a138412a8fda80a3062c2f6805b087a008c00d8295133227843cb8f49007a0a5400d89990e6a3b5c2f6805b2102006421e86d3002218443058a09133628040a983311dba29b464d83e90b7643d201ec7e10dea135c28540198bda016c21e801b0532019c0438183004e006401e804382ea045c7ae849503320054080403d8532006c2f6805b087a019c0438183004e006412f8257052a26644f087e10f2e3d2401e80150ebe283c510909501e100f612f8da3021e1bd48a9401993be04344f189dd01a6137407989e90dda00544f34011807a004400c80c907be01c201ec0110c2200f412b83b5003100460088043003210f4500807902d9004600c803d0c22182c0088d39092e3cac07e8d21087a095c64c86110c1634e400c84350b7e33d42ce80430bda00c40d9807900a60a646fe80510da6338a028c9470d123a12008c019086a184430580110b7e0232008c04300321844305807501fa105400883d3130e36bc02891410da635aa028c019086a439c3a88e7d21e209f40288061025d004600c860b0c2201d421e840f082a105c021803d01260e5c00889871b660f7c127859d00f2334c6bb8077005a013c2a291410e8a03bc076875102b239f43868095048a43c40d68d9b05021f1c21083b881273cac71340118c2201d407e8019007a032c00c8043007a10d473880110d020ffc1fe84eb17f501d6308860b1b6a01d4046cf2b063101d6308860b00ea125a03bc175022e122c888407580321844021843d0122062c305808d02ea01dc66b802d016e1cb4391849100e902360488213007a095c05886110c16006421a90e7097a0f9401e8cd701de03b41228295025e367c04683a5064e2d3420c8e3d1c8e1ef408e81131ed6070c0d1408d87c60144030c06114c5010e0218019087a2804013803d05e20a6475289dc808700f404682570085023600c803d0c22182c07e82011c8a0c6469c824f07a6024c1de802d1af238f410780c30222444416c846d1222391a021c019004e00f40218019086a16fc013843d011a0a6410a408d8c22182c69c8c991e5633d4690859d006218443058d39003210d401e85ed049e0a64671810d13be278c7ee894680ff00544ba407784ae00f62f6803d00b5012e47e904d11dd00f6795803d019201da01ec08d0c16184418c8987007a42cc30883e30096033201ec08d0c2200f403f90810032021c1ef80a51a42119c91a8d30814b0ef40a98117092a122c0808591011502360468019010e23ec01e807f03d210d401e802700fe019c01b8a0113f620b44f087e1092a3f445028015140d0236369808d1e56184405480a519c6472469040a98c22182c71d91c91af1029614c89dd052a006421e808d086a3cac30885ed014a35ac5ce899713f600dc011859b02590296182860b0c222dec2f68469074e328c3d187470ffe3514805861f1ae1028e6fa8d571c0a11a4685408d80323cac15840778bda016c3089081007a069a038c611074501460518164809710945a08e8907ae3c740b082e0806700cc12d8068806701dc0738d4f00d2264414d804b0066014468080c72376021c6d3871f150e02ea028c03300d201dc073829b1cb237dc6f7859b0096353c4c88df5048e))) (q (q (ReplayFast.packedGroup 6 0x8d43b240298052188c02c910100be0e4418b8fa90c6e0884071405980520c2402f403b80020312014c03b0052000410f805f187e2c340fd91130d8605e4867876517f60b8c7ef8862807700ec3b24055811a0f3201dc0010172017a01cc7ed229d00a60148764806f0a34211402980520c3c18880bf026100a607080050002087c12e87650fda0212011c0011a42324c0128cec8003095c02a808700aa019c014800123120bf431b8001016a017c12d824717da00e2000c05500ce00a402580370596096c1238ff1058e0004032802308d233e201bc05507be0154043803b00b201540338029048e00dc059804b00ce00a409c82f6806f012c48c821d17ca00da02cc055010e01542ca805d013200ec5f680150106196c02580670052091c793807d047200643f682910eca030403b82f500960b1c165809700b2270c4e585d71dd6472200cc07d0076017c1b5836312b22a9c08380190db101666ec8cfb12fa35f202ac05500b202940598e9280ab091c02a8257010614cc02c80150eca01e40748369089a00ec03d8291011202a4639914880672dbc33540238096019c01982cb058e371200dc023003500461c090bb0021031e148807681870a44060408d80be01de04680c300ee321a061c0b3036a2842060c0c10166017a060c0c3018e03044ca80778b2a0c4c115808700ee0e8a060c0c1018f266c248808c8183266c0608c8700bd030e4cd848f14660306247899c813b26e447b40398072027475340bb97da09b200ec51f0a5215b42b88575003a0c3205cc30b026102de212803c816b00841798be123122bec8898636811b23ec001c097011a02d4001890311ee007c48340038006045c05b8009017102de0468902816b023405a8009120502d605b80b50006045c05cc0271ece242205bc08d0b72240c0048908816b1bac08b8003011a02dc05c88ed1ce602d205cc0090cb618da05bc003022e02344758929001224b473f8103103e1a5205ac2911215000e0468117120600244848003120e007c47b82e501721212001c08d1206002448485b9016e012c05d82910ec204ac47783091202175c05a88f30cde202c00140bb8012242447b834d035e10cc47c40b7809602344818009121216e405b88f72286050a05bc33d011a240c00489090b721b94148835911de23d41ea80b4811b02dc08b81f3011a24243ec86bb08fe0a4448488f701730d34025408d811a0af405c883f11ed02e614880b7822e20dc41d808d03e61bc447785d70fb2242402f835f04962404260871d04f623d2046c509022e00f400b808d0b72242401382d711de453c28486f7029a23fa046c509022e0ef400b803d0282009c47784db05aa1f7c3dd841b07ca398c1df88fe8097012c04689a50167007c049c0090c6d02361bf804b0012075c0468093009610cc4d5804b007e024c0bd8097135223c4339827913660bc409d9126811b012c004897506d602340cf90811a35024e0bd805b009600240f8837f14ba29548fa84848107001477a404b935e020c248804b11e1020e04989b3135e025c37880b30292321c19e817b010626a2059c9a5012626cc4d784d7031602cc04989b3016e00540db40b7934a3d744d740b380fe3cc2049c48f135d01665fc826e805302bc034401f862e05dc3848317052208247718761019e064c00f800504ba111c793401f9dc60c5c3b080290866007c0d9879c803f007c81840299dc60c5c3b080931e4d00264e68009065a139c7d08029086602cc02c83151e9a0c6c10640b392d625a42114009865a143c37d869b1e5627340148365010e0d247688005001102c6844804d179902be033803308ce0e94128829700ba38044878d53010e01740338033026206c42348d06815309d419d4077a09201da053c27d00bd0046008828a814b00440b1409b8022042204bc01101b10256008821081270044139408d80220dda042c01104e101de008826280eb0044254406d80222c42035c01110c9017e00881c080a30044028806b00be139c8498fa112d60a3c0368027078e0522036c01100a201ac02f84e712d6424c14786af0ec2070202fc01100ee01d402f8429084a0624002806b00a20adc357801500da07047d6828f1e0242d4042825d010e020403e81b91391021616f863f152d01b604280110312017c00286a3002a3ea43a7806d04ae253a042c0110d5e3bfc0e486a3187e216402f8425002a13c425284be80ef004402f8189000a09445ae894e80eb014435187fb1d1e148400a863880d7004435186af00ea06ac252806b00be109400a80510d3601dc8c2914e80ef0044138813120ca2a7a03ac06b002a13c4038c079229d01ae00a8fa909ce0fec219806a80a3004421380511c5d01b62ab8e71039a04da035c0111d2601b48b2845922d101860cd813080a3139c02f4045808a030458d404981a207ac0ed40438022009c06c82d502a500f6008805e806f053c17340238e5615bc6cc401b99de33cc2038cec80330a248794011853217b402d843d0022278c0248299002217b402d843d13c6006c14a80190c26184401190b30636123c4f34023821a07cc4ee899313be08b41228061209a3b744f387730dda1f8c39d850b081a2272008c0190bda016c21e801b052a1b4c30980110c22008c0218051006e0bc4859822d00f2008c013806b01d6) (ReplayFast.packedGroup 6 0x34dc06b40258026021c00e8079000601fc840800c803f004c7498079004e005400f4023802600542268132803f276c4f98f5d13f1004e00f800504560164025829b014e00545f68083004a000c0098023015e000400384ad1429004e0538085233a14cc0bc8623002602040a740259d663de48144023813a449c16e40219d92080c397401f828e007612c800a803709f403b401984fa0232007c27d001d004e16080c0802309f4400400180023532006c00100a60a4c6b2803519b5000e0058003048e003400a808317da0062006c003010e002c76d80ae800708ac001800d002a0192006c00b04ba017c11a8003002a2684551868902ae0a7c02e800100d235646a08cd90426167401680911036353c1e9804703be354410e8d53072e013c6a381150741000e115804b0016017c12e827d154608d41b1831f06d601e400187650045000e000891900d2355c6ac8d410a7a1674132876b0f5e1e940068d4f20fa0e9c001849300d500360008d5707a6354492781df1aa5002e00583170025002e127800b001a3acc00080130016004404f89f900b6006c380900f103212f400e85b923ea359200ec9f904d602ac54a83f51559006e005800d1d660044009800b013e27e402d833d001a403c25e88f913b601b415f4013801a002c8b240118262003618d800b1d2600240cd400b84ae0034005831700e2007c589400d8042000479583e3001a004401e894f049e2a9404a40118002004432d8245001a3cac1f1800b001207f43808433201e20640aa8bf914ea2f3c80d916d16363a24022802b0eca2a9400e84671aea085c69f4011801a0c7404982070079003603c800b80160c54098400b8042002c0938764801704c40008f2b07c6003412782450096055c18d8011072a3ea4009805f01be09f4920800b1e5e104c55289dc8027093c78c80128023055c006824f048a006a006c36b023e04c4012836b001201cc19e82f10636003425e801102d6025c01380dd032a0a743a089e30f2601d2008c423225a00a40e5400d80020dac004833d049e012c178800d059e1dfc3be87e30f2a004401783c500863382017c18706c10036012836b0012003421140298512396a012c36b008e00240a881350e5e0094144805e804b046476f401d800232846b58d6d1a7a33746b48d4b1ace0e6c30d81150389004e02f80d70025006e02f8975002709f4005400da25a00f2005c0010526015c018800100a6015c0588d3a800f2a8c0604001809600a4006800b0036003400382910002087c1c68005003a05e2005c007052200340258001043e15e412e80370ec200bc091802500aa002c7f488ff2092004a01bc21f001a00042bc825d000e0a441c6801d816600740058447001d002e1858038800f00340258029000e002c00dc0050035002e006800705363cac0148001043e017c005800502f22a8c04280231342028a005c02900022f84835829e800f3cac006804b0052000410f85790a82002c14d802f21f200943a8827d154639f401b82cb058e1ccc6e780071b4100de10f80370592414c2cf84cd210e1ff201bc029043e36e46e191c908d2104467b84871aa900be0008057059601a2012c21f005200042bc825d0a8200bc87c87510eb21d4c38687270e22123401282c9058e378c2cf80630fa90096017821f000215e412e90f90ea21c343ac87270a821d4c388848d0eae1e140608029004a0b2c32f815b1d5e373c6e390b70be201bc82482d1060d00960148dbb1b72018c23387d51b79002e10f800d000215e412e85411e5600a414d805f010a09f4551829f17c2002c84c8f270ea21d6473e87a5004626840fc86c1004a1f9403440259b4e43c46fb4023802a3bd4879401b80a60b2c1648dc0801b012c0148001028e0964122802305220e2c00d805705920084795800c8037051c02580291e56006c0298021006d006e0a383170042087c5bd804b0052009401d91c90036339c23582c90c6e01446c4403b805235f41648d84804b00bc72987590e621d447368e7d018200a4353894910aa118c5af802505920a9415182a71a1e38440508b651c12402c6d440259b8a33ec0248641011e063405e402380423cac1228259028e012c01480010046009402b82c9001b32b400691c8804b051c0258029004a014c01bc2c919fa37642348dde804b012c0a38029004a00dc8e48ce7059233ac2348d8a806f012c014803b059235f2011cf2b048a09640a3800100c2013407291c9199600040a380e50016087c5bd804b0052083c72991c90ea2008c6568ccd195233244be80d50cb633140448cc308ca331c80d87d5096212bc31b82db08e61a9418e8185006e026a026c259048a3cac030807b028e261c000800b043e2dec0258029041e394c8e48751004637646c98e371c7601344a480d502ae38b40448e2700ce01f480d87d5204a12bc09882db08ea0c740d486a9051a07da03ece33073604542ad807d1b5d0226736870d072e08c41dc91390aca47a4153905480fb253c525407b848a01840a3802500f611ac67884691b3901ee12c8147043e3cac5bd824500c2009482d8023078609146c681471b2a01846c880d5016e363a030c1b30d5e0182033c3c3002d0196004914e80ab055c02a805e80bb010410e4029800a1d94014830f06220166049914e805300a4000821f04ba)) (q (ReplayFast.packedGroup 3 0x30c00d882301061fb4008822b000a0972004c001000e048c082800b190e1c0c019400780020024003800d8186006c0ab914e80133a4c003c0010716001c129838f0d1202ea003c003000e055c0638000800f00041c580030b2a0e3c57a80830fda0df4000838b071a030c00d8005001e0972002c04b015e0bd44e2848b1381000e00080970186175c4f981f30fb227aa000c0050456012c0098003007e002450a836b05360074000800d00820082000c04b0026000c01f8009142a0dac14d801d04a2021c00080231dd1000e0028123003e08ac00e801300f20d940018087014e012c12e8007010a00948878001142a) (ReplayFast.packedGroup 2 0x202cc000800302ea030c0028101092a006405640058002030c0018175002e000400d822f0916022a001c00100060034002400380020014061801b000608bc00a8a210916285a002ce93000600544fc40038002000c00680010246001c082800b0e06002457a8afb190e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25790 : (runProg 6 (evenMask 217) (s25790,get4 s25790 0) p25790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h36 h42 h44 h74 h84 h86 h88 h90 h102 h104 h106 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25790 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3816,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z790 79),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1922 u102 102),Z6444,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7676,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4302 u22 22) u86 86),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1142,(R Z5616 u36 36),Z1142,Z1142⟩,⟨Z2241,Z6691,Z2241,Z2241⟩,(R u127 Z3164 127)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4947 u22 22) u86 86),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1407,Z5954,Z1407,Z1407⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6972,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z657 79),Z5167,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1627 u24 24),Z6182,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2672 u20 20) u36 36),Z7333,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z5414 u22 22) u86 86),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z2001 u40 40),Z6494,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z7728,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u65 Z232 65),Z4740,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1235,Z5743,Z1235,Z1235⟩,⟨Z2318,Z6754,Z2318,Z2318⟩,(R u122 Z3214 122)⟩,⟨⟨(R u65 Z447 65),Z4989,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1452,Z5999,Z1452,Z1452⟩,⟨(R u113 Z2526 113),Z6998,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3351⟩,⟨⟨(R u74 Z704 74),(R (R (R Z5327 u22 22) u86 86) u90 90),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6226,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z7412,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4100,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z5522 u36 36) u90 90),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u104 Z2075 104),Z6555,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u63 Z3024 63),Z7812,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z275,(R (R Z4793 u22 22) u86 86),Z275,Z275⟩,⟨(R Z1286 u90 90),(R Z5778 u36 36),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2350,Z6837,Z2350,Z2350⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z531 15),(R (R Z5073 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1503,Z6040,Z1503,Z1503⟩,⟨(R u49 Z2545 49),Z7190,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3452⟩,⟨⟨(R u15 Z734 15),(R (R Z5346 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1798,Z6280,Z1798,Z1798⟩,⟨(R Z2778 u22 22),Z7575,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4263 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1038,(R (R Z5554 u90 90) u102 102),Z1038,Z1038⟩,⟨(R Z2134 u106 106),Z6608,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u122 Z3099 122)⟩,⟨⟨(R u79 Z341 79),Z4877,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1376,(R Z5810 u102 102),Z1376,Z1376⟩,⟨(R u42 Z2366 42),Z6913,(R u42 Z2366 42),(R u42 Z2366 42)⟩,Z3264⟩,⟨⟨Z599,(R Z5111 u90 90),Z599,Z599⟩,⟨(R (R Z1547 u86 86) u90 90),Z6071,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2597 49),Z7244,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3501⟩,⟨⟨(R u79 Z757 79),(R (R Z5368 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z1863 104),Z6344,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2846 127),Z7633,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3827,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z794 79),(R (R Z5393 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1931,Z6454,Z1931,Z1931⟩,⟨(R u88 Z2900 88),Z7689,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z189,(R Z4400 u90 90),Z189,Z189⟩,⟨(R u88 Z1158 88),(R Z5668 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u44 Z2248 44),Z6702,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3177⟩,⟨⟨(R u104 Z394 104),(R (R Z4951 u22 22) u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u84 Z1425 84),Z5964,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2454,Z6978,Z2454,Z2454⟩,(R u127 Z3300 127)⟩,⟨⟨Z669,Z5186,Z669,Z669⟩,⟨(R Z1631 u24 24),Z6190,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u84 Z2683 84),Z7349,(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z889 u22 22),(R Z5420 u90 90),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 Z2007 104),Z6510,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2955 113),Z7742,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4757,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1241,(R (R Z5753 u36 36) u102 102),Z1241,Z1241⟩,⟨Z2328,Z6769,Z2328,Z2328⟩,Z3218⟩,⟨⟨(R u74 Z486 74),Z5008,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1478,Z6014,Z1478,Z1478⟩,⟨(R u113 Z2530 113),Z7012,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3359⟩,⟨⟨(R u74 Z709 74),(R (R (R (R Z5331 u22 22) u86 86) u90 90) u102 102),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6246,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2733 113),Z7434,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4127 u22 22) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5534 u90 90),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6560,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u127 Z3049 127),Z7849,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4797 u22 22) u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1293,(R Z5784 u36 36),Z1293,Z1293⟩,⟨(R u42 Z2354 42),Z6844,(R u42 Z2354 42),(R u42 Z2354 42)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z545 79),(R (R Z5077 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1510,Z6054,Z1510,Z1510⟩,⟨(R u113 Z2568 113),Z7216,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3463⟩,⟨⟨(R u79 Z743 79),(R (R Z5350 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1812,Z6300,Z1812,Z1812⟩,⟨(R Z2801 u86 86),Z7582,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3697⟩⟩,⟨⟨⟨Z146,(R (R Z4272 u22 22) u86 86),Z146,Z146⟩,⟨(R Z1048 u22 22),(R Z5573 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2141 42),Z6622,(R u42 Z2141 42),(R u42 Z2141 42)⟩,(R u122 Z3112 122)⟩,⟨⟨Z349,(R (R Z4905 u22 22) u86 86),Z349,Z349⟩,⟨Z1389,Z5823,Z1389,Z1389⟩,⟨Z2378,Z6920,Z2378,Z2378⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z616 u108 108),(R (R Z5148 u36 36) u102 102),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6080,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2622 113),Z7251,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3521⟩,⟨⟨(R u15 Z762 15),(R (R Z5372 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1874,Z6407,Z1874,Z1874⟩,⟨(R u127 Z2852 127),Z7639,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3832,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5404 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1941,Z6463,Z1941,Z1941⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7695,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4576 u36 36),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5681,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u44 (R u42 Z2255 42) 44),Z6720,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,(R Z3200 u58 58)⟩,⟨⟨Z406,(R (R Z4969 u36 36) u90 90),Z406,Z406⟩,⟨(R u84 Z1429 84),Z5980,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2503 u108 108),Z6983,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3320⟩,⟨⟨Z691,(R (R Z5315 u22 22) u86 86),Z691,Z691⟩,⟨(R u88 Z1649 88),Z6196,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2690,Z7358,Z2690,Z2690⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3980,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),Z5484,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2029,Z6534,Z2029,Z2029⟩,⟨(R u122 Z3002 122),Z7755,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z260,(R (R Z4784 u22 22) u86 86),Z260,Z260⟩,⟨Z1257,(R (R Z5758 u36 36) u102 102),Z1257,Z1257⟩,⟨Z2339,Z6818,Z2339,Z2339⟩,Z3223⟩,⟨⟨(R (R (R u74 Z508 74) u90 90) u106 106),(R Z5017 u36 36),(R (R (R u74 Z508 74) u90 90) u106 106),(R (R (R u74 Z508 74) u90 90) u106 106)⟩,⟨Z1491,Z6022,Z1491,Z1491⟩,⟨(R u113 Z2534 113),Z7024,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3378⟩,⟨⟨(R u74 Z715 74),(R (R (R Z5337 u22 22) u86 86) u90 90),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6256,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2744 113),Z7475,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4168,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z5540 u90 90),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z2083,Z6579,Z2083,Z2083⟩,(R u127 Z3057 127)⟩,⟨⟨(R u15 Z308 15),(R Z4822 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1341,(R Z5791 u102 102),Z1341,Z1341⟩,⟨Z2358,Z6861,Z2358,Z2358⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z5082 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1519,Z6060,Z1519,Z1519⟩,⟨(R u122 (R u113 Z2572 113) 122),Z7229,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3488⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1817,Z6311,Z1817,Z1817⟩,⟨(R (R Z2805 u86 86) u102 102),Z7588,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3732⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z4278 u22 22) u86 86) u102 102),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1069,(R Z5589 u102 102),Z1069,Z1069⟩,⟨(R u44 Z2197 44),Z6659,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z374 u24 24),(R (R (R Z4938 u22 22) u86 86) u90 90),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1394,Z5833,Z1394,Z1394⟩,⟨(R (R Z2396 u102 102) u106 106),Z6928,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z622 15),(R Z5156 u36 36),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6090,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),Z7269,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3540⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5377 u22 22) u36 36) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1896,Z6411,Z1896,Z1896⟩,⟨Z2870,Z7646,Z2870,Z2870⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5409 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1945 u40 40),Z6479,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2930 49),Z7719,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4688,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5715 u36 36),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2295,Z6728,Z2295,Z2295⟩,(R u122 Z3208 122)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4980,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1439,Z5991,Z1439,Z1439⟩,⟨(R u49 Z2514 49),Z6989,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3327⟩,⟨⟨(R Z696 u10 10),(R (R Z5319 u22 22) u86 86),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6212,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,Z7375,Z2700,Z2700⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4058 u22 22) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z951 84),(R Z5515 u90 90),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z2064 104),Z6539,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u122 (R (R Z3015 u90 90) u106 106) 122),Z7764,(R u122 (R (R Z3015 u90 90) u106 106) 122),(R u122 (R (R Z3015 u90 90) u106 106) 122)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4788 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1274,(R Z5774 u36 36),Z1274,Z1274⟩,⟨Z2345,Z6829,Z2345,Z2345⟩,(R u63 Z3235 63)⟩,⟨⟨Z512,Z5043,Z512,Z512⟩,⟨Z1497,Z6035,Z1497,Z1497⟩,⟨(R u113 Z2538 113),Z7034,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3395⟩,⟨⟨(R u15 Z728 15),(R (R Z5341 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1788 u36 36),Z6270,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2767,Z7568,Z2767,Z2767⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4254 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z5546 u36 36) u90 90),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2122,Z6590,Z2122,Z2122⟩,Z3068⟩,⟨⟨(R u79 Z331 79),(R (R Z4859 u36 36) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1356,(R Z5803 u102 102),Z1356,Z1356⟩,⟨Z2362,Z6905,Z2362,Z2362⟩,(R u127 Z3259 127)⟩,⟨⟨(R u44 Z574 44),(R (R Z5086 u22 22) u86 86),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1529,Z6066,Z1529,Z1529⟩,⟨(R u122 (R u113 Z2576 113) 122),Z7236,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,Z3495⟩,⟨⟨(R u79 Z751 79),(R (R Z5362 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1851 104),Z6336,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z2826 63),Z7594,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3741⟩⟩,⟨⟨⟨Z172,(R (R Z4297 u22 22) u86 86),Z172,Z172⟩,⟨(R Z1074 u86 86),(R (R Z5608 u36 36) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2236 u108 108),Z6664,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z4942 u22 22) u36 36) u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1400,Z5864,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6960,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z646 79),(R Z5161 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6096,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2647,Z7290,Z2647,Z2647⟩,Z3559⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5381 u22 22) u36 36) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1913,Z6426,Z1913,Z1913⟩,⟨(R u104 Z2888 104),Z7658,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3817,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z791 79),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1923,Z6450,Z1923,Z1923⟩,⟨(R u104 Z2897 104),Z7683,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z4306 u22 22) u86 86),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1153 u24 24),(R Z5653 u36 36),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 (R u42 Z2243 42) 44),Z6694,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u88 Z391 88),(R (R Z4948 u22 22) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1410,Z5955,Z1410,Z1410⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6973,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z658 79),Z5178,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1628 u24 24),Z6184,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2673 u20 20) u36 36),Z7341,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z5415 u22 22) u86 86),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R Z2002 u40 40),Z6495,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z7730,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4742 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1236,Z5747,Z1236,Z1236⟩,⟨Z2319,Z6761,Z2319,Z2319⟩,(R u122 Z3215 122)⟩,⟨⟨(R u65 Z449 65),(R Z5002 u36 36),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1465,Z6000,Z1465,Z1465⟩,⟨(R u113 Z2527 113),Z6999,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3352⟩,⟨⟨Z705,(R (R (R Z5328 u22 22) u86 86) u90 90),Z705,Z705⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6228,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),Z7413,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4108,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1000 84),(R Z5528 u90 90),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u104 Z2076 104),Z6556,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z3025 63),Z7813,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z284,(R (R Z4794 u22 22) u86 86),Z284,Z284⟩,⟨Z1287,(R Z5779 u36 36),Z1287,Z1287⟩,⟨Z2351,Z6839,Z2351,Z2351⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z539 79),(R (R (R Z5074 u22 22) u86 86) u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1504,Z6042,Z1504,Z1504⟩,⟨(R u49 Z2547 49),Z7191,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3456⟩,⟨⟨(R u15 Z739 15),(R (R Z5347 u22 22) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1799,Z6282,Z1799,Z1799⟩,⟨(R Z2779 u22 22),Z7576,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4266 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1044 u22 22),(R (R Z5555 u90 90) u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2135,Z6615,Z2135,Z2135⟩,(R u122 Z3101 122)⟩,⟨⟨(R u79 Z343 79),Z4878,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1381,(R Z5811 u102 102),Z1381,Z1381⟩,⟨(R u42 Z2367 42),Z6914,(R u42 Z2367 42),(R u42 Z2367 42)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u74 Z602 74),(R Z5138 u36 36),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6072,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2598 49),Z7245,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3505⟩,⟨⟨(R u15 Z759 15),(R (R Z5369 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1868 u108 108),Z6402,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2847 127),Z7634,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z810,(R (R Z5394 u22 22) u86 86),Z810,Z810⟩,⟨Z1932,Z6455,Z1932,Z1932⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7691,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z194,Z4492,Z194,Z194⟩,⟨(R u88 Z1159 88),(R Z5671 u36 36),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u44 Z2249 44),Z6714,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3197⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4962,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1426,Z5966,Z1426,Z1426⟩,⟨(R Z2478 u40 40),Z6979,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3317⟩,⟨⟨Z671,Z5189,Z671,Z671⟩,⟨(R u88 Z1643 88),Z6192,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2684,Z7351,Z2684,Z2684⟩,Z3595⟩⟩,⟨⟨⟨Z35,Z3885,Z35,Z35⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5464 u36 36) u102 102),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u104 Z2009 104),Z6518,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2956 113),Z7744,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z244,(R Z4758 u36 36),Z244,Z244⟩,⟨Z1242,(R (R Z5755 u36 36) u102 102),Z1242,Z1242⟩,⟨Z2329,Z6807,Z2329,Z2329⟩,(R u122 Z3220 122)⟩,⟨⟨(R u74 Z496 74),Z5010,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1479,Z6015,Z1479,Z1479⟩,⟨(R u113 Z2531 113),Z7013,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3372⟩,⟨⟨(R u74 Z710 74),(R (R (R Z5332 u22 22) u86 86) u90 90),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6250,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2738 113),Z7441,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3644⟩⟩,⟨⟨⟨Z88,(R Z4152 u36 36),Z88,Z88⟩,⟨(R u84 Z1005 84),(R Z5536 u90 90),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6563,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,(R u127 Z3050 127)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4798 u22 22) u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1299,(R Z5785 u36 36),Z1299,Z1299⟩,⟨(R u42 Z2355 42),Z6845,(R u42 Z2355 42),(R u42 Z2355 42)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5078 u22 22) u36 36) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1512,Z6055,Z1512,Z1512⟩,⟨(R u122 (R u113 Z2569 113) 122),Z7217,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,Z3464⟩,⟨⟨(R u79 Z744 79),(R (R Z5351 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1813,Z6302,Z1813,Z1813⟩,⟨(R (R Z2802 u86 86) u102 102),Z7584,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3699⟩⟩,⟨⟨⟨Z152,(R (R (R Z4274 u22 22) u36 36) u86 86),Z152,Z152⟩,⟨Z1063,(R Z5577 u90 90),Z1063,Z1063⟩,⟨(R u44 (R u42 Z2147 42) 44),Z6623,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,(R Z3122 u108 108)⟩,⟨⟨Z353,Z4910,Z353,Z353⟩,⟨Z1390,Z5824,Z1390,Z1390⟩,⟨Z2384,Z6921,Z2384,Z2384⟩,(R u63 Z3269 63)⟩,⟨⟨Z618,(R Z5151 u36 36),Z618,Z618⟩,⟨(R (R Z1552 u86 86) u90 90),Z6086,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2623 113),Z7254,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3524⟩,⟨⟨(R u15 Z763 15),(R (R (R (R Z5373 u22 22) u36 36) u86 86) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1892,Z6408,Z1892,Z1892⟩,⟨Z2855,Z7641,Z2855,Z2855⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5405 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1942,Z6470,Z1942,Z1942⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7708,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4578 u36 36),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5683,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u44 (R u42 Z2258 42) 44),Z6721,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,Z3201⟩,⟨⟨(R u1 Z424 1),(R Z4973 u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1430,Z5982,Z1430,Z1430⟩,⟨(R u49 Z2509 49),Z6984,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3324⟩,⟨⟨(R Z693 u10 10),(R (R Z5316 u22 22) u86 86),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1655,Z6198,Z1655,Z1655⟩,⟨(R u84 Z2691 84),Z7359,(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3986 u22 22) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z941 u20 20),Z5504,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2061 104),Z6535,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u122 (R Z3012 u106 106) 122),Z7756,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨Z262,(R (R (R Z4785 u22 22) u86 86) u90 90),Z262,Z262⟩,⟨Z1259,(R (R Z5759 u36 36) u102 102),Z1259,Z1259⟩,⟨Z2342,Z6819,Z2342,Z2342⟩,Z3227⟩,⟨⟨(R (R (R u74 Z509 74) u90 90) u106 106),(R Z5019 u36 36),(R (R (R u74 Z509 74) u90 90) u106 106),(R (R (R u74 Z509 74) u90 90) u106 106)⟩,⟨Z1494,Z6023,Z1494,Z1494⟩,⟨(R u113 Z2535 113),Z7025,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3380⟩,⟨⟨(R u74 Z716 74),(R (R (R Z5338 u22 22) u86 86) u90 90),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1765,Z6258,Z1765,Z1765⟩,⟨(R u113 Z2745 113),Z7483,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4172,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z5541 u90 90),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u42 Z2084 42),Z6580,(R u42 Z2084 42),(R u42 Z2084 42)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u15 Z309 15),(R Z4825 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1343,(R Z5792 u102 102),Z1343,Z1343⟩,⟨(R u42 Z2359 42),Z6878,(R u42 Z2359 42),(R u42 Z2359 42)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z5083 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1522 u22 22),Z6062,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2573 113),Z7232,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3489⟩,⟨⟨(R u79 Z748 79),(R (R Z5358 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1845 104),Z6312,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2806,Z7589,Z2806,Z2806⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4282 u22 22) u86 86),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1070 u86 86),(R Z5598 u36 36),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2229,Z6660,Z2229,Z2229⟩,(R u63 Z3140 63)⟩,⟨⟨(R Z375 u40 40),(R (R Z4939 u22 22) u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1395,Z5853,Z1395,Z1395⟩,⟨(R Z2397 u106 106),Z6930,(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z630 15),(R Z5157 u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6091,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),Z7270,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3542⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5378 u22 22) u36 36) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1897,Z6412,Z1897,Z1897⟩,⟨(R (R Z2883 u24 24) u40 40),Z7648,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5410 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1948 u40 40),Z6482,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2932 49),Z7720,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4716,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5716 u36 36),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2300,Z6729,Z2300,Z2300⟩,(R u122 Z3209 122)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4981 u36 36),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u84 Z1440 84),Z5992,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2518 49),Z6990,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3328⟩,⟨⟨(R Z697 u10 10),(R (R Z5323 u22 22) u86 86),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6218,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),Z7392,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4059 u22 22) u86 86),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z952 84),(R Z5517 u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2065 104),Z6540,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u122 (R (R Z3016 u90 90) u106 106) 122),Z7766,(R u122 (R (R Z3016 u90 90) u106 106) 122),(R u122 (R (R Z3016 u90 90) u106 106) 122)⟩⟩,⟨⟨(R Z271 u22 22),(R (R (R Z4789 u22 22) u36 36) u86 86),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1282 u90 90),(R Z5775 u36 36),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2347,Z6831,Z2347,Z2347⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z518 15),Z5045,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1499,Z6036,Z1499,Z1499⟩,⟨(R u113 Z2540 113),Z7177,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3397⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5342 u22 22) u36 36) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1789 u36 36),Z6272,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2775 u22 22),Z7569,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4258 u22 22) u86 86) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5547 u36 36) u90 90),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2130 u106 106),Z6594,(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3071⟩,⟨⟨(R u79 Z334 79),(R Z4862 u36 36),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1364,(R Z5806 u102 102),Z1364,Z1364⟩,⟨Z2363,Z6906,Z2363,Z2363⟩,(R u127 Z3260 127)⟩,⟨⟨(R u44 Z585 44),(R (R Z5087 u22 22) u86 86),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1530,Z6067,Z1530,Z1530⟩,⟨(R u113 Z2577 113),Z7238,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3496⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5363 u22 22) u36 36) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1854,Z6338,Z1854,Z1854⟩,⟨(R u127 Z2834 127),Z7595,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4298 u22 22) u86 86),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1075,(R Z5611 u36 36),Z1075,Z1075⟩,⟨(R Z2237 u108 108),Z6667,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3154 127)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z4943 u22 22) u86 86) u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1401,Z5869,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6961,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z647 79),(R Z5163 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6170,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2668 u36 36),Z7321,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3563⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1918 u102 102),Z6434,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u88 Z2889 88),Z7663,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z792 79),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1929,Z6452,Z1929,Z1929⟩,⟨(R u88 Z2898 88),Z7685,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4308 u22 22) u86 86),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1154 u24 24),(R (R Z5663 u36 36) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 (R u42 Z2245 42) 44),Z6695,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u104 Z392 104),(R (R Z4949 u22 22) u86 86),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1413,Z5956,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6974,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z659 79),Z5183,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1629,Z6186,Z1629,Z1629⟩,⟨Z2678,Z7343,Z2678,Z2678⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5416 u22 22) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u104 Z2004 104),Z6498,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2952 113),Z7733,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4747,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1238,Z5748,Z1238,Z1238⟩,⟨Z2326,Z6762,Z2326,Z2326⟩,(R u122 Z3216 122)⟩,⟨⟨(R u65 Z450 65),(R Z5003 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1467,Z6006,Z1467,Z1467⟩,⟨(R u113 Z2528 113),Z7007,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3353⟩,⟨⟨Z707,(R (R (R Z5329 u22 22) u86 86) u90 90),Z707,Z707⟩,⟨Z1712,Z6234,Z1712,Z1712⟩,⟨(R u113 Z2731 113),Z7423,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4116,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5532 u36 36) u90 90),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6558,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u63 Z3031 63),Z7815,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4795 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1289,(R Z5781 u36 36),Z1289,Z1289⟩,⟨Z2352,Z6840,Z2352,Z2352⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z543 79),(R (R Z5075 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1506,Z6043,Z1506,Z1506⟩,⟨(R u49 Z2548 49),Z7199,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3458⟩,⟨⟨(R u15 Z741 15),(R (R Z5348 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1800,Z6286,Z1800,Z1800⟩,⟨Z2781,Z7578,Z2781,Z2781⟩,Z3686⟩⟩,⟨⟨⟨Z139,(R (R Z4267 u22 22) u86 86),Z139,Z139⟩,⟨(R Z1045 u22 22),(R (R Z5558 u90 90) u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u44 (R u42 Z2137 42) 44),Z6616,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,(R u122 Z3108 122)⟩,⟨⟨(R u79 Z344 79),Z4889,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1382,(R Z5812 u102 102),Z1382,Z1382⟩,⟨Z2368,Z6915,Z2368,Z2368⟩,(R u63 Z3266 63)⟩,⟨⟨(R u74 Z603 74),Z5143,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R Z1549 u90 90),Z6078,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2610 49),Z7246,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3506⟩,⟨⟨(R u15 Z760 15),(R (R Z5370 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z6404,Z1871,Z1871⟩,⟨(R u127 Z2849 127),Z7635,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R (R Z5395 u22 22) u86 86),Z811,Z811⟩,⟨Z1933,Z6456,Z1933,Z1933⟩,⟨(R u104 Z2902 104),Z7693,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4554 u36 36) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1165 88),(R Z5672 u102 102),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u44 Z2252 44),Z6718,(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R Z3198 u58 58)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4966 u90 90),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1427,Z5970,Z1427,Z1427⟩,⟨(R u104 Z2494 104),Z6980,(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3318⟩,⟨⟨Z679,(R (R (R Z5313 u22 22) u86 86) u90 90),Z679,Z679⟩,⟨(R u88 Z1646 88),Z6194,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u84 Z2688 84),Z7353,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R Z5465 u36 36),Z917,Z917⟩,⟨(R u104 Z2010 104),Z6522,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2958 113),Z7745,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z247,Z4764,Z247,Z247⟩,⟨Z1247,(R (R Z5756 u36 36) u102 102),Z1247,Z1247⟩,⟨Z2330,Z6808,Z2330,Z2330⟩,(R u122 Z3221 122)⟩,⟨⟨(R (R u74 Z506 74) u90 90),Z5011,(R (R u74 Z506 74) u90 90),(R (R u74 Z506 74) u90 90)⟩,⟨Z1481,Z6016,Z1481,Z1481⟩,⟨(R u113 Z2532 113),Z7014,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3373⟩,⟨⟨Z712,(R (R (R Z5335 u22 22) u86 86) u90 90),Z712,Z712⟩,⟨(R Z1761 u102 102),Z6254,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2739 113),Z7449,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4156 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1006 84),(R Z5537 u90 90),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2081 104),Z6564,(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R u127 Z3051 127)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4815 u90 90),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z1311 u10 10) u58 58),(R Z5788 u36 36),(R (R Z1311 u10 10) u58 58),(R (R Z1311 u10 10) u58 58)⟩,⟨Z2356,Z6846,Z2356,Z2356⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1513,Z6058,Z1513,Z1513⟩,⟨(R u113 Z2570 113),Z7227,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3465⟩,⟨⟨(R u79 Z745 79),(R (R Z5352 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1814,Z6308,Z1814,Z1814⟩,⟨(R (R Z2803 u86 86) u102 102),Z7585,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3701⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4276 u22 22) u36 36) u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1064,(R Z5581 u90 90),Z1064,Z1064⟩,⟨Z2189,Z6624,Z2189,Z2189⟩,Z3124⟩,⟨⟨Z354,Z4917,Z354,Z354⟩,⟨Z1392,Z5827,Z1392,Z1392⟩,⟨Z2390,Z6922,Z2390,Z2390⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z619 15),(R Z5152 u36 36),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1553,Z6087,Z1553,Z1553⟩,⟨(R u113 Z2624 113),Z7255,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3525⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5374 u22 22) u36 36) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1893,Z6409,Z1893,Z1893⟩,⟨Z2859,Z7643,Z2859,Z2859⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5406 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1943,Z6472,Z1943,Z1943⟩,⟨Z2912,Z7709,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z211 1),(R Z4606 u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5708 u36 36) u102 102),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u44 Z2261 44),Z6723,(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R Z3202 u58 58)⟩,⟨⟨(R u1 Z426 1),(R Z4975 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u84 Z1437 84),Z5986,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u49 Z2510 49),Z6986,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3325⟩,⟨⟨(R Z694 u10 10),(R (R (R Z5317 u22 22) u36 36) u86 86),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6202,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2693 84),Z7360,(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4052,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z948 84),(R Z5510 u90 90),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z2062 104),Z6536,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u122 (R Z3013 u90 90) 122),Z7757,(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨Z265,(R (R Z4786 u22 22) u86 86),Z265,Z265⟩,⟨Z1260,(R (R Z5760 u36 36) u102 102),Z1260,Z1260⟩,⟨Z2343,Z6825,Z2343,Z2343⟩,(R u63 Z3232 63)⟩,⟨⟨(R (R (R u74 Z510 74) u90 90) u106 106),(R Z5025 u102 102),(R (R (R u74 Z510 74) u90 90) u106 106),(R (R (R u74 Z510 74) u90 90) u106 106)⟩,⟨Z1495,Z6024,Z1495,Z1495⟩,⟨(R u113 Z2536 113),Z7031,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3392⟩,⟨⟨Z721,(R (R (R Z5339 u22 22) u86 86) u90 90),Z721,Z721⟩,⟨(R Z1786 u36 36),Z6262,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2750,Z7486,Z2750,Z2750⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4180,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1012 84),(R (R (R Z5542 u36 36) u90 90) u102 102),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2099,Z6587,Z2099,Z2099⟩,(R u127 Z3062 127)⟩,⟨⟨(R u15 Z320 15),(R Z4850 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1349,(R Z5795 u102 102),Z1349,Z1349⟩,⟨(R u42 Z2360 42),Z6879,(R u42 Z2360 42),(R u42 Z2360 42)⟩,(R u127 Z3257 127)⟩,⟨⟨Z562,(R (R Z5084 u22 22) u86 86),Z562,Z562⟩,⟨(R Z1524 u22 22),Z6063,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2574 113),Z7234,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3491⟩,⟨⟨(R u79 Z749 79),(R (R Z5359 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1848,Z6314,Z1848,Z1848⟩,⟨(R u63 Z2814 63),Z7591,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4290 u22 22) u86 86),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1071 u86 86),Z5604,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2230,Z6662,Z2230,Z2230⟩,(R u127 Z3151 127)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4940 u22 22) u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1397,Z5858,Z1397,Z1397⟩,⟨(R (R Z2399 u102 102) u106 106),Z6943,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z634 15),(R Z5159 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6094,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),Z7280,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3553⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5379 u22 22) u36 36) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1911,Z6414,Z1911,Z1911⟩,⟨(R (R Z2884 u24 24) u40 40),Z7649,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5412 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,Z6486,Z1977,Z1977⟩,⟨(R u122 (R u113 Z2940 113) 122),Z7721,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u65 Z226 65),Z4733,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1228 88),(R Z5721 u102 102),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2303,Z6752,Z2303,Z2303⟩,(R u122 Z3210 122)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4985,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1443 u90 90),Z5994,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2524 49),Z6993,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3335⟩,⟨⟨(R u74 Z702 74),(R (R Z5325 u22 22) u86 86),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6220,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),Z7393,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4060 u22 22) u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z953 84),(R Z5519 u90 90),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u104 Z2073 104),Z6547,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u122 (R (R Z3017 u90 90) u106 106) 122),Z7794,(R u122 (R (R Z3017 u90 90) u106 106) 122),(R u122 (R (R Z3017 u90 90) u106 106) 122)⟩⟩,⟨⟨(R Z272 u22 22),(R (R (R Z4790 u22 22) u86 86) u102 102),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1283 u90 90),(R Z5776 u36 36),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2348,Z6833,Z2348,Z2348⟩,(R u63 Z3239 63)⟩,⟨⟨(R u15 Z519 15),Z5047,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1500,Z6038,Z1500,Z1500⟩,⟨(R u49 Z2542 49),Z7178,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3399⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1791,Z6278,Z1791,Z1791⟩,⟨(R Z2776 u22 22),Z7572,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4259 u22 22) u86 86) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1020 84),(R (R Z5550 u36 36) u90 90),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z2131 u106 106),Z6596,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u44 Z3079 44)⟩,⟨⟨(R u79 Z335 79),(R Z4864 u36 36),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1370,(R Z5807 u102 102),Z1370,Z1370⟩,⟨Z2364,Z6907,Z2364,Z2364⟩,(R u127 Z3261 127)⟩,⟨⟨(R u74 Z593 74),(R Z5092 u36 36),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1536,Z6068,Z1536,Z1536⟩,⟨Z2594,Z7239,Z2594,Z2594⟩,Z3498⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5364 u22 22) u86 86) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z1856 104),Z6342,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2837 127),Z7619,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4299 u22 22) u86 86),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1129,(R Z5613 u36 36),Z1129,Z1129⟩,⟨(R Z2238 u108 108),Z6668,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u88 Z382 88),(R (R Z4944 u22 22) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1404,Z5875,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6968,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z648 79),(R Z5164 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6174,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2670 u20 20) u36 36),Z7322,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3566⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1919 u102 102),Z6438,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 Z2891 104),Z7665,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3826,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z793 79),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1930,Z6453,Z1930,Z1930⟩,⟨(R u104 Z2899 104),Z7688,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4310 u22 22) u86 86),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u88 Z1156 88),(R Z5666 u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u44 (R u42 Z2246 42) 44),Z6696,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,Z3175⟩,⟨⟨(R u88 Z393 88),(R (R Z4950 u22 22) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1419 u20 20),Z5962,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6976,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z660 79),Z5185,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1630 u24 24),Z6188,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u84 Z2682 84),Z7347,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z888 u20 20),(R (R Z5417 u22 22) u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z2006 104),Z6503,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2953 113),Z7738,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4752 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1239,Z5749,Z1239,Z1239⟩,⟨Z2327,Z6768,Z2327,Z2327⟩,Z3217⟩,⟨⟨(R u65 Z452 65),Z5006,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1470,Z6007,Z1470,Z1470⟩,⟨(R u113 Z2529 113),Z7010,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3357⟩,⟨⟨(R u74 Z708 74),(R (R (R (R Z5330 u22 22) u36 36) u86 86) u90 90),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R Z1735 u36 36),Z6242,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2732 113),Z7424,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4126 u22 22) u86 86),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5533 u90 90) u102 102),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6559,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u127 Z3045 127),Z7840,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4796 u22 22) u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1290,(R Z5783 u36 36),Z1290,Z1290⟩,⟨(R u42 Z2353 42),Z6842,(R u42 Z2353 42),(R u42 Z2353 42)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z544 79),(R (R Z5076 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1507,Z6050,Z1507,Z1507⟩,⟨(R u49 Z2551 49),Z7215,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3460⟩,⟨⟨(R u79 Z742 79),(R (R Z5349 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1808,Z6288,Z1808,Z1808⟩,⟨(R Z2800 u102 102),Z7579,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3688⟩⟩,⟨⟨⟨Z141,(R (R Z4270 u22 22) u86 86),Z141,Z141⟩,⟨(R Z1046 u22 22),(R Z5562 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 (R u42 Z2138 42) 44),Z6618,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,(R u122 Z3110 122)⟩,⟨⟨(R u79 Z346 79),Z4894,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1388,(R Z5813 u102 102),Z1388,Z1388⟩,⟨Z2377,Z6919,Z2377,Z2377⟩,(R u63 Z3267 63)⟩,⟨⟨(R u74 Z605 74),Z5144,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1550 u86 86),Z6079,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2621 113),Z7249,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3517⟩,⟨⟨(R u15 Z761 15),(R (R Z5371 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1873,Z6406,Z1873,Z1873⟩,⟨(R u127 Z2850 127),Z7637,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5396 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1934,Z6462,Z1934,Z1934⟩,⟨(R u88 Z2903 88),Z7694,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4568 u36 36),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1181,(R Z5674 u102 102),Z1181,Z1181⟩,⟨(R u44 (R u42 Z2254 42) 44),Z6719,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,(R Z3199 u58 58)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4968 u90 90),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u84 Z1428 84),Z5978,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u104 Z2495 104),Z6982,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3319⟩,⟨⟨Z680,(R (R Z5314 u22 22) u86 86),Z680,Z680⟩,⟨(R u88 Z1647 88),Z6195,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u84 Z2689 84),Z7354,(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3911 u22 22) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z934,(R Z5469 u36 36),Z934,Z934⟩,⟨Z2015,Z6526,Z2015,Z2015⟩,⟨(R u122 Z2992 122),Z7746,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z249,Z4765,Z249,Z249⟩,⟨Z1256,(R (R Z5757 u36 36) u102 102),Z1256,Z1256⟩,⟨Z2338,Z6816,Z2338,Z2338⟩,(R u122 Z3222 122)⟩,⟨⟨(R (R u74 Z507 74) u106 106),(R Z5015 u36 36),(R (R u74 Z507 74) u106 106),(R (R u74 Z507 74) u106 106)⟩,⟨Z1482,Z6018,Z1482,Z1482⟩,⟨(R u113 Z2533 113),Z7023,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3375⟩,⟨⟨(R u74 Z714 74),(R (R (R Z5336 u22 22) u86 86) u90 90),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1762 u106 106),Z6255,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2743 113),Z7450,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4160,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z5538 u90 90),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6572,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,(R u127 Z3056 127)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4816 u36 36) u90 90),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R Z1314 u10 10) u58 58),(R Z5790 u102 102),(R (R Z1314 u10 10) u58 58),(R (R Z1314 u10 10) u58 58)⟩,⟨Z2357,Z6860,Z2357,Z2357⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z5080 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1516,Z6059,Z1516,Z1516⟩,⟨(R u113 Z2571 113),Z7228,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3467⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5353 u22 22) u36 36) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1815,Z6310,Z1815,Z1815⟩,⟨(R (R Z2804 u86 86) u102 102),Z7586,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3725⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4277 u22 22) u86 86) u102 102),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1065,(R Z5583 u90 90),Z1065,Z1065⟩,⟨(R u44 Z2191 44),Z6658,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u63 Z3127 63)⟩,⟨⟨Z364,(R (R Z4937 u22 22) u86 86),Z364,Z364⟩,⟨Z1393,Z5828,Z1393,Z1393⟩,⟨(R (R Z2395 u102 102) u106 106),Z6924,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z621 15),(R Z5153 u36 36),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6088,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),Z7263,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3536⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5376 u22 22) u36 36) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1894,Z6410,Z1894,Z1894⟩,⟨Z2860,Z7644,Z2860,Z2860⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5407 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1944,Z6478,Z1944,Z1944⟩,⟨(R u49 Z2927 49),Z7710,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4680,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5713 u36 36),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6727,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,(R Z3203 u58 58)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4977 u90 90),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u84 Z1438 84),Z5990,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2511 49),Z6988,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3326⟩,⟨⟨Z695,(R (R (R Z5318 u22 22) u86 86) u102 102),Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6210,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2694,Z7368,Z2694,Z2694⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4057 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z949 84),(R (R Z5511 u36 36) u90 90),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 Z2063 104),Z6538,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u122 (R (R Z3014 u90 90) u106 106) 122),Z7763,(R u122 (R (R Z3014 u90 90) u106 106) 122),(R u122 (R (R Z3014 u90 90) u106 106) 122)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4787 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1273,(R Z5762 u36 36),Z1273,Z1273⟩,⟨Z2344,Z6827,Z2344,Z2344⟩,(R u63 Z3234 63)⟩,⟨⟨(R (R (R u74 Z511 74) u90 90) u106 106),Z5032,(R (R (R u74 Z511 74) u90 90) u106 106),(R (R (R u74 Z511 74) u90 90) u106 106)⟩,⟨Z1496,Z6034,Z1496,Z1496⟩,⟨(R u113 Z2537 113),Z7032,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3393⟩,⟨⟨(R u15 Z726 15),(R (R Z5340 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1787 u36 36),Z6263,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2753,Z7567,Z2753,Z2753⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4184,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z5545 u36 36) u90 90),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2109,Z6588,Z2109,Z2109⟩,(R u127 Z3063 127)⟩,⟨⟨(R u79 Z328 79),Z4855,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1355,(R Z5802 u102 102),Z1355,Z1355⟩,⟨(R u42 Z2361 42),Z6881,(R u42 Z2361 42),(R u42 Z2361 42)⟩,(R u127 Z3258 127)⟩,⟨⟨Z565,(R (R Z5085 u22 22) u86 86),Z565,Z565⟩,⟨(R Z1526 u22 22),Z6064,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z7235,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3493⟩,⟨⟨(R u79 Z750 79),(R (R Z5360 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z1850 104),Z6319,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 Z2815 63),Z7593,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4294 u22 22) u86 86),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1072 u86 86),Z5606,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2235,Z6663,Z2235,Z2235⟩,(R u127 Z3152 127)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4941 u22 22) u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1398,Z5863,Z1398,Z1398⟩,⟨(R (R Z2400 u102 102) u106 106),Z6959,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z645 79),(R Z5160 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6095,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),Z7287,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3557⟩,⟨⟨(R u79 Z785 79),(R (R (R Z5380 u22 22) u36 36) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1912,Z6419,Z1912,Z1912⟩,⟨Z2886,Z7650,Z2886,Z2886⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R (R Z5413 u22 22) u86 86),Z864,Z864⟩,⟨(R Z1998 u40 40),Z6488,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z7727,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4735 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5739,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2317,Z6753,Z2317,Z2317⟩,Z3212⟩,⟨⟨(R u65 Z446 65),Z4987,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1447,Z5998,Z1447,Z1447⟩,⟨(R u113 Z2525 113),Z6997,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3341⟩,⟨⟨(R u74 Z703 74),(R (R Z5326 u22 22) u86 86),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6222,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2718 49),Z7395,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4098,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,(R Z5521 u90 90),Z969,Z969⟩,⟨(R u104 Z2074 104),Z6548,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3018,Z7806,Z3018,Z3018⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4791 u22 22) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1285 u90 90),(R Z5777 u36 36),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u42 Z2349 42),Z6835,(R u42 Z2349 42),(R u42 Z2349 42)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u15 Z524 15),Z5052,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1501,Z6039,Z1501,Z1501⟩,⟨(R u49 Z2544 49),Z7182,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3451⟩,⟨⟨(R u15 Z732 15),(R (R Z5344 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1796,Z6279,Z1796,Z1796⟩,⟨(R Z2777 u22 22),Z7574,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4262 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,(R (R Z5551 u90 90) u102 102),Z1023,Z1023⟩,⟨(R Z2133 u106 106),Z6607,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u44 Z3091 44)⟩,⟨⟨(R u79 Z340 79),(R Z4866 u36 36),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1371,(R Z5809 u102 102),Z1371,Z1371⟩,⟨(R u42 Z2365 42),Z6909,(R u42 Z2365 42),(R u42 Z2365 42)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u74 Z594 74),(R (R Z5105 u36 36) u90 90),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1542,Z6070,Z1542,Z1542⟩,⟨(R u49 Z2595 49),Z7242,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3500⟩,⟨⟨(R u79 Z754 79),(R (R Z5365 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z1857 104),Z6343,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2840 127),Z7630,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4300 u22 22) u86 86),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1141,(R Z5615 u36 36),Z1141,Z1141⟩,⟨(R Z2240 u108 108),Z6690,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u104 Z386 104),(R (R Z4946 u22 22) u86 86),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1406,Z5887,Z1406,Z1406⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6971,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z656 79),Z5166,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1606,Z6176,Z1606,Z1606⟩,⟨(R (R Z2671 u20 20) u36 36),Z7330,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3569⟩,⟨⟨(R u79 Z789 79),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1920 u102 102),Z6442,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u88 Z2892 88),Z7674,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25790 ok25790)
