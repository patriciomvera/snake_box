import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s37181 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 81370034634760) (lf 57349)) (node (lf 1826959) (lf 927848737702264884) (lf 101161244229668) (lf 1826959)) (node (lf 138551150149788) (lf 8265069172313467502620) (lf 138551150149788) (lf 138551150149788)) (node (lf 16443580645) (lf 6376095752) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885804043) (lf 3473723) (lf 1098987168514752520) (lf 2885804043)) (node (lf 1053944579064422562) (lf 119857707090010) (lf 7305757423382114566186) (lf 1053944579064422562)) (node (lf 58829979639883) (lf 119854284357676) (lf 58829979639883) (lf 58829979639883)) (node (lf 138554371817700) (lf 1098959680724262932) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14161207443) (lf 3408249) (lf 7231952416195958210572) (lf 14161207443)) (node (lf 33538661834789) (lf 9150485859658302554128) (lf 1062950674377703480) (lf 33538661834789)) (node (lf 12470512453668972421186) (lf 9150485880549023481910) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986896983) (lf 860290894866645042) (lf 7986896983) (lf 7986896983))) (node (node (lf 828750302635278484) (lf 1116999920173121560) (lf 9002812830075578630164) (lf 828750302635278484)) (node (lf 11511056563710617616408) (lf 9150485864056349065240) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1126021967331803290) (lf 981894677446475848) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 114852675792889672658419804) (lf 1062958370959122502) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1204363) (lf 3490073) (lf 134148203511816) (lf 1204363)) (node (lf 10805780625) (lf 1116992774085738550) (lf 1044943972181000228) (lf 10805780625)) (node (lf 565315) (lf 819750793317302316) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 860278797688422412) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740957921293) (lf 3293509) (lf 6272559594774731063308) (lf 24740957921293)) (node (lf 11068532857727317475340) (lf 1135043458626453624) (lf 1062942977796309034) (lf 11068532857727317475340)) (node (lf 6241738765) (lf 900815590502498350) (lf 6241738765) (lf 6241738765)) (node (lf 7584211049) (lf 115461539381284) (lf 7584211049) (lf 7584211049))) (node (node (lf 99516071190675) (lf 3408255) (lf 882782498953134092) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 6420169582758764707864) (lf 8560235109484052758588) (lf 93091568025198314593337364)) (node (lf 2007189) (lf 1135009369000771642) (lf 2007189) (lf 2007189)) (node (lf 70926621122665) (lf 909832140437930040) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1286173) (lf 1008895937198424092) (lf 882786896999645204) (lf 1286173)) (node (lf 67623924949035) (lf 810733698323677212) (lf 67623924949035) (lf 67623924949035)) (node (lf 778327) (lf 1117005965339525198) (lf 778327) (lf 778327)) (node (lf 1153060609606910140) (lf 115454895603775) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 882803388063301640) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 136350381572160) (lf 7305676356389798494246) (lf 88255274414894044026257412)) (node (lf 56630687883271) (lf 963870381587218476) (lf 56630687883271) (lf 56630687883271)) (node (lf 16712016103) (lf 122604942491660) (lf 16712016103) (lf 16712016103))) (node (node (lf 5301739535) (lf 3490135) (lf 945832893064970252) (lf 5301739535)) (node (lf 96218744414351) (lf 9150287701274697891856) (lf 9002893911361545863218) (lf 96218744414351)) (node (lf 131405532717255) (lf 9297996781644673400884) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 1004403883113906214) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910035) (lf 900799095143686160) (lf 9003056020057410568204) (lf 1677910035)) (node (lf 1098981675520925844) (lf 83570400264216) (lf 1062957271447470148) (lf 1098981675520925844)) (node (lf 135804116066455) (lf 981894675969933376) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114409) (lf 103360469106748) (lf 16712114409) (lf 16712114409))) (node (node (lf 86322065875085) (lf 10939269164) (lf 1098959680724238356) (lf 86322065875085)) (node (lf 9224227824150619963546) (lf 6862999529118679597084) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843843) (lf 1135030259722092640) (lf 843843) (lf 843843)) (node (lf 2105535) (lf 134153237332060) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13355901063) (lf 3457327) (lf 103360267517960) (lf 13355901063)) (node (lf 1515687) (lf 981897981551394894) (lf 9002893904764476096550) (lf 1515687)) (node (lf 57729259987013) (lf 7516717100) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 860290892853379092) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956877) (lf 3342691) (lf 6936741460621285212172) (lf 9731956877)) (node (lf 102816619602099) (lf 7379517363785671557136) (lf 8560136028093227171896) (lf 102816619602099)) (node (lf 6510206993) (lf 963869283820683316) (lf 6510206993) (lf 6510206993)) (node (lf 16443662517) (lf 1099000915765919782) (lf 16443662517) (lf 16443662517))) (node (node (lf 1253401) (lf 878300893584719896) (lf 8707610881700160389140) (lf 1253401)) (node (lf 7010591510958326464662) (lf 819738702581776408) (lf 8707908148962381332554) (lf 7010591510958326464662)) (node (lf 16711950489) (lf 1117015860944044096) (lf 16711950489) (lf 16711950489)) (node (lf 16980599003) (lf 1044942878508122180) (lf 16980599003) (lf 16980599003))) (node (node (lf 221207) (lf 138551552344108) (lf 909820588183601188) (lf 221207)) (node (lf 35738221912093) (lf 9150422815860589019164) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925283) (lf 122606686879752) (lf 1925283) (lf 1925283)) (node (lf 8658034785) (lf 828739301008310280) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 155655) (lf 3211529) (lf 91262015537160) (lf 155655)) (node (lf 2214830097) (lf 1008913530995081268) (lf 882808885621522468) (lf 2214830097)) (node (lf 516151) (lf 963856089681149980) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 129755190755336) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3309885) (lf 1098989367538040840) (lf 9597722763)) (node (lf 33538124898341) (lf 1135026965952036954) (lf 9002857878166480322602) (lf 33538124898341)) (node (lf 981897982089117834) (lf 1135030259721961516) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211047) (lf 122606955348004) (lf 7584211047) (lf 7584211047))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 828739303424589836) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 9150512881256066826256) (lf 7305793462074738245692) (lf 64324987412517)) (node (lf 14698602707) (lf 9150512902146787754038) (lf 14698602707) (lf 14698602707)) (node (lf 16712130791) (lf 1004411580500721714) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959644179) (lf 107212853051420) (lf 7453313349478921994260) (lf 3959644179)) (node (lf 101717107974297) (lf 9150512885654113337368) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332555816989) (lf 9150593976835685220424) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852565098911132447113276) (lf 1099000917913403462) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597587) (lf 3522845) (lf 1098969576328445960) (lf 1597587)) (node (lf 1335331) (lf 102265520652346) (lf 1062960569982205988) (lf 1335331)) (node (lf 1614019) (lf 819754091852234796) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 860288693293219852) (lf 16577781959) (lf 16577781959))) (node (node (lf 80999653353768227677749252) (lf 3260743) (lf 7748299120674179547148) (lf 80999653353768227677749252)) (node (lf 25841409253391) (lf 6715299469142098378768) (lf 7231952437086679138354) (lf 25841409253391)) (node (lf 565261) (lf 1008901981559586862) (lf 565261) (lf 565261)) (node (lf 13577380161132323242088) (lf 14966030372) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321931657349) (lf 3539327) (lf 8560181039900245147660) (lf 86321931657349)) (node (lf 134702591025331) (lf 702645109048705048) (lf 1098981670956793916) (lf 134702591025331)) (node (lf 65426781003847) (lf 900822187572265018) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259515448) (lf 1044940129259290680) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 18143888187405) (lf 1116999920441557020) (lf 7453376399873705295892) (lf 18143888187405)) (node (lf 94905178124558541550600218) (lf 900805692213264412) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 9150566962934502342742) (lf 1827031) (lf 1827031)) (node (lf 1056887) (lf 1044950575089516626) (lf 1056887) (lf 1056887)))) (node (node (node (lf 107762072780933) (lf 3326247) (lf 1062947375842476040) (lf 107762072780933)) (node (lf 56628003266567) (lf 963880284506996808) (lf 8707664934791293583398) (lf 56628003266567)) (node (lf 118211393167559) (lf 1116992771199516716) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712016073) (lf 1062954524816015372) (lf 16712016073) (lf 16712016073))) (node (node (lf 9731956875) (lf 3293533) (lf 1098955282677268492) (lf 9731956875)) (node (lf 1433745) (lf 927820693310373904) (lf 945853784457363506) (lf 1433745)) (node (lf 999912930287337614) (lf 98963563216948) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9224480056519836713138) (lf 882796792805621798) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838659591) (lf 963877532305375248) (lf 828743699055018004) (lf 5838659591)) (node (lf 65424633258023) (lf 6715425574329711493144) (lf 9003074065242245660740) (lf 65424633258023)) (node (lf 2040023) (lf 1135017065582231616) (lf 2040023) (lf 2040023)) (node (lf 16712016057) (lf 891820491177246788) (lf 16712016057) (lf 16712016057))) (node (node (lf 103914654638229) (lf 117658683621420) (lf 765703198936973348) (lf 103914654638229)) (node (lf 35738222026797) (lf 8264952078723155656732) (lf 35738222026797) (lf 35738222026797)) (node (lf 106994141370981130044981282) (lf 107764958093380) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056383) (lf 1062977062656868447) (lf 2056383) (lf 2056383)))) (node (node (node (lf 40133852209159) (lf 3195187) (lf 891820483057057800) (lf 40133852209159)) (node (lf 1400875) (lf 113262784806990) (lf 8707809049979369701414) (lf 1400875)) (node (lf 57729259986953) (lf 981894675969933356) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 1004411578487455764) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675923) (lf 3342697) (lf 8560054939110678544396) (lf 1543675923)) (node (lf 133603213615283) (lf 7896044212248988041232) (lf 7453367412465659838520) (lf 133603213615283)) (node (lf 598033) (lf 9150593965840568942644) (lf 598033) (lf 598033)) (node (lf 136905641205941) (lf 1004411579963850794) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 31337759285257) (lf 89620398735384) (lf 7231889370199221420052) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 9297996766251510611992) (lf 8707908153360427843666) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 7896134315027861192776) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 1098986074036666436) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319067) (lf 900815593925050414) (lf 1098971775351734308) (lf 1319067)) (node (lf 68723570810925) (lf 981870486714056732) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 105015977410568) (lf 1876069) (lf 1876069)) (node (lf 8657838145) (lf 945832893064773640) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 103358119837704) (lf 1138821)) (node (lf 4362346521) (lf 1135014320561684532) (lf 1098981670956531748) (lf 4362346521)) (node (lf 1564847) (lf 9298140883638609985564) (lf 1564847) (lf 1564847)) (node (lf 7986815079) (lf 134148203995144) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476787339) (lf 3440961) (lf 127550328897544) (lf 11476787339)) (node (lf 59927477723179) (lf 1117015865977405536) (lf 8707746001783609655338) (lf 59927477723179)) (node (lf 614469) (lf 7379508373079091216430) (lf 614469) (lf 614469)) (node (lf 7449927727) (lf 122608163455012) (lf 7449927727) (lf 7449927727))) (node (node (lf 29139004497941) (lf 3375485) (lf 7231970430594467725324) (lf 29139004497941)) (node (lf 64325524332597) (lf 9150548910053085855760) (lf 8560172059089269456956) (lf 64325524332597)) (node (lf 1728709) (lf 1008906379606097974) (lf 1728709) (lf 1728709)) (node (lf 16577880247) (lf 1044940128856637490) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550643867) (lf 878301993364799516) (lf 9002839851673342902292) (lf 12550643867)) (node (lf 12416622745) (lf 8265123213309972791320) (lf 12416622745) (lf 12416622745)) (node (lf 8389402717) (lf 9298276015816687157320) (lf 8389402717) (lf 8389402717)) (node (lf 139105067180221) (lf 111057050501194) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1409359877) (lf 3490079) (lf 891806189405683720) (lf 1409359877)) (node (lf 417827) (lf 1008908582051905594) (lf 127550328897572) (lf 417827)) (node (lf 1613893) (lf 927840484519739436) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1004410478438940684) (lf 1908841) (lf 1908841))) (node (node (lf 702640716170477700) (lf 3162451) (lf 9002677717688710758412) (lf 702640716170477700)) (node (lf 11142328850567594852366) (lf 8264825971336519286800) (lf 7231970451485188653106) (lf 11142328850567594852366)) (node (lf 7315628101) (lf 819754092523339828) (lf 7315628101) (lf 7315628101)) (node (lf 7986896947) (lf 129749620613156) (lf 7986896947) (lf 7986896947))) (node (node (lf 10268876933) (lf 138551552344099) (lf 945832893736435724) (lf 10268876933)) (node (lf 103916265447573) (lf 702645112269930520) (lf 8560181070686570725444) (lf 103916265447573)) (node (lf 12618104422856248573974) (lf 8265105217603160948794) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775554793) (lf 882808887433527356) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51129237020685) (lf 98966985670700) (lf 9002902902068126203924) (lf 51129237020685)) (node (lf 103916399583387) (lf 1116978477548273692) (lf 103916399583387) (lf 103916399583387)) (node (lf 17248821409) (lf 9298167937122211463254) (lf 17248821409) (lf 17248821409)) (node (lf 974959) (lf 1098993765584724050) (lf 974959) (lf 974959)))) (node (node (node (lf 2617319431) (lf 3326251) (lf 891813885987192840) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 109958679560227) (lf 7231970444888118886438) (lf 10847144912192639614982)) (node (lf 118211393151111) (lf 1008908577555300396) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 1098955282677751820) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745222795) (lf 3440993) (lf 7231871351402665394188) (lf 11745222795)) (node (lf 30240126951443) (lf 1134986279256424464) (lf 1098976173398655026) (lf 30240126951443)) (node (lf 647241) (lf 8043681235024925491252) (lf 647241) (lf 647241)) (node (lf 13724936103172250681444) (lf 945860936248999974) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282175639) (lf 89619862257680) (lf 81370034765844) (lf 12282175639)) (node (lf 101717107957911) (lf 8264952076524132401176) (lf 1044943972181180486) (lf 101717107957911)) (node (lf 1843401) (lf 981902372551442496) (lf 1843401) (lf 1843401)) (node (lf 8389615723) (lf 909834883244310596) (lf 8389615723) (lf 8389615723))) (node (node (lf 720662262378037388) (lf 123156241842220) (lf 91265639432228) (lf 720662262378037388)) (node (lf 33539064504349) (lf 7379517370382741323804) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876163) (lf 105012755791880) (lf 1876163) (lf 1876163)) (node (lf 1958079) (lf 1099008064269221996) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9739988966106397196292) (lf 3326259) (lf 1044942872669356040) (lf 9739988966106397196292)) (node (lf 90067113590792198824411146) (lf 1008923975214694486) (lf 6936777505910978658346) (lf 90067113590792198824411146)) (node (lf 7047028745) (lf 1135017065582231596) (lf 7047028745) (lf 7047028745)) (node (lf 8389533805) (lf 105013293318164) (lf 8389533805) (lf 8389533805))) (node (node (lf 3422740499) (lf 3482023) (lf 6936777489418304241676) (lf 3422740499)) (node (lf 8929043885775664726162) (lf 1008885487811166224) (lf 9002893914660080746552) (lf 8929043885775664726162)) (node (lf 7584096329) (lf 900819985864589366) (lf 7584096329) (lf 7584096329)) (node (lf 16980549813) (lf 105014769713194) (lf 16980549813) (lf 16980549813))) (node (node (lf 10330428900450345598984) (lf 963859940656201752) (lf 9002776801278559600660) (lf 10330428900450345598984)) (node (lf 66524279136309) (lf 83570400428056) (lf 1099008059235991644) (lf 66524279136309)) (node (lf 67626072694811) (lf 9150512912042392404040) (lf 67626072694811) (lf 67626072694811)) (node (lf 2072701) (lf 945864786217418822) (lf 2072701) (lf 2072701))) (node (node (lf 1826977) (lf 1008913530592428078) (lf 891810587452260388) (lf 1826977)) (node (lf 103916399665309) (lf 1134992876326354972) (lf 103916399665309) (lf 103916399665309)) (node (lf 7047258149) (lf 108858027065352) (lf 7047258149) (lf 7047258149)) (node (lf 141304157634784) (lf 81366276538376) (lf 141304157634784) (lf 141304157634784))))) (node (node (node (node (lf 1138823) (lf 3293461) (lf 115454224138248) (lf 1138823)) (node (lf 6510092321) (lf 927848737836482614) (lf 1044942872669356068) (lf 6510092321)) (node (lf 96718788228421268288241696) (lf 1116978477548830748) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986798631) (lf 1004384090159480844) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624500363) (lf 3547567) (lf 1099005860212703240) (lf 13624500363)) (node (lf 59926403915789) (lf 136352529055856) (lf 8707755008982864412714) (lf 59926403915789)) (node (lf 6241738821) (lf 900815587818078254) (lf 6241738821) (lf 6241738821)) (node (lf 16040911055) (lf 108858027065380) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182836929063844724740) (lf 3506557) (lf 8560136003903971360780) (lf 10182836929063844724740)) (node (lf 33538661720085) (lf 9150593946049359642640) (lf 8707755018878469062716) (lf 33538661720085)) (node (lf 14161584277) (lf 963872580610555962) (lf 14161584277) (lf 14161584277)) (node (lf 9150697582724241866934) (lf 860290895269298232) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550627467) (lf 900827138327379996) (lf 8560136008302017871892) (lf 12550627467)) (node (lf 1531963) (lf 9150593950447406153752) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861148) (lf 981897975981359182) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104664527037) (lf 1062960575552520266) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 1062942977795899400) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 113262784528448) (lf 1099005860212703268) (lf 10773132750418740527108)) (node (lf 15369543813) (lf 1135006070465789996) (lf 15369543813) (lf 15369543813)) (node (lf 66528037642313) (lf 945832893937762316) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 85771571798148) (lf 3342675) (lf 828739301008506892) (lf 85771571798148)) (node (lf 16040452267) (lf 702640711002193936) (lf 9002857882564526833714) (lf 16040452267)) (node (lf 1695823) (lf 9150404814656219037748) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 1004396186532397094) (lf 16846332147) (lf 16846332147))) (node (node (lf 12147990677) (lf 878297594512916496) (lf 1044912086343974924) (lf 12147990677)) (node (lf 846777897163571348) (lf 837753097467297816) (lf 8707773037675025088580) (lf 846777897163571348)) (node (lf 14430036119) (lf 1116994970223247418) (lf 14430036119) (lf 14430036119)) (node (lf 16712130745) (lf 1004413780195098684) (lf 16712130745) (lf 16712130745))) (node (node (lf 85837127537679366701088780) (lf 100060054863916) (lf 945837291782946836) (lf 85837127537679366701088780)) (node (lf 138001260044443) (lf 7600842270470639566876) (lf 138001260044443) (lf 138001260044443)) (node (lf 942181) (lf 9150593986731289870426) (lf 942181) (lf 942181)) (node (lf 2105595) (lf 127558314950748) (lf 2105595) (lf 2105595)))) (node (node (node (lf 79187223900077411688054791) (lf 3457325) (lf 1098979471933243400) (lf 79187223900077411688054791)) (node (lf 12282290311) (lf 1117002671837872200) (lf 8707709970787567370278) (lf 12282290311)) (node (lf 8486466154191170060422) (lf 109955995140140) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846266603) (lf 1004393986301149204) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892968591) (lf 3162467) (lf 8560036924712169029644) (lf 13892968591)) (node (lf 92487031319406406334308386) (lf 7600869285471334072336) (lf 7231970454783723536440) (lf 92487031319406406334308386)) (node (lf 6510207049) (lf 9298059832039456702516) (lf 6510207049) (lf 6510207049)) (node (lf 13724936103172250566708) (lf 1044940128051331110) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12282159239) (lf 878287699444989976) (lf 6567788569145960087572) (lf 12282159239)) (node (lf 100617327796375) (lf 7379517368183718068248) (lf 9003074066341757288518) (lf 100617327796375)) (node (lf 1646745) (lf 119854284357696) (lf 1646745) (lf 1646745)) (node (lf 8255266875) (lf 1004418178778546244) (lf 8255266875) (lf 8255266875))) (node (node (lf 846764701413179532) (lf 136350381572140) (lf 828755793682972708) (lf 846764701413179532)) (node (lf 68723570860061) (lf 7379535384781250838556) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 81370235961352) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 76968229961736) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9740205143287027277828) (lf 3277113) (lf 945864778902454280) (lf 9740205143287027277828)) (node (lf 102816082649227) (lf 1117010368419266646) (lf 828755796099006506) (lf 102816082649227)) (node (lf 15638012101) (lf 1008923970718318636) (lf 15638012101) (lf 15638012101)) (node (lf 138554371817700) (lf 1062954525352886292) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10134659219) (lf 3309941) (lf 8560090967907697573900) (lf 10134659219)) (node (lf 33538930286643) (lf 7896107262643771342864) (lf 8707773031077955321912) (lf 33538930286643)) (node (lf 12396716473472877395984) (lf 1116992771199598646) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 8121147507) (lf 1062972119015325738) (lf 8121147507) (lf 8121147507))) (node (node (lf 101715631349909) (lf 1008913529116033048) (lf 7305712375291212873748) (lf 101715631349909)) (node (lf 35737953542169) (lf 7896107267041817853976) (lf 35737953542169) (lf 35737953542169)) (node (lf 120410684874907) (lf 963880278936961096) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366109) (lf 122608834805830) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826971) (lf 1135014320159031342) (lf 1098976173398310948) (lf 1826971)) (node (lf 103916332548252) (lf 8265042150715703230492) (lf 103916332548252) (lf 103916332548252)) (node (lf 7852564549) (lf 115461539381256) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 846758097832804360) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 1044916484389896200) (lf 90117)) (node (lf 8191210140627507527822) (lf 963877534721294388) (lf 1044936275599491108) (lf 8191210140627507527822)) (node (lf 1564735) (lf 927827292662120476) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 14966030344) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033287691) (lf 3506491) (lf 111056849027080) (lf 5033287691)) (node (lf 1053937981793255562) (lf 119859854573658) (lf 846770194608521258) (lf 1053937981793255562)) (node (lf 129207314800843) (lf 1135026961187029036) (lf 129207314800843) (lf 129207314800843)) (node (lf 16913375460) (lf 105014500835364) (lf 16913375460) (lf 16913375460))) (node (node (lf 12013756563) (lf 3424633) (lf 7305739392490930634764) (lf 12013756563)) (node (lf 33538661834773) (lf 9298059812248247402512) (lf 1098979471933538360) (lf 33538661834773)) (node (lf 12470404365078690807826) (lf 9298059833138968330294) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986798679) (lf 882810542271004722) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 1134996726496591896) (lf 6936804515414115024916) (lf 1269787)) (node (lf 11511308769138242404404) (lf 9298059816646293913624) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 9224371956382669815962) (lf 9150566955237920948296) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419772) (lf 1062972120894373958) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1335435) (lf 3375389) (lf 882796790993436680) (lf 1335435)) (node (lf 15100813465) (lf 1116999922186387510) (lf 1062958370958917668) (lf 15100813465)) (node (lf 581699) (lf 837765192095219756) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 1004393985764278284) (lf 15638257831) (lf 15638257831))) (node (node (lf 1946296333) (lf 3342661) (lf 6567707499954620760076) (lf 1946296333)) (node (lf 11068532865973856059404) (lf 5756068777307456864272) (lf 8707908131370195288106) (lf 11068532865973856059404)) (node (lf 7315480589) (lf 9150485876150976970798) (lf 7315480589) (lf 7315480589)) (node (lf 70926084186217) (lf 122609640030244) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 99516339626131) (lf 3441023) (lf 8560172032700990390284) (lf 99516339626131)) (node (lf 93091568025198314593222676) (lf 6641530511643681980440) (lf 8707809062073997606972) (lf 93091568025198314593222676)) (node (lf 16443285653) (lf 7600959380553625829434) (lf 16443285653) (lf 16443285653)) (node (lf 66528306077753) (lf 945860937456959544) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944730714125) (lf 1008913529384468508) (lf 8560172037099036901396) (lf 15944730714125)) (node (lf 94902964506261946789871642) (lf 819740897712635932) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778319) (lf 1135020364117442638) (lf 778319) (lf 778319)) (node (lf 1139548161054703804) (lf 115461539463250) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 891810587452260360) (lf 10000375941)) (node (lf 1368103) (lf 136352529055808) (lf 8707628905994274553894) (lf 1368103)) (node (lf 98531217821735768226848834) (lf 981884780365135916) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638257865) (lf 1044940126306500620) (lf 15638257865) (lf 15638257865))) (node (node (lf 3154239499) (lf 3539287) (lf 76971988254732) (lf 3154239499)) (node (lf 131403384971431) (lf 819734300642869264) (lf 8560181060790966075442) (lf 131403384971431)) (node (lf 113813078204559) (lf 900818886352961588) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 860290894061338662) (lf 16846315731) (lf 16846315731))) (node (node (lf 3691192343) (lf 900827137522073616) (lf 9003074034455920082956) (lf 3691192343)) (node (lf 1499191) (lf 1116976278525018136) (lf 1098986069003305028) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1008916274136809536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114361) (lf 122608163717180) (lf 16712114361) (lf 16712114361))) (node (node (lf 103914386186389) (lf 4496818220) (lf 8707908119275567382548) (lf 103914386186389)) (node (lf 9224227823600260169882) (lf 810733699129049116) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843811) (lf 9298276029010826690656) (lf 843811) (lf 843811)) (node (lf 2056439) (lf 134148203995228) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13356032135) (lf 3506479) (lf 1044938474622779400) (lf 13356032135)) (node (lf 1908903) (lf 1008919577168183374) (lf 8707755006783841157158) (lf 1908903)) (node (lf 40136939708425) (lf 136347495432236) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250187) (lf 882810540257738772) (lf 16846250187) (lf 16846250187))) (node (node (lf 10805715085) (lf 3178857) (lf 7231889365801174908940) (lf 10805715085)) (node (lf 100617462112403) (lf 8264961079325340647440) (lf 8707709980683172020280) (lf 100617462112403)) (node (lf 7583948817) (lf 8265123228703135580212) (lf 7583948817) (lf 7583948817)) (node (lf 16980582645) (lf 860285396771553322) (lf 16980582645) (lf 16980582645))) (node (node (lf 13745439023113) (lf 819744752580083736) (lf 9002758786880050085908) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 9150404799263056248856) (lf 1044950569250947154) (lf 9076653869361651925158)) (node (lf 16711753881) (lf 1135030259721961536) (lf 16711753881) (lf 16711753881)) (node (lf 16980598971) (lf 1044942872669577284) (lf 16980598971) (lf 16980598971))) (node (node (lf 221199) (lf 878300895061114926) (lf 93464662720548) (lf 221199)) (node (lf 68723839311917) (lf 9297996768450533867548) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990851) (lf 105014769303560) (lf 1990851) (lf 1990851)) (node (lf 8658034753) (lf 846753699786227720) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 155659) (lf 3260681) (lf 93461307228168) (lf 155659)) (node (lf 4362346525) (lf 98966986162228) (lf 103360267517988) (lf 4362346525)) (node (lf 516143) (lf 8265123215508996046876) (lf 516143) (lf 516143)) (node (lf 1099008067021611204) (lf 129749620613128) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 10403029131) (lf 3350935) (lf 115454895603720) (lf 10403029131)) (node (lf 24741897609229) (lf 123156241973344) (lf 7305793452179133595690) (lf 24741897609229)) (node (lf 1053955576127045770) (lf 136347495825452) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211023) (lf 105015306240036) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 3539321) (lf 8560117989505461846028) (lf 1220629)) (node (lf 64324987412501) (lf 8043744265628499492880) (lf 7453367414664683094076) (lf 64324987412501)) (node (lf 16309248211) (lf 8043744286519220420662) (lf 16309248211) (lf 16309248211)) (node (lf 16712130775) (lf 945860937054306354) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107389979) (lf 878297595318222876) (lf 828743701471100948) (lf 6107389979)) (node (lf 136901614297269) (lf 8043744270026546003992) (lf 136901614297269) (lf 136901614297269)) (node (lf 8389369947) (lf 9298167929425630068808) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792886373586534460) (lf 945866985240674378) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 828755793682972680) (lf 7158066364012550996100)) (node (lf 303139) (lf 900827140340645946) (lf 115454895603748) (lf 303139)) (node (lf 1630403) (lf 837768490630152236) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 860290892316508172) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321394720907) (lf 3293511) (lf 666609716838957068) (lf 86321394720907)) (node (lf 61026049810471) (lf 684626312492679184) (lf 8560118010396182773810) (lf 61026049810471)) (node (lf 893021) (lf 9150593962542034059310) (lf 893021) (lf 893021)) (node (lf 1990771) (lf 127556167467044) (lf 1990771) (lf 1990771))) (node (node (lf 99516339658901) (lf 89620667195420) (lf 8707754992490189996044) (lf 99516339658901)) (node (lf 103915996995733) (lf 7379400274593406222360) (lf 8707908141265799938108) (lf 103915996995733)) (node (lf 12618104422856248672326) (lf 9150485882748046737466) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13872496543863466164280) (lf 1062954527768805432) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537319477269) (lf 1134996726765027356) (lf 891794096254402580) (lf 33537319477269)) (node (lf 103916399648939) (lf 963856087935975452) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 9298140915524447191126) (lf 1827023) (lf 1827023)) (node (lf 1056863) (lf 1062964968028889170) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1105927) (lf 3162411) (lf 1098976173398310920) (lf 1105927)) (node (lf 10846928735012479320070) (lf 981894683016511560) (lf 9002812839971183280166) (lf 10846928735012479320070)) (node (lf 127007486189767) (lf 1135007169977434156) (lf 127007486189767) (lf 127007486189767)) (node (lf 1117020816129425608) (lf 1062926485121916940) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9731956871) (lf 3318163) (lf 6272640659568023879692) (lf 9731956871)) (node (lf 1425552) (lf 1008885487811002384) (lf 8707809056576439468082) (lf 1425552)) (node (lf 1071978770998050958) (lf 1116991671687970868) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007157) (lf 1004410480183771174) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 981891930814890000) (lf 846758097832935444) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 810731500105793560) (lf 8560199086184591867974) (lf 93696104730989123407855638)) (node (lf 1761433) (lf 1008919572671742016) (lf 1761433) (lf 1761433)) (node (lf 9445854497302812360888) (lf 891820484734795844) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914654638221) (lf 117660831105068) (lf 846767993437601828) (lf 103914654638221)) (node (lf 35738222026781) (lf 810733702350274588) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 122608834625599) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 1062977070374420584) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13745036271621) (lf 3227955) (lf 909834881834975240) (lf 13745036271621)) (node (lf 32438747504683) (lf 1117005970372755534) (lf 1062940778773053478) (lf 32438747504683)) (node (lf 7047028805) (lf 1008916274136809516) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 909832138022010900) (lf 1941613) (lf 1941613))) (node (node (lf 1812111379) (lf 3285391) (lf 8707628891700623392780) (lf 1812111379)) (node (lf 133603213631667) (lf 900799095143661584) (lf 882806688208945208) (lf 133603213631667)) (node (lf 925793) (lf 9298167918430513791028) (lf 925793) (lf 925793)) (node (lf 16712114357) (lf 1004413778987139114) (lf 16712114357) (lf 16712114357))) (node (node (lf 31338296188937) (lf 107212584779800) (lf 7305676346494193844244) (lf 31338296188937)) (node (lf 1515577) (lf 900803493190172696) (lf 9003074072938827055186) (lf 1515577)) (node (lf 67626206978131) (lf 8043708267617806041160) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846250171) (lf 1098986069003329604) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319063) (lf 900827139535339566) (lf 828760191729549348) (lf 1319063)) (node (lf 68723570810909) (lf 1008892084880932892) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315726437) (lf 107764957872136) (lf 7315726437) (lf 7315726437)) (node (lf 17249050873) (lf 76971988058120) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 107756703219720) (lf 1204357)) (node (lf 6509830169) (lf 100066497396790) (lf 891820483057057828) (lf 6509830169)) (node (lf 70922862534689) (lf 1008892085954936860) (lf 70922862534689) (lf 70922862534689)) (node (lf 7047274567) (lf 134155384815624) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 3473729) (lf 129749620588552) (lf 13624270987)) (node (lf 59926403964941) (lf 1135030262339436640) (lf 7748524317148222898218) (lf 59926403964941)) (node (lf 761931) (lf 8043600166933097791534) (lf 761931) (lf 761931)) (node (lf 7449731119) (lf 107764957872164) (lf 7449731119) (lf 7449731119))) (node (node (lf 29138736029701) (lf 3391869) (lf 7453331359479384997900) (lf 29138736029701)) (node (lf 31339638464533) (lf 9298122862643030704144) (lf 8707746011679214305340) (lf 31339638464533)) (node (lf 2007251) (lf 9150593966940080570422) (lf 2007251) (lf 2007251)) (node (lf 16577781975) (lf 1062954527366152242) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698127515) (lf 837759151358033948) (lf 7231970434992514236436) (lf 14698127515)) (node (lf 16711622837) (lf 981868289167409176) (lf 16711622837) (lf 16711622837)) (node (lf 6510321693) (lf 8265105228598277226574) (lf 6510321693) (lf 6510321693)) (node (lf 141304224719085) (lf 122609103241290) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483101701) (lf 3522847) (lf 909820588183601160) (lf 2483101701)) (node (lf 1368227) (lf 102265521045562) (lf 129749620588580) (lf 1368227)) (node (lf 11953940559313576148996) (lf 963869282075574316) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642343) (lf 1004411577950584844) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 79174300680324) (lf 3195219) (lf 747674506507878412) (lf 79174300680324)) (node (lf 11142328850567594819598) (lf 684626315713904656) (lf 846774592655032370) (lf 11142328850567594819598)) (node (lf 6241689613) (lf 7379517383576880857140) (lf 6241689613) (lf 6241689613)) (node (lf 8255332435) (lf 129757338239012) (lf 8255332435) (lf 8255332435))) (node (node (lf 12147957909) (lf 878285499884830736) (lf 8560235083095773691916) (lf 12147957909)) (node (lf 134702859493557) (lf 9150287705672744402968) (lf 8707755023276515573828) (lf 134702859493557)) (node (lf 14430134471) (lf 1008908578629353530) (lf 14430134471) (lf 14430134471)) (node (lf 16712130805) (lf 1004410481660166204) (lf 16712130805) (lf 16712130805))) (node (node (lf 51131384569877) (lf 98960543219756) (lf 909808494763917332) (lf 51131384569877)) (node (lf 138001394393259) (lf 1134992876326191132) (lf 138001394393259) (lf 138001394393259)) (node (lf 140752589668512) (lf 1117010363386036310) (lf 140752589668512) (lf 140752589668512)) (node (lf 974943) (lf 1099000918718709842) (lf 974943) (lf 974943)))) (node (node (node (lf 4764803079) (lf 3375405) (lf 101161244229640) (lf 4764803079)) (node (lf 12282355879) (lf 109962102440008) (lf 7305757421183091310630) (lf 12282355879)) (node (lf 8486466157489772093634) (lf 102262098051116) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449960491) (lf 1099000914021089292) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892706443) (lf 3490145) (lf 7305658327697637818380) (lf 13892706443)) (node (lf 32439150206995) (lf 6715425569931664982032) (lf 8707908135768241799218) (lf 32439150206995)) (node (lf 794703) (lf 8265042163909842763828) (lf 794703) (lf 794703)) (node (lf 112434676557187077582389300) (lf 1004418176765280294) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14429659287) (lf 107212048302096) (lf 1044916484390027284) (lf 14429659287)) (node (lf 135802102669491) (lf 810731503327019032) (lf 1062958370959097926) (lf 135802102669491)) (node (lf 2040033) (lf 1008923970718318656) (lf 2040033) (lf 2040033)) (node (lf 8389615707) (lf 1004413780731969604) (lf 8389615707) (lf 8389615707))) (node (node (lf 846764701413228692) (lf 123158389325868) (lf 1044926379994693668) (lf 846764701413228692)) (node (lf 68723570860085) (lf 8264961085922410414108) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876131) (lf 76972189384712) (lf 1876131) (lf 1876131)) (node (lf 9445859000902036996286) (lf 1099008059235991647) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9740205138888510980100) (lf 3424565) (lf 1062957271447273480) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 1008923977362178134) (lf 9002812842170206535722) (lf 90068884478223274941366282)) (node (lf 13490512069) (lf 1008919572671741996) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930605) (lf 81370236551188) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5570224147) (lf 3539313) (lf 7231925394598193938444) (lf 5570224147)) (node (lf 8929061900174174208146) (lf 79172353916944) (lf 8560181064089500958776) (lf 8929061900174174208146)) (node (lf 6510157841) (lf 927841584031465526) (lf 6510157841) (lf 6510157841)) (node (lf 16443547829) (lf 122606955757610) (lf 16443547829) (lf 16443547829))) (node (node (lf 101715094462613) (lf 963877532842246168) (lf 6789203541226405904404) (lf 101715094462613)) (node (lf 35737953558553) (lf 1116976278525181976) (lf 9003074085033454960744) (lf 35737953558553)) (node (lf 104576584825608357357961242) (lf 9298086864632337252424) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084829) (lf 1004418178912763974) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1269911) (lf 95668451278894) (lf 97862709297188) (lf 1269911)) (node (lf 139100906021045) (lf 7600959364060951412764) (lf 139100906021045) (lf 139100906021045)) (node (lf 7852630117) (lf 122608834625544) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 765693303332175880) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3326229) (lf 6174310408) (lf 1204359)) (node (lf 10805813401) (lf 981891933365026870) (lf 1062957271447273508) (lf 10805813401)) (node (lf 11806492703664705601568) (lf 1134992876326748188) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6912794663) (lf 105012755988492) (lf 6912794663) (lf 6912794663))) (node (node (lf 7453250302387237781643) (lf 3178821) (lf 1099008059235991560) (lf 7453250302387237781643)) (node (lf 59927477723149) (lf 138549404860528) (lf 9002902914162754109482) (lf 59927477723149)) (node (lf 7315480645) (lf 1008901980485582894) (lf 7315480645) (lf 7315480645)) (node (lf 16040911023) (lf 122608834625572) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182836931262867980292) (lf 3539325) (lf 8707709956493916209164) (lf 10182836931262867980292)) (node (lf 64325524299813) (lf 1116971880479064080) (lf 909830484996472892) (lf 64325524299813)) (node (lf 16443400341) (lf 1008908577555349562) (lf 16443400341) (lf 16443400341)) (node (lf 2039929) (lf 882810542673657912) (lf 2039929) (lf 2039929))) (node (node (lf 14698111115) (lf 927848736091652124) (lf 8707709960891962720276) (lf 14698111115)) (node (lf 33539064487979) (lf 9298167903037351002136) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826911) (lf 1008919573745631310) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975724) (lf 1062960569982378058) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 4630618117) (lf 3260709) (lf 1098971775351734280) (lf 4630618117)) (node (lf 10773348927599370608674) (lf 123156241842240) (lf 1099008059235991588) (lf 10773348927599370608674)) (node (lf 1026930679425286276) (lf 837769590141796396) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282160193960349040712) (lf 76971988475916) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1171471) (lf 3359063) (lf 846753699786424332) (lf 1171471)) (node (lf 11745419407) (lf 7379400270195359711248) (lf 7305793456577180106802) (lf 11745419407)) (node (lf 5302214727) (lf 837768491032854580) (lf 5302214727) (lf 5302214727)) (node (lf 16443662547) (lf 860285396503117862) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147925125) (lf 878300893047848976) (lf 1062926485121892364) (lf 12147925125)) (node (lf 1098981675520925874) (lf 83567179038744) (lf 945863680062013508) (lf 1098981675520925874)) (node (lf 16577650839) (lf 1135009369001164858) (lf 16577650839) (lf 16577650839)) (node (lf 141303956283625) (lf 945860937725395004) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736280084) (lf 107214597963820) (lf 8707809040083765051412) (lf 85837127663781805736280084)) (node (lf 7010609527555859234970) (lf 7895990175650529263644) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 827459) (lf 9298167939321234718810) (lf 827459) (lf 827459)) (node (lf 2105591) (lf 129755190755420) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11208351879) (lf 3506477) (lf 882808885621522440) (lf 11208351879)) (node (lf 15503646887) (lf 1135017068199903304) (lf 7453367402570055188518) (lf 15503646887)) (node (lf 8486466157489704943750) (lf 113254932676652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 860280997248581652) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187857) (lf 3195235) (lf 8707610877302113878028) (lf 1187857)) (node (lf 92487031301390908245950482) (lf 8264952072126085890064) (lf 7305757431078695960632) (lf 92487031301390908245950482)) (node (lf 7583948873) (lf 8265069185507607035956) (lf 7583948873) (lf 7583948873)) (node (lf 16712114419) (lf 1062954526560845862) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429642887) (lf 89620398571544) (lf 6936723450620822208532) (lf 14429642887)) (node (lf 135801968418983) (lf 7600878297068635340824) (lf 945866978596896842) (lf 135801968418983)) (node (lf 2039961) (lf 1117012562409111616) (lf 2039961) (lf 2039961)) (node (lf 8255135803) (lf 107764958068804) (lf 8255135803) (lf 8255135803))) (node (node (lf 270363) (lf 136347495456812) (lf 846770192460890148) (lf 270363)) (node (lf 35738221977645) (lf 7896044218846057807900) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892515) (lf 122605478772744) (lf 1892515) (lf 1892515)) (node (lf 8658067553) (lf 747674506507681800) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1138699) (lf 3359035) (lf 108857825738760) (lf 1138699)) (node (lf 129205167055019) (lf 1135024766928781398) (lf 8707691958588081111082) (lf 129205167055019)) (node (lf 127556839325892) (lf 117655261069356) (lf 127556839325892) (lf 127556839325892)) (node (lf 138554371817700) (lf 1062930883168428052) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10403094675) (lf 3342709) (lf 8707664920497642422284) (lf 10403094675)) (node (lf 31339638579237) (lf 8043681215233716191248) (lf 945857082992246840) (lf 31339638579237)) (node (lf 1728595) (lf 7600959378354602573878) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 1098983323848310826) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805780629) (lf 89620399128600) (lf 801722103706828820) (lf 10805780629)) (node (lf 66524816023605) (lf 8043681219631762702360) (lf 66524816023605) (lf 66524816023605)) (node (lf 1126021967331868874) (lf 9150548940839411433544) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727329366077) (lf 1044943978019749958) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237135) (lf 837768497676632116) (lf 846777889042399268) (lf 1237135)) (node (lf 138551150198964) (lf 900805694897848348) (lf 138551150198964) (lf 138551150198964)) (node (lf 7852564517) (lf 115455096930312) (lf 7852564517) (lf 7852564517)) (node (lf 3260675) (lf 882786895388639240) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 155653) (lf 3457287) (lf 1062930883167813640) (lf 155653)) (node (lf 1318945) (lf 981891933230809140) (lf 1062950674377408548) (lf 1318945)) (node (lf 532543) (lf 8043744272225569259548) (lf 532543) (lf 532543)) (node (lf 16443613413) (lf 127556167467016) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885902347) (lf 3178813) (lf 1044946171204288520) (lf 2885902347)) (node (lf 1053944578863022218) (lf 1117012567442522202) (lf 8560136020396645777450) (lf 1053944578863022218)) (node (lf 120410416439435) (lf 123152819290156) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 122606686879780) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 3449251) (lf 7453313345080875483148) (lf 14161240211)) (node (lf 64325524299827) (lf 8265069165716397735952) (lf 8707908139066776682552) (lf 64325524299827)) (node (lf 12470512451469747699730) (lf 8265069186607118663734) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986667575) (lf 882803389875388466) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959660571) (lf 1135014318682636312) (lf 7231952420594004721684) (lf 3959660571)) (node (lf 11511308765289750364184) (lf 8265069170114444247064) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 6510321755) (lf 9298140907827865796680) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792889672658288700) (lf 1098987173548294214) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597579) (lf 3391773) (lf 945847186716147720) (lf 1597579)) (node (lf 15100813457) (lf 1135007172595253302) (lf 1098987168514752548) (lf 15100813457)) (node (lf 614467) (lf 95661806960684) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 860280996711710732) (lf 16040911047) (lf 16040911047))) (node (node (lf 3020038157) (lf 3162439) (lf 6936642381429482881036) (lf 3020038157)) (node (lf 11068532865973856010252) (lf 684626311150501904) (lf 9003074050948594499626) (lf 11068532865973856010252)) (node (lf 761925) (lf 9298059828740921819182) (lf 761925) (lf 761925)) (node (lf 7584194665) (lf 12818546724) (lf 7584194665) (lf 7584194665))) (node (node (lf 10537312403) (lf 3473791) (lf 8707745985290935238668) (lf 10537312403)) (node (lf 103916265447603) (lf 6715317487938654404632) (lf 1044938474623041596) (lf 103916265447603)) (node (lf 134154513055892) (lf 7896107285733515526202) (lf 134154513055892) (lf 134154513055892)) (node (lf 13872528070710259515496) (lf 105015709237304) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 33537051025429) (lf 89620667564060) (lf 8707745989688981749780) (lf 33537051025429)) (node (lf 94905178124558541550665770) (lf 837755296490553372) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843423) (lf 8265123247394833252438) (lf 1843423) (lf 1843423)) (node (lf 1153060609204256956) (lf 115455097012306) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 13221601413) (lf 3260711) (lf 97862709297160) (lf 13221601413)) (node (lf 30239724199943) (lf 138549404860480) (lf 6936777503711955402790) (lf 30239724199943)) (node (lf 98531217785703672605851654) (lf 1008906378532012076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016101) (lf 1044912086343999500) (lf 16712016101) (lf 16712016101))) (node (node (lf 3154239495) (lf 3391835) (lf 1044912086343516172) (lf 3154239495)) (node (lf 131403384971407) (lf 79169132527632) (lf 9002902918560800620594) (lf 131403384971407)) (node (lf 131405532717199) (lf 981883680853590068) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315699) (lf 1004406082137194534) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838675991) (lf 927831143100301328) (lf 765693303332306964) (lf 5838675991)) (node (lf 31339772796967) (lf 1134990677302935576) (lf 8707908145663846449220) (lf 31339772796967)) (node (lf 1843415) (lf 109958679560256) (lf 1843415) (lf 1843415)) (node (lf 17249018089) (lf 1044940129527726140) (lf 17249018089) (lf 17249018089))) (node (node (lf 103914386186381) (lf 109962102112300) (lf 9003056024455457079316) (lf 103914386186381)) (node (lf 1548349) (lf 7379508363183486566428) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 1135043453861691504) (lf 942187) (lf 942187)) (node (lf 2056431) (lf 134155384815708) (lf 2056431) (lf 2056431)))) (node (node (node (lf 891803995751956615) (lf 3522863) (lf 1062952873400696840) (lf 891803995751956615)) (node (lf 1908921) (lf 1008919579315667022) (lf 8707773021182350671910) (lf 1908921)) (node (lf 7047028807) (lf 138546787123244) (lf 7047028807) (lf 7047028807)) (node (lf 16846250155) (lf 882786897200971796) (lf 16846250155) (lf 16846250155))) (node (node (lf 87970662170764) (lf 3211625) (lf 7305676342096147333132) (lf 87970662170764)) (node (lf 133602945179827) (lf 9150404794865009737744) (lf 9002857885863061717048) (lf 133602945179827)) (node (lf 794697) (lf 9298140896832749518900) (lf 794697) (lf 794697)) (node (lf 139104933028021) (lf 882810541734133802) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 31337759301641) (lf 878301993096364056) (lf 6567806583544469602324) (lf 31337759301641)) (node (lf 9076653869361651925142) (lf 837753097870065688) (lf 1062964968028864594) (lf 9076653869361651925142)) (node (lf 1117015867253129368) (lf 136347495825472) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16846315739) (lf 1062957277017636932) (lf 16846315739) (lf 16846315739))) (node (node (lf 778263) (lf 878301994572759086) (lf 1044928579017981988) (lf 778263)) (node (lf 68723839311901) (lf 900805692213428252) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990819) (lf 105015306240008) (lf 1990819) (lf 1990819)) (node (lf 8657969249) (lf 882782497342062600) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 97859890610184) (lf 77978150488493595035746308)) (node (lf 6509830173) (lf 107214464221236) (lf 1044938474622779428) (lf 6509830173)) (node (lf 1564859) (lf 981870488190664732) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 134148203733000) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3375425) (lf 1044950569250865160) (lf 11476770955)) (node (lf 59926403964965) (lf 123158389456992) (lf 882798991627550762) (lf 59926403964965)) (node (lf 1053962173196812426) (lf 138546787516460) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584210991) (lf 105015708942372) (lf 7584210991) (lf 7584210991))) (node (node (lf 29138736029715) (lf 3187075) (lf 8707691942095406694412) (lf 29138736029715)) (node (lf 33538930286629) (lf 8265105194513416765456) (lf 7748515319844572790844) (lf 33538930286629)) (node (lf 14698569875) (lf 963870383332311094) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 105015306584114) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361555) (lf 810737553593761820) (lf 8560117993903508357140) (lf 10537361555)) (node (lf 12416639129) (lf 8265105198911463276568) (lf 12416639129) (lf 12416639129)) (node (lf 6241869853) (lf 1117002666804641864) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245805) (lf 1004418179181199434) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1089541) (lf 3440927) (lf 846770192460890120) (lf 1089541)) (node (lf 319523) (lf 981886984287633466) (lf 1044950569250865188) (lf 319523)) (node (lf 1663171) (lf 98960341893164) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 882810539720867852) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720901) (lf 3342663) (lf 8559955859918876213260) (lf 86321394720901)) (node (lf 11142112669538808283150) (lf 7379382255796850196496) (lf 8707691962986127622194) (lf 11142112669538808283150)) (node (lf 761869) (lf 1116988373153480750) (lf 761869) (lf 761869)) (node (lf 7852679251) (lf 129749620351012) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537345173) (lf 10939293740) (lf 909804096717406220) (lf 10537345173)) (node (lf 134702859460787) (lf 8043483061248158040088) (lf 9003074060844199149628) (lf 134702859460787)) (node (lf 12617996332616565440534) (lf 9298059835337991585850) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872528070710259417144) (lf 1098983324787834936) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 33537319477261) (lf 1135014318951071772) (lf 8560181044298291658772) (lf 33537319477261)) (node (lf 103916399648923) (lf 1008892084880769052) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843297) (lf 1008923971792142422) (lf 1843297) (lf 1843297)) (node (lf 1007735) (lf 1062972121699680338) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1006706695) (lf 3244331) (lf 846777889042399240) (lf 1006706695)) (node (lf 10847144912193109418018) (lf 1008916278633300040) (lf 6936804525309719674918) (lf 10847144912193109418018)) (node (lf 113812943986823) (lf 102258876825644) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925227) (lf 1062972117002059788) (lf 1925227) (lf 1925227))) (node (node (lf 11745239183) (lf 3375457) (lf 6567788564747913576460) (lf 11745239183)) (node (lf 1466419) (lf 79172353753104) (lf 1044932977064902706) (lf 1466419)) (node (lf 1071978770998018190) (lf 1135006070465888308) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867123) (lf 1004411579695415334) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10268893331) (lf 1008895936393117712) (lf 882786895388770324) (lf 10268893331)) (node (lf 93696104730989123407757334) (lf 7379508360984463310872) (lf 8560235114981610897478) (lf 93696104730989123407757334)) (node (lf 15101255881) (lf 113257214492736) (lf 15101255881) (lf 15101255881)) (node (lf 2056315) (lf 1004411581708681284) (lf 2056315) (lf 2056315))) (node (node (lf 103914386137229) (lf 119857706909740) (lf 882796790993436708) (lf 103914386137229)) (node (lf 68723839311931) (lf 9297969746852769595420) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 127556167467103) (lf 1925349) (lf 1925349)) (node (lf 2023615) (lf 1099005865245966440) (lf 2023615) (lf 2023615)))) (node (node (node (lf 40133852209157) (lf 3277107) (lf 945863679390810120) (lf 40133852209157)) (node (lf 58827026571307) (lf 1135020368882270286) (lf 8707908129171172032550) (lf 58827026571307)) (node (lf 4899512329) (lf 109958679560236) (lf 4899512329) (lf 4899512329)) (node (lf 8389501035) (lf 1004413777510744084) (lf 8389501035) (lf 8389501035))) (node (node (lf 3422724115) (lf 3375473) (lf 9002776796880513089548) (lf 3422724115)) (node (lf 6863008549520194945170) (lf 927820693310537744) (lf 8560172056890246201400) (lf 6863008549520194945170)) (node (lf 794641) (lf 1116991671688364084) (lf 794641) (lf 794641)) (node (lf 16980549861) (lf 945860936517435434) (lf 16980549861) (lf 16980549861))) (node (node (lf 10330320810210796666888) (lf 900827138058944536) (lf 765693306687799316) (lf 10330320810210796666888)) (node (lf 35737953558581) (lf 927825091357048856) (lf 1062977062656868444) (lf 35737953558581)) (node (lf 51133398278171) (lf 8265069196502723313736) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846119099) (lf 909835989198389318) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319055) (lf 927848737299611694) (lf 846774590507466788) (lf 1319055)) (node (lf 68723570745373) (lf 85769423683612) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852597349) (lf 107758515421192) (lf 7852597349) (lf 7852597349)) (node (lf 17249050849) (lf 1044912086343319560) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 108856349065224) (lf 1335429)) (node (lf 4362346513) (lf 107214598045750) (lf 909834881834975268) (lf 4362346513)) (node (lf 11806208975238779568160) (lf 9150593952646429409308) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274535) (lf 860268902083624972) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476885643) (lf 3506497) (lf 134148203970568) (lf 11476885643)) (node (lf 33538124849165) (lf 1135030264486920288) (lf 891806190882308138) (lf 33538124849165)) (node (lf 893003) (lf 8264961095818015064110) (lf 893003) (lf 893003)) (node (lf 16040943823) (lf 107758515421220) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182728842672787832836) (lf 3416479) (lf 7748479264659274694668) (lf 10182728842672787832836)) (node (lf 64325255864357) (lf 8265123208911926280208) (lf 9002893916859104002108) (lf 64325255864357)) (node (lf 1728661) (lf 1116992771199991862) (lf 1728661) (lf 1728661)) (node (lf 16577781943) (lf 1062972119552196658) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 878304192388087836) (lf 7453331363877431509012) (lf 12550627475)) (node (lf 16711622809) (lf 9298140881439586730008) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057693) (lf 963883577471844430) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719037) (lf 1044946177043005514) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 93464662720520) (lf 4630585349)) (node (lf 1400995) (lf 1135009371618508858) (lf 134148203970596) (lf 1400995)) (node (lf 15369576645) (lf 1008905279020367916) (lf 15369576645) (lf 15369576645)) (node (lf 66527500755017) (lf 1004413776973873164) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 85771571798154) (lf 3277139) (lf 765688905285795852) (lf 85771571798154)) (node (lf 11745452199) (lf 9150269686876188377104) (lf 8560136024794692288562) (lf 11745452199)) (node (lf 7315431437) (lf 8264961099116549947444) (lf 7315431437) (lf 7315431437)) (node (lf 7718199347) (lf 134153237332004) (lf 7718199347) (lf 7718199347))) (node (node (lf 99516339626117) (lf 878287698908119056) (lf 8707809035685718540300) (lf 99516339626117)) (node (lf 134702591025301) (lf 810731499300421656) (lf 9002902928456405270596) (lf 134702591025301)) (node (lf 14430134423) (lf 9150593969139103825978) (lf 14430134423) (lf 14430134423)) (node (lf 136905775554745) (lf 891817742196850748) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 51131384569869) (lf 107214463729708) (lf 8707773011286746021908) (lf 51131384569869)) (node (lf 102816351084699) (lf 6715398554930970476572) (lf 102816351084699) (lf 102816351084699)) (node (lf 843877) (lf 1135024762163953750) (lf 843877) (lf 843877)) (node (lf 909407) (lf 127556167467100) (lf 909407) (lf 909407)))) (node (node (node (lf 4764852231) (lf 3391789) (lf 1044936275599491080) (lf 4764852231)) (node (lf 11745419399) (lf 109958679560259) (lf 846767995585265702) (lf 11745419399)) (node (lf 7896134315035445444742) (lf 1116994970222805036) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7181262891) (lf 105013292859412) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745222791) (lf 3514795) (lf 7453232280287582666764) (lf 11745222791)) (node (lf 32439284424723) (lf 810727102059282448) (lf 9003056040948131495986) (lf 32439284424723)) (node (lf 925775) (lf 900818889037381684) (lf 925775) (lf 925775)) (node (lf 13724918087124272316468) (lf 105014501277734) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12282159251) (lf 1116999919636250640) (lf 1062930883167944724) (lf 12282159251)) (node (lf 101717107859607) (lf 9150395792063801491480) (lf 8707908146763358076998) (lf 101717107859607)) (node (lf 1843353) (lf 117655261069376) (lf 1843353) (lf 1843353)) (node (lf 8389615675) (lf 945863686705791044) (lf 8389615675) (lf 8389615675))) (node (node (lf 846764701413228684) (lf 10939662380) (lf 1062940778772611108) (lf 846764701413228684)) (node (lf 33539064438813) (lf 9150404801462079504412) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925351) (lf 81368088477704) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 1099008066416705644) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9740205143286557491204) (lf 3359031) (lf 1098986069003108360) (lf 9740205143286557491204)) (node (lf 90068884532266470469812234) (lf 117658683834454) (lf 6936804527508742930474) (lf 90068884532266470469812234)) (node (lf 128106595147973) (lf 113257214492716) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584194605) (lf 122605479362580) (lf 7584194605) (lf 7584194605))) (node (node (lf 5570256915) (lf 3178869) (lf 7748434228663000907788) (lf 5570256915)) (node (lf 8929061901273685835922) (lf 1116971880478670864) (lf 8707755016679445807160) (lf 8929061901273685835922)) (node (lf 7583899665) (lf 1008906378532094006) (lf 7583899665) (lf 7583899665)) (node (lf 9298276040563618513076) (lf 1044940128319766570) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10268893333) (lf 981891931351760920) (lf 6936777493816350752788) (lf 10268893333)) (node (lf 66524816023607) (lf 1134990677303099416) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357895706) (lf 8043744296414825070664) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084797) (lf 108864469696582) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1269903) (lf 107214061568046) (lf 1044932977064558628) (lf 1269903)) (node (lf 139100906021021) (lf 7896107269240841109532) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693637) (lf 111063492804616) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 801722100888010760) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 3375385) (lf 127550328438792) (lf 1335431)) (node (lf 10805813393) (lf 1008913531129298998) (lf 1098986069003108388) (lf 10805813393)) (node (lf 11806492703664705568800) (lf 9298275991627431346204) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040927463) (lf 76972189581324) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 3195205) (lf 666609713080860684) (lf 1155085)) (node (lf 11068316684945203691532) (lf 138551552344176) (lf 8707773023381373927466) (lf 11068316684945203691532)) (node (lf 5033730061) (lf 1135002771931004974) (lf 5033730061) (lf 5033730061)) (node (lf 16040714415) (lf 111063492804644) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182836931263069331460) (lf 3359103) (lf 9002857861673805905932) (lf 10182836931263069331460)) (node (lf 64325524299797) (lf 1134986279256981520) (lf 8707773033276978577468) (lf 64325524299797)) (node (lf 2007237) (lf 102262098100282) (lf 2007237) (lf 2007237)) (node (lf 66528440393833) (lf 882806688410271800) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698373275) (lf 963877533110681628) (lf 9002857866071852417044) (lf 14698373275)) (node (lf 67624059232299) (lf 1116976278525575192) (lf 67624059232299) (lf 67624059232299)) (node (lf 794719) (lf 9150593980134220103758) (lf 794719) (lf 794719)) (node (lf 9445872513900345131196) (lf 1062972121162809418) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 828760191729549320) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 10939662400) (lf 6936741474914936373286) (lf 10773348923200854310916)) (node (lf 1630279) (lf 100059853537324) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004680) (lf 105012756447244) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1140973579) (lf 3408215) (lf 882782497342259212) (lf 1140973579)) (node (lf 16040452263) (lf 7895909104260166680592) (lf 8560172053591711318066) (lf 16040452263)) (node (lf 7449731143) (lf 7379535397975390371892) (lf 7449731143) (lf 7449731143)) (node (lf 16443662515) (lf 1004400584578973734) (lf 16443662515) (lf 16443662515))) (node (node (lf 6641530511650192507012) (lf 878301992559493136) (lf 1098955282677727244) (lf 6641530511650192507012)) (node (lf 1098979476296319124) (lf 900803493190008856) (lf 8560235113882099269700) (lf 1098979476296319124)) (node (lf 135804116164807) (lf 927851479636181056) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249018101) (lf 1004418178241675324) (lf 17249018101) (lf 17249018101))) (node (node (lf 85837127663781805736280076) (lf 102265520603180) (lf 1044916484390486036) (lf 85837127663781805736280076)) (node (lf 9224227824150620029098) (lf 8264925057125391384604) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876647) (lf 1117012562409291866) (lf 876647) (lf 876647)) (node (lf 2105583) (lf 129749620613212) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13355835527) (lf 3359023) (lf 891816085010481160) (lf 13355835527)) (node (lf 127005875364007) (lf 1135017070347386952) (lf 8560172046994641551398) (lf 127005875364007)) (node (lf 1646665) (lf 117653516058668) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 860285395295158292) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140973577) (lf 3260771) (lf 9002758782482003574796) (lf 1140973577)) (node (lf 92487031319405306755432466) (lf 810727105280507920) (lf 7748479288848530505784) (lf 92487031319405306755432466)) (node (lf 5302198289) (lf 927840486801653812) (lf 5302198289) (lf 5302198289)) (node (lf 136905641320629) (lf 1062972118746890278) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14429905047) (lf 83567380365336) (lf 7231871355800711905300) (lf 14429905047)) (node (lf 135801968418967) (lf 7896026202248525037592) (lf 1044946171204436042) (lf 135801968418967)) (node (lf 16711950537) (lf 1135026961187029056) (lf 16711950537) (lf 16711950537)) (node (lf 16980599027) (lf 107758515617860) (lf 16980599027) (lf 16980599027))) (node (node (lf 270351) (lf 136352529055788) (lf 882798990016725028) (lf 270351)) (node (lf 35738221977629) (lf 8264979100320919928860) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990891) (lf 12818087944) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 765688905285599240) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2885787659) (lf 3391803) (lf 1044943972181000200) (lf 2885787659)) (node (lf 129204361715851) (lf 1008926174237950042) (lf 9002839863767970807850) (lf 129204361715851)) (node (lf 6107553867) (lf 1135024762163740716) (lf 6107553867) (lf 6107553867)) (node (lf 15906717924) (lf 1062972117538930708) (lf 15906717924) (lf 15906717924))) (node (node (lf 12013707411) (lf 3252619) (lf 9002812825677532119052) (lf 12013707411)) (node (lf 31339638579221) (lf 8265042144118633463824) (lf 8707809059874974351416) (lf 31339638579221)) (node (lf 63228026216531) (lf 8265042165009354391606) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147479) (lf 1099000916034355242) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393365) (lf 107212585173016) (lf 8560090972305744085012) (lf 12416393365)) (node (lf 66524279119897) (lf 8265042148516679974936) (lf 66524279119897) (lf 66524279119897)) (node (lf 999919527894007962) (lf 9298122893429356281928) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727329235005) (lf 1044943972181205062) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1564823) (lf 107214463828020) (lf 882806686598234148) (lf 1564823)) (node (lf 1135011022429913244) (lf 9150485866255372320796) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 6778560549) (lf 6174531592) (lf 6778560549) (lf 6778560549)) (node (lf 3285391) (lf 891794094777597960) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3178761) (lf 1098959680723648520) (lf 286725)) (node (lf 2214830105) (lf 1008905283517022260) (lf 1098979471933243428) (lf 2214830105)) (node (lf 516155) (lf 8265105201110486532124) (lf 516155) (lf 516155)) (node (lf 15906676933) (lf 127550328922120) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033517067) (lf 3277117) (lf 1062960569982205960) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 1135026963804553306) (lf 8707709972986590625834) (lf 8633913991695749628042)) (node (lf 1053962173398212802) (lf 1117015860944044076) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211051) (lf 105014769303588) (lf 7584211051) (lf 7584211051))) (node (node (lf 14161436819) (lf 3473785) (lf 7748461250260765179916) (lf 14161436819)) (node (lf 29140480991253) (lf 927820695592353808) (lf 9003074058645175894072) (lf 29140480991253)) (node (lf 12470512453668770955282) (lf 927841586313281590) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130803) (lf 891817741525762098) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107144219) (lf 89620667007004) (lf 7305739396888977145876) (lf 6107144219)) (node (lf 12416639157) (lf 927825093638864920) (lf 12416639157) (lf 12416639157)) (node (lf 68725987057755) (lf 1008916275210747976) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 1098987168514957382) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1335443) (lf 3490077) (lf 1062940778772611080) (lf 1335443)) (node (lf 1008894837687255184) (lf 1135014320695902262) (lf 111056849027108) (lf 1008894837687255184)) (node (lf 680003) (lf 95665028186156) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 860285394758287372) (lf 16040911015) (lf 16040911015))) (node (node (lf 3020136461) (lf 3211591) (lf 7231790286609372577804) (lf 3020136461)) (node (lf 1433647) (lf 6641512492847125954576) (lf 6936804531906789441586) (lf 1433647)) (node (lf 892997) (lf 8265105211006091182126) (lf 892997) (lf 892997)) (node (lf 8657969257) (lf 6376095780) (lf 8657969257) (lf 8657969257))) (node (node (lf 12147925139) (lf 3506559) (lf 9002893890470824935436) (lf 12147925139)) (node (lf 101716973740181) (lf 6862891440528599253016) (lf 1062952873400959036) (lf 101716973740181)) (node (lf 1761367) (lf 8265042167208377647162) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943288) (lf 122607895281720) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 33537051025421) (lf 107212853608476) (lf 9002893894868871446548) (lf 33537051025421)) (node (lf 94905178124558541550665754) (lf 85766202294300) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 981902374027870294) (lf 1827035) (lf 1827035)) (node (lf 1056891) (lf 122609640112210) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13221666949) (lf 3309863) (lf 1044932977064558600) (lf 13221666949)) (node (lf 56628540203047) (lf 927851487487967304) (lf 7231925408891845099558) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 100063074762796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241481) (lf 1044957718492545036) (lf 15638241481) (lf 15638241481))) (node (node (lf 5301985295) (lf 3490139) (lf 1062926485121433612) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 900799095143497744) (lf 9002920932959310135346) (lf 8781505959233624260750)) (node (lf 1071978770998051014) (lf 1008905279020466228) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16309182643) (lf 882810541465698342) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691175955) (lf 927848735286345744) (lf 801722100888141844) (lf 3691175955)) (node (lf 30239992635415) (lf 7379481339386699038744) (lf 9003056050843736145988) (lf 30239992635415)) (node (lf 1761481) (lf 1117002666804314176) (lf 1761481) (lf 1761481)) (node (lf 17249018041) (lf 1098983325056270396) (lf 17249018041) (lf 17249018041))) (node (node (lf 88521223348365) (lf 109964249595948) (lf 9003074038853966594068) (lf 88521223348365)) (node (lf 35738222026805) (lf 8043591149838238384156) (lf 35738222026805) (lf 35738222026805)) (node (lf 942147) (lf 122606687084582) (lf 942147) (lf 942147)) (node (lf 2056415) (lf 1062977068226936936) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13745036271623) (lf 3162419) (lf 1098981670956531720) (lf 13745036271623)) (node (lf 15570763942) (lf 113260637323342) (lf 945847187387596838) (lf 15570763942)) (node (lf 4899528713) (lf 927851479636181036) (lf 4899528713) (lf 4899528713)) (node (lf 15772246187) (lf 891794096455729172) (lf 15772246187) (lf 15772246187))) (node (node (lf 1204243) (lf 3309929) (lf 765688908641288204) (lf 1204243)) (node (lf 102816485367955) (lf 7379535378184181071888) (lf 7305793459875714990136) (lf 102816485367955)) (node (lf 925769) (lf 1008905280094470196) (lf 925769) (lf 925769)) (node (lf 16712114405) (lf 891817740988891178) (lf 16712114405) (lf 16712114405))) (node (node (lf 18143619751945) (lf 878304192119652376) (lf 6789167512429386874900) (lf 18143619751945)) (node (lf 9076653869361651826838) (lf 7379535382582227583000) (lf 1098993765584699474) (lf 9076653869361651826838)) (node (lf 1794139) (lf 138546787516480) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 1062957271447494724) (lf 16846315707) (lf 16846315707))) (node (node (lf 86441664369572614215221262) (lf 878304193596047406) (lf 1062942977795899428) (lf 86441664369572614215221262)) (node (lf 33538661785629) (lf 963856087936139292) (lf 33538661785629) (lf 33538661785629)) (node (lf 8929278100447367282850) (lf 105015708942344) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969217) (lf 891789696731021320) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 101158828146696) (lf 1106053)) (node (lf 2214797329) (lf 1135006073083625524) (lf 1062952873400696868) (lf 2214797329)) (node (lf 1564855) (lf 9150566931048665137180) (lf 1564855) (lf 1564855)) (node (lf 7449944167) (lf 134153237331976) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624254603) (lf 3408193) (lf 1062964968028782600) (lf 13624254603)) (node (lf 33538124898317) (lf 1117015863829921888) (lf 8560172049193664806954) (lf 33538124898317)) (node (lf 8634058124478159274122) (lf 1135043453861691436) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960527) (lf 105015977410596) (lf 7449960527) (lf 7449960527))) (node (node (lf 15944596496389) (lf 3219847) (lf 9002839847275296391180) (lf 15944596496389)) (node (lf 33538930286613) (lf 963849492611383312) (lf 882808887232200764) (lf 33538930286613)) (node (lf 8929206034056095482002) (lf 8265123229802647207990) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 122607492628530) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361547) (lf 878300893853155356) (lf 8707691946493453205524) (lf 10537361547)) (node (lf 16711622839) (lf 963853890657894424) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605853) (lf 1135017065582559304) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245757) (lf 111063492952138) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 872488965) (lf 3473695) (lf 882798990016725000) (lf 872488965)) (node (lf 352291) (lf 981891933633462330) (lf 1062964968028782628) (lf 352291)) (node (lf 1728707) (lf 900818886352863276) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 882782499154460684) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 702640716170477700) (lf 3293521) (lf 8707529812508821061644) (lf 702640716170477700)) (node (lf 11142328850567594852390) (lf 7895891089861657165840) (lf 9002839868166017318962) (lf 11142328850567594852390)) (node (lf 892941) (lf 6863008549512073887796) (lf 892941) (lf 892941)) (node (lf 7852679219) (lf 129755190755364) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516071190661) (lf 109964249595939) (lf 8707773006888699510796) (lf 99516071190661)) (node (lf 134702322573461) (lf 8264843990133075312664) (lf 7453376426261984362564) (lf 134702322573461)) (node (lf 12618104422856248672278) (lf 8043744288718243676218) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710125199416) (lf 882810542942093372) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 33537050976269) (lf 95662008287276) (lf 8707754996888236507156) (lf 33537050976269)) (node (lf 138001394393267) (lf 85769423519772) (lf 138001394393267) (lf 138001394393267)) (node (lf 12987084341976450695200) (lf 9150593984532266614870) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007711) (lf 1098993770618060882) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1543577607) (lf 3309867) (lf 882806686598234120) (lf 1543577607)) (node (lf 10847144907794593103878) (lf 1008916280780783688) (lf 8707691956389057855526) (lf 10847144907794593103878)) (node (lf 127008023109831) (lf 900822184887795756) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 1098983321835044876) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892722831) (lf 3408225) (lf 6936723446222775697420) (lf 13892722831)) (node (lf 32439284441139) (lf 1116971880478507024) (lf 1062947375842820146) (lf 32439284441139)) (node (lf 8781650092016033906830) (lf 7600959377255090946100) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867061) (lf 1004413778718703654) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10268893319) (lf 1008913528579162128) (lf 891794094777729044) (lf 10268893319)) (node (lf 101717107957927) (lf 7896017195049270280216) (lf 8707809067571555745862) (lf 101717107957927)) (node (lf 16711950551) (lf 1117005965339246656) (lf 16711950551) (lf 16711950551)) (node (lf 8389615731) (lf 909834889686761540) (lf 8389615731) (lf 8389615731))) (node (node (lf 6936696433977169445004) (lf 119859854393388) (lf 891803990382395428) (lf 6936696433977169445004)) (node (lf 33539064504365) (lf 819740898383806492) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990885) (lf 129755190755423) (lf 1990885) (lf 1990885)) (node (lf 1958111) (lf 1099005860212703327) (lf 1958111) (lf 1958111)))) (node (node (node (lf 40133852274697) (lf 3309875) (lf 107758314094600) (lf 40133852274697)) (node (lf 58827831894059) (lf 981902379597906006) (lf 9003074048749571244070) (lf 58827831894059)) (node (lf 57729259970569) (lf 1117002666804314156) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478765) (lf 81370034987028) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5570207763) (lf 3457393) (lf 6789203536828359393292) (lf 5570207763)) (node (lf 8929061901273753084066) (lf 963849490866372624) (lf 8707746009480191049784) (lf 8929061901273753084066)) (node (lf 925713) (lf 8264979114614571089974) (lf 925713) (lf 925713)) (node (lf 139104664461493) (lf 945849386612178986) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10330428900450345598996) (lf 927848735823216664) (lf 8707628896098669903892) (lf 10330428900450345598996)) (node (lf 31339772813337) (lf 1008889885857677336) (lf 1099005860212703324) (lf 31339772813337)) (node (lf 50033349713947) (lf 927851481917931592) (lf 50033349713947) (lf 50033349713947)) (node (lf 9298289549712696230074) (lf 1004413780866187334) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1564833) (lf 1008901984982138926) (lf 882803388063301668) (lf 1564833)) (node (lf 95509714830349899919687708) (lf 1116978477548437532) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 7047258181) (lf 108864469516296) (lf 7047258181) (lf 7047258181)) (node (lf 17249018081) (lf 1062926485121237000) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 111055640756232) (lf 1597573)) (node (lf 6509830161) (lf 900827140072210486) (lf 107758314094628) (lf 6509830161)) (node (lf 11806492703664705601592) (lf 9298167905236374257692) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449927719) (lf 666609717040283660) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624369291) (lf 3522881) (lf 1062977062656868360) (lf 13624369291)) (node (lf 59927477723173) (lf 136350381572208) (lf 8560181056392919564330) (lf 59927477723173)) (node (lf 614413) (lf 8043618181331607306286) (lf 614413) (lf 614413)) (node (lf 16040943791) (lf 108864469516324) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182836931263069331474) (lf 3441021) (lf 846753701934104588) (lf 10182836931263069331474)) (node (lf 64325255864341) (lf 1008885488885170192) (lf 8560181066288524214332) (lf 64325255864341)) (node (lf 16443400389) (lf 900822184887844922) (lf 16443400389) (lf 16443400389)) (node (lf 16577650871) (lf 1098983324385181746) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111123) (lf 89620667170844) (lf 846758099980615700) (lf 14698111123)) (node (lf 1116994424628740248) (lf 1008889886931681304) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 8389369885) (lf 8265123242996786741326) (lf 8389369885) (lf 8389369885)) (node (lf 141304224653501) (lf 1044957722653294666) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 1044928579017981960) (lf 1409392645)) (node (lf 1466531) (lf 1135014320964337722) (lf 1062977062656868388) (lf 1466531)) (node (lf 13490495621) (lf 98963563118636) (lf 13490495621) (lf 13490495621)) (node (lf 66528037642341) (lf 945860934504169484) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 85771370446980) (lf 3293523) (lf 801717702841630732) (lf 85771370446980)) (node (lf 11745452175) (lf 702640709660016656) (lf 8707709977384637136946) (lf 11745452175)) (node (lf 7315628045) (lf 819754095744565300) (lf 7315628045) (lf 7315628045)) (node (lf 16577896691) (lf 134155384815652) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312389) (lf 107212047745040) (lf 9002956940865608237068) (lf 10537312389)) (node (lf 134702859460757) (lf 819738698689380376) (lf 909834883042984004) (lf 134702859460757)) (node (lf 16577650887) (lf 9298167921729048674362) (lf 16577650887) (lf 16577650887)) (node (lf 16712130793) (lf 1004411581171810364) (lf 16712130793) (lf 16712130793))) (node (node (lf 85835946946058649289785356) (lf 100066497314860) (lf 9002920916466635718676) (lf 85835946946058649289785356)) (node (lf 138001260109995) (lf 7379481341585722294300) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 1008926170815397978) (lf 876645) (lf 876645)) (node (lf 115457138689183988937637950) (lf 127550328922204) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4765048839) (lf 3440941) (lf 1062950674377408520) (lf 4765048839)) (node (lf 15503581351) (lf 109964249923656) (lf 8560136018197622521894) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 1135009369000722476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040960235) (lf 860278798225293332) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892706439) (lf 3539297) (lf 747674510131773452) (lf 13892706439)) (node (lf 92484965266054652776169490) (lf 7379508356586416799760) (lf 9003074055346641010738) (lf 92484965266054652776169490)) (node (lf 647185) (lf 9150485879449511854132) (lf 647185) (lf 647185)) (node (lf 13724936101522781798452) (lf 122606687322150) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14429642899) (lf 1135014318145765392) (lf 1098959680723779604) (lf 14429642899)) (node (lf 135802102669463) (lf 819738699360550936) (lf 9003056051943247773766) (lf 135802102669463)) (node (lf 2040009) (lf 1008926169741606976) (lf 2040009) (lf 2040009)) (node (lf 8255332411) (lf 945863680263340100) (lf 8255332411) (lf 8255332411))) (node (node (lf 846763051944411276) (lf 13087146028) (lf 801734195516096548) (lf 846763051944411276)) (node (lf 68723570860077) (lf 837755296893321244) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990887) (lf 105013292728328) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 666609712007053320) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9740205143287027277830) (lf 3424567) (lf 909835981346619400) (lf 9740205143287027277830)) (node (lf 90068884532267569981440010) (lf 117660831318102) (lf 7231952432688632627242) (lf 90068884532267569981440010)) (node (lf 15638012103) (lf 1117005965339246636) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 1044940126843371540) (lf 8389500973) (lf 8389500973))) (node (node (lf 5570453523) (lf 3277173) (lf 801717705660317708) (lf 5570453523)) (node (lf 1482805) (lf 7600959357463881646096) (lf 909828285973217336) (lf 1482805)) (node (lf 7584096273) (lf 100063074844726) (lf 7584096273) (lf 7584096273)) (node (lf 2023543) (lf 1062954526829281322) (lf 2023543) (lf 2023543))) (node (node (lf 12416393367) (lf 1008895936929988632) (lf 7231925398996240449556) (lf 12416393367)) (node (lf 66524279136281) (lf 7600959361861928157208) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407855819) (lf 8265105225299742343240) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889558109) (lf 108858027245638) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1564827) (lf 1116999921649516590) (lf 1062947375842476068) (lf 1564827)) (node (lf 139100905971869) (lf 8043681221830785957916) (lf 139100905971869) (lf 139100905971869)) (node (lf 7315693605) (lf 122609103093768) (lf 7315693605) (lf 7315693605)) (node (lf 3195139) (lf 828743699054886920) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 129749620129800) (lf 1597575)) (node (lf 15100813469) (lf 107214598438966) (lf 108857825738788) (lf 15100813469)) (node (lf 1597507) (lf 810743593928343596) (lf 1597507) (lf 1597507)) (node (lf 16577798375) (lf 122604942032908) (lf 16577798375) (lf 16577798375))) (node (node (lf 1946263563) (lf 3260741) (lf 6124985642184786214924) (lf 1946263563)) (node (lf 11068532865973856059428) (lf 1135043456478969976) (lf 1044928579018391594) (lf 11068532865973856059428)) (node (lf 7315628107) (lf 8265042160611307880494) (lf 7315628107) (lf 7315628107)) (node (lf 1076488969238724782) (lf 122609103093796) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 86321931657363) (lf 3383707) (lf 7453367388276404027404) (lf 86321931657363)) (node (lf 64324987297813) (lf 702645107706527768) (lf 945859282015502396) (lf 64324987297813)) (node (lf 1613973) (lf 1116994970222854202) (lf 1613973) (lf 1613973)) (node (lf 66528440295481) (lf 1004411580903374904) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8043618171440365453450) (lf 981891931620196380) (lf 7305793440084505690132) (lf 8043618171440365453450)) (node (lf 32439015923739) (lf 1134990677303492632) (lf 32439015923739) (lf 32439015923739)) (node (lf 778331) (lf 9298167932724164952142) (lf 778331) (lf 778331)) (node (lf 1153060609606975676) (lf 1099000918181838922) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 4630683653) (lf 3326245) (lf 846774590507466760) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 13087146048) (lf 7231889380094826070054) (lf 10773348927598900822020)) (node (lf 47834058006599) (lf 900819985864507436) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196226605860028488) (lf 76972190040076) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 3154255887) (lf 3424599) (lf 891789696731217932) (lf 3154255887)) (node (lf 16040452239) (lf 8264843985735028801552) (lf 8707746006181656166450) (lf 16040452239)) (node (lf 5302181903) (lf 837768494254080052) (lf 5302181903) (lf 5302181903)) (node (lf 16577880275) (lf 860288695038050342) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 878304191582781456) (lf 8707908114877520871436) (lf 1237015)) (node (lf 1098981675319574676) (lf 1008889885857513496) (lf 1044942872669552708) (lf 1098981675319574676)) (node (lf 118211661586583) (lf 963880277192015936) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283577) (lf 105015977672764) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85837127663781805736230924) (lf 102259078152236) (lf 1062930883168403476) (lf 85837127663781805736230924)) (node (lf 9224227824150620029082) (lf 6715425576528734748700) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942183) (lf 1117015860944175200) (lf 942183) (lf 942183)) (node (lf 2105567) (lf 129757338239068) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11208417415) (lf 3408175) (lf 945859281344233480) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 963883583041880142) (lf 8707745999584586399782) (lf 8486322024707295297670)) (node (lf 4899528773) (lf 123151745286188) (lf 4899528773) (lf 4899528773)) (node (lf 16040943819) (lf 860288693830090772) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140957193) (lf 3309923) (lf 6789167508031340363788) (lf 1140957193)) (node (lf 92487031319406406267060242) (lf 819734301314039824) (lf 846777891189915704) (lf 92487031319406406267060242)) (node (lf 7584096335) (lf 9298086853637220974644) (lf 7584096335) (lf 7584096335)) (node (lf 16980549875) (lf 1098983323579875366) (lf 16980549875) (lf 16980549875))) (node (node (lf 7896026202252887867526) (lf 107212584615960) (lf 747678908178284564) (lf 7896026202252887867526)) (node (lf 135801968320663) (lf 8264961083723387158552) (lf 1062960569982353482) (lf 135801968320663)) (node (lf 15101141145) (lf 123152819290176) (lf 15101141145) (lf 15101141145)) (node (lf 16980599019) (lf 122608700588100) (lf 16980599019) (lf 16980599019))) (node (node (lf 778273) (lf 138549404860460) (lf 891806189405683748) (lf 778273)) (node (lf 68723839311925) (lf 837755300114546716) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925315) (lf 105014500835336) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 801717702841434120) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 5033271307) (lf 3440955) (lf 1062958370958917640) (lf 5033271307)) (node (lf 837765199679471754) (lf 1008926176385433690) (lf 7231970447087142141994) (lf 837765199679471754)) (node (lf 7181393995) (lf 1008926169741606956) (lf 7181393995) (lf 7181393995)) (node (lf 16913375466) (lf 1098983322371915796) (lf 16913375466) (lf 16913375466))) (node (node (lf 12013723795) (lf 3375481) (lf 6936804511016068513804) (lf 12013723795)) (node (lf 64325255864371) (lf 900799097828081680) (lf 1044936275599786040) (lf 64325255864371)) (node (lf 50033618214931) (lf 900819988549009462) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147447) (lf 860288695843356722) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416458905) (lf 1116982327987077144) (lf 8707664924895688933396) (lf 12416458905)) (node (lf 66524816023577) (lf 900803495874592792) (lf 66524816023577) (lf 66524816023577)) (node (lf 1126021967331868826) (lf 8265123239698251857992) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68726792364093) (lf 1062958376529264710) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564815) (lf 900827139937992756) (lf 891813885987192868) (lf 1564815)) (node (lf 138551150198940) (lf 9298059818845317169180) (lf 138551150198940) (lf 138551150198940)) (node (lf 15906709733) (lf 12818546696) (lf 15906709733) (lf 15906709733)) (node (lf 3293443) (lf 909808493555515400) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p37181 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8dc5b144c98b561322263c5ab098d13362d584cc86c7103c1b14367881e0d9a1b4c40f06d10f0e20683c2877b10341de43bb881a0eea12fc23304bd0a1611a828485db08dc17642f1846e0bc2287c42f0a1d116621584588a8716a42a14361881e0d821b2c40f06c90bd611b82f485df08dc17742f3846e0bca143c235050d116e215845a88af10ac22b44538856114a22ac42b08a9122e216848a891b10b424645838b4e160a2bfc5a70afd15f62d3857c8b03169c2c0538f885a4e3a2d9c5a50b65515e2159456a86308d4a1841d9846e07629e9c40f27a5207e482881ea8db00fc219546b8bae1bd2460c8d5118121de4828876a8d3016c10154678daa519621988a111f1518e0768d1ea8c306bc86d545f856e0244141545d903223e2a2dc62b0c461d2aa2cc19b276d515e031862d08b5515611b87630eba0bd2a29c0d501a200aa219c421086551462ce87e90b5d513e3b0879ea89b082c1e58185037520a644c8828a8830864a20544b84420602a24c7630779511e207815106c151164688903920a240a0dad445288e06cc0da8fd6a88f40040d78feaa88b3fe47f181b120c1510e15a8280a84b1eec3e1879a9a3f108401f8119284a10ca5f0cd1f17de2f841e48bb0a88316743f485af27ea2dcaa1fc42d0cce179a68fcd1f18c60f2c62a515f80864ed286bd15f21ae06bc92a43bf881a0efaa1ec1e903e60602428c88b10a150eea1b821b03e6074aa1cc2f5005609e40cc83c08c4f18ac31387d285b708c416d54378436060268fc3d507c2347aa1ac763077d203630980530c7a01d4358c8e70c33232c40643498c321ac41a485c904a2200c47043c1881a0f02a19c40d0ec60f02a18c66701320a12a17c7d70d9e1e12138c22f00fa09c2665c69b0d2e179a65cc22f00fa09d25aac46f0bde10ca5a5c4ad0952125c99b4b4996ae2d245a58cb106fe32e25a5c37306ee332a5a4cb5716aa2d241ba8b4aa85b08bc04382749143232c450542b81de00f418f93cd2853205c08c481991962062a13c6050f321bd2a12c8a31037222c40d44cb8b4a033c26554238d1a102c05f82b088371f6c202821907c6106aa10c7dd08314eae2f980332755507e2fb8651045e01f49ec8273109620d2a0ed4010fd61f4aa0dc42b0b5616a422d5419810e09ca433c90d10cd505e33a8671191150561109413819e03929a4d4130bf617dc9a45413a43617cc90e5411820e143a1a5c4090695503e404889ca7e710149f9540d8856017406c845aa817023c24454098326063c24454078b52055c015818d0405217648f885ca80b07bc0ff80e4a807233c412c915104950063af875d0bcd02e632f869e816b02d400880b8a7ff023c24553b18b5603649d853fd811e12329fdc7650a1615fa9fcc5ff27ef196c33e53f5912a234e46a88d2a7e7086420e53f1808603e401553ef8eb6062c1d353ed8b4e10343b687d2a7d7011c21d53e98dc61e7a0ecc6c7020e0bc20ebc1d703d207629f3c30b01da046a9f2c5f1047d4f8e11e93e180e6243e41b8809921e20229d5c22b06360a5c12048e5913610ca3fcc89d0ff223949d553df81b602ca9eec0db00e54f6e3bc86d6a7b308ac01c829904814f5e115831b051209029eac31b0ef61b5a3fec7fd11ee1b5a9e9c71702ba0d929e8c6c50eda0bca9e7c0ef02354f362fd831f04814f2e10681e70b5e20ac48f88cca793109c35680ef0a0d4f1e08d881790761cee47588168e631cc439d87d2a78b011421d53c3828a1bf49e0c171277f1cb49dec82111aa24229ddc40902861bfc1a6872d277321d448f88fea76f1d842bf53b5811a02ba9d9c7370e8a1f4a0bcc42d276505ce0b98179027905ce07c820302e604f29d9c6670132122a9d5c5bf0c79001e003800527554e9e04682b5050503ee09e802101f2038c05740f981f603e410153a38c2a4e9c31e8841a74621029d8c69d09954ebe2d5869d099d1e9614891e28f471e8c3dc87a4a75b01840155393846e0cbc9c953ab8d5e0b6a9d4c15107120602424c5ab0995200e40188489157211c452c8cb11551fd63fa88a4a74f001c0008615049d4e9645293a3921a238a8f0c6510c9e4782425c90d109522d63fe88b4a743184c22248a78ff22392436c7fd10d921a63fc88a69087210c4878868a73f243c421539da29a47f41989208a73705f409e486b921a2102426c86b11fa2132341c21d015a07420abc15702b600aa33fc6830b9a19fa9ccc15902aa00aa9cbc5a7019e032c015850d0afe15f4331848aa72b053c0a6802a99f31d840c9857e96e7101420d4b63864e03f41784b5796c62dcc1be837116ad2dce5b18cf906de2dca5b1c37b06da0de45b1539381fa1af4178539183d607cc0ea52f7a7224bac24e92f6a723128425992e8a71f063c0c9848ca71b07b40fa81d4a7174c0c18d9200a70f0d3c1cb423d845608f29c2c2330bae0bac12f5383a70a4e1c9c150f1a1e242ec184911ca70f4e1c90882fb25714e169c2831105f20c348fc53898f821ee40c883bea70f0bfc18a91eca7074e0c9c2d385060a0c6c8f55385a40e0c049575383a3f64a9c18492e4a703361c2768afea6ff139427484d116094df61bc837b13014dee27384eb09aa35b29bcc05b00be080a9bbd37726f200bc019909ca6f34ddc7f880391fad4dde0188037007a3f629bac2190831) (ReplayFast.packedGroup 6 0x13546ce555389d65546674954f9b7e134c6d04b09961236fc58d84e11b412c2658484f709c63672584cb1909be2c22aa6c69d01b21332a83c14b2a0d552e1e4826b293555263258266aa8f072407c554585ee54449c15543875254f45b95541843254fe13583c90eb6062ca3b83a92a7b21f4447553b811a54daa3cd479054554e66b08dbf190e32aca9a8d34aa6f197414155358d1a0f2413582a310a6216442e889305620774a3e55339b7e139c6c454d787ea535aa98c21928ed54be26984ed09ca2bdaa95d52b163213ac58d552d832250d2a95c4ed09de36faa94c36d15c9549e446841caa4b07d4a2f83c0aa3354640cb82ecaa470144128551983b2546417755218cca0a12a8fc111040e06eaa8ec7530f0d546e2c8859718295466362857eaa2f05541b05515831a04940e85513859e4fbaa88c0fd05d94fa62d793e90f09543e2878524aa1b14243e1857eaa1710bc216857ca84709aca1155098322074aa83c7050695541600d813caa071ee43de95018b0253fe0fa8848905320a40de491b830a1d5448d81bca9fb014430a93daa9f707d42c054f9a71a0392a7bc58728a152a6a54841ca9eb1654a2054f387c25392a78c81f29df224420e54ed8cce2122a75c62908b153a611294e78fda16caa72cb7329c706f4a70c827112952c6a5884328d831b0438c5407815a501aa5ec1852979537e0c6818f005552f61ec94bca9bb050c0b854db86b20bc2a6cc20306b20b1aa6bc191286553560c6812503a5534e3dd87c30f41534638787d2a99f1b043e954cd8d260ac2a65c63d2993229c41b54c78ed60f02a62c7610f41530e3f98835048153060c283cb037952361f2948ca97f0614a5ec755075152ee32e8280a9732dcc3c394b791ee223aa5ac129023e00aaa59c8dd19db22fc2984ce98fda510a66bcced296633a42a884e719ad52ce2758ceca96320fc45154af83f60602a56c75b08fa15d2a55c419295350e40b854a7a7320d9aa52c76d0b05528e2848582a94305441b2549f808602c2a4ec6710fb2165c0c3875308fa1e1ca40857492371e1c414c8291235526e0c5875b0751526625682a2a92f1b7c3cd549582a20d9aa49c28d2125524614183c2a91f05140b8548d8fba2dcaa45c01908b152260c98580a90f18b422c548583ea0392a41c1870b1e1d4c2ba548191162462a15c8ed10ba21eca1582b0a8ff06743b68580a8fb1f9c5b9429d84321fa45b9888f10aa0a74257829ea8f72dcc152947990b2224aa3bc7e916e5500ea0181bca8eb00641425473830a06f2a38c08f016d51be3b0858091e7225c4795467844a16caa21c21f0b6550e64108894a857078c1d454218a8a1162a0fc6930565506645a889ea7d323dc46753e791ee1e1a9f2c8a1105d4f8e22d847aa7b71ffc41753d783ce237a9eac5f928cd4f363ed85950b5d4f2e08386c705e54eee47b878aa74f08dca1c48e58bf223929cbc0c9272d03ee02180faa74316749e54349845a0d22406c46910194dd601993e296ab0ddc9dd49298be64f6a493c5fb27a9249601a8b54924708cca214921880a508248fc22b2855245614c941e92271954a0c490d88464e82482c03d279923f62fd93d691e308ac9f248d5807e4f9a465c7eb27d1231e11a93a685af08c416b4239845608e220ec40508390ac620582b084eb08bc13a4277845e09da139c22f04e5110e2118442888f108c223434d88120d32128c22d04a10936116824c849f08b4127424b845a092a159c40b05650ab620582ac874b101c1d242af88160aba11fc22b047d08ee115823a848308ac12042df84620b7a16ec23105b90b6611882d8913310149ba4419880a106220bc405082d105620284148a0b109c282444588461112280c4270a01140e21385028aeb167c2ba482b913220aa44bc899112d219644c886483cf23540f3482791aa209a445c8d5118d208646a8820801b222c006483f911620fa407c88b101d21c644588708fff232c3ff48c991962322457c8cb115d22de46588b680b323c402c48ef91e223ba430c8f110c12166478885890e7241443948bf920a22fa47bc9151225231648a88c490fb245443e4855922a215246dc91f11b5200648f88009177247c45d487b923e21ea43ac91f10e923ae47588f6910f23ac443487991d621e2408c8fd102120ce48688328fe724343f948b1921a22c23dbc9250f6d247649487b691c324843db48df924e1eda46ec9230f6d236e48e87b68b9323742e448d991b61722419c8d90b9120c647085c8905f237c2e441e79062079a416c82f03cd20ae41981e6900b20b40f348019056079a02cc80500b10036400800c8fff1ffc00647fb8ff600323fbc7f700191fce3f9800c8747101c1d143a7880e0e9a1d4c407075115ce2cf85728a571684295452f8b4214ba296c5a10a5914c62d085308a0f109c28345af8b3a16baa2fc23528bd51662d39458a8a30864a285449881a51229dbc5a7276d50fe11a943ea86b1034a1a53f38fd24fcaa16c655285950262169408a81710b4a0554118d8e50429fec42d27f94f662fb93d8a7a308dc9e853ef880e4fba9ffc42d27fd4fae21493eaa78b10a49e253fb8b4e4fea163c411058d133e2d584ce84ff08d413f4283846a0a0a140c235050110ee214843a8af7169c2bd448f885a123a244c42d0911121e216848696c7)) (q (ReplayFast.packedGroup 6 0xb2a7d4c03308d2014c21189251136228c3fa880f121a135c0394f99881a10447bac66701320a1a796c40f11462274407883f114e01d4478863d02c20bdc1be871b072e3cb277bd37f0a093bd6019830911e13a0e30984231f312d5641c8edf1d0617a430186090c0e104420785cb04be10342e68019050e173c00d82f52bc6012c5aa8ef71efe3e547ba848d093e3db25aaceab1f9a3f1c77a8f110a22147c14683091f522d5473b4ef7881a104414395e71d0e3bec7718ef7006657941848ef111e2566c49455e78c26108c11795e71d6a3abc74595e50a3e19444198e551d4a23d41858928abcf08bc2348613084600ccaf38f171fa21444328828d1f5e08f435a956eabcf08bc30984232bca579c18488f1106a3e663fa8833121a195432884b909163e62af3d5e5045e3c4c28f86511cba3c34419831f11ea24a2af2c6af0d5a144478555e39c1e38246f78e051bba378c6f286510846184c115828d0d5e0c24419883504755786a64863aabbf194441955dd801e10eaaedc03300623952aecc71b072e3bfaaebc835047d549e43a95269d073a0c41c55d58a0a574e45a88a8a99717c4a6588f0aba317ec184823eab9f0e9ca1655cd8b46031c0f34aa995520dd455555b781da0c1cadb55cb8bf63f32a97c835107a1fcc40c809f02354dfe45b883c9dab1ffc41e4e8383fe1f4476f84cd0f8207bc7418045086e50142d98ec7aa5e4dfc6b684d715f93a0e21d8e831daa3e5476355a78f9207dc28b857e9f2b1f240fb8f8b8a2215fa76ac51f1daa124c73582631f2a14447c58df501de09847908ed11d393b7e20784111db718b4031825e9dab39c475282631daa03bc0768fa32b8a3c3276acdff1f6a3b441308f249da300f418981692b6d3b1e2078411090e1224761c5d50032097a741c7d103fe103c20884cd0896113412f4e578cb64ff241cc8391cae3a0cad34ebb803202c2741c4a51da9213641f823e8887184c22148399daa3a0c01e883905ee3aec76f85fb047e3aec76f884d1d0617ec768803d10720bdc41e883b103223acae54ebb9d0600f441c82f70a3a3b1c2fe8ebb107a08fa75dce831da200f441c82f71032046c0d984b11d863b6c3cc8ebaab97046c36b87711d7557262358432ab7f0684adf55c787b2313275dc1a1081a06cc1ff8ec2909b1abc4268eba9da303bc0768ed12b8a3aea5aac6af007a090441a886701da0b6c41d88eb123e1b5c36a87d716a95716206840f2b87041c36382f4ab83196c33c55bf8ee20ffaadec60308f24f12426c40d081e1aac35682f5020e3b42001c003000a09d442682dcab7335941bb8cf690cb219448e55a3881a1044add4c4998c60dcc6245597881a1044a5d55958232517436a4ebf839a0fe26efc6bd05dd20e66ef8e829023204441c4ddfab2e3aec6ef83071cae0bec75f83091dbe3b66207817d1c431d0c1cb4ddfab46099476c85f11c423b1c02088f1107a2284219846f1bbd38867108ed92b46103c28f8e572b2a00f4478883d103204640b08557072d56b620683fa9c433b646ef803311e220f440c95ad0c0e4fac9e28e571c4256e476a55bb811a09faad6d5ad1bbd56e6aca803d0362046aadbc119102e23c2adac71b072d56ce2348613088f014c22355ad9db63b6423886a519a9568ead195ad1d8e0584288851d0a3e3b4476f8e5701de17ecad8c03d2b5f046440b823eab5b17f4020823f107a22846ef846d008255aaad5c62108b1568e75f840f1692568c3a08266ab53103cad2ccb3169a0dcc66155a39d7e3b7cad18e572b4a0104ad3c51f1d8d569675f8edf081e2d24acb8ebb0d5e17ec38d95a0ab47103c5a495971d761abc2fd871b007a5686ace823eab2f103420782ef05da544435e80e71cae3b7c18f803d0bf608fc41e883b103223ac08c959702c21c6c1cb8b491d7d567e120959d8daa566e475883aab331e641fd5597881a103c17786ab0d7a1b5476f5595881a103c07380ed05da3aeaac9c4070eaa236aac8c8751119533e36294ceab1f1d543c3558d807a08e2ac5c6092789562636f86ed1995561e37e81450a61561603a9583921e08fa9d6c20302024eb2ac0c6fd028a1f84109816f103a208445d89090a621cb4abfc43d0c6211eaabec19d0eda15fa9f4c7db27d155ee06480cb005555e60c28755074d55de38a836882971c140a5834caaeb16540de5573828a1bf429755718b2e246aab7c83f106155b616686cb067d55ae2fe843292370f6448d5563a73200ac1718364a7e3023411a93f0a82f558ca0b8c84aad313c426c8c02aacf137c5fd5403841a061c2c494030b5d55961bb81430dfe0d32ab1d4170cee3702ab0c15d0a85557e1098170aabb1bf43944101820a0404101555b8cea19c46474c118b22164c2c28c10aab319d45cf55538272073aaa8c19107e2073aa9fc21107be1f741bc8418aa731f743a9858b2971536e2068191040551de0c883c0a4f301bca6e4dbda70a536a656cce9195a54aa69cc253058d33b66768890995b33a410e9539152e2a646df8c8b2aa216ac06782c9195a555c6b2809d015a02ac10c94ed29ae34e413583c92a7e51dc6de888f0326215415184ab1de24a0c10183f7272a4e641cb8b4924f154e616484eb19d2321caa980cf2aae027405586752a72535ca76c2830d2a53b2aabc21d2825554e67495532aab) (q (ReplayFast.packedGroup 6 0x2284ae455ebab8a103420782f726ff0bbc35e85249e6b0b34206840f1e6a0bdca888ddf063e398a79ad5c51eaa109c716866d0c2a08b4206840f08223cd4176951105de039c0108e630d56177401e828711e23b9441a88b11066141c32886550ace3d9472b8f4e9e6b38b49bf88f1047600f473195a306563cd29bfcdeb107a1864336841100a200cc238937eabcf1034208865d2be1579614c823cabc720d441e88370fea186445395b588e2184c02995e6ab5b20fc11d4f8580a63e12acdc6130d4a566aad4c4110595566e232863aa8c7184c23480530d4a3ebe03986b10c753ea6716828b1dc93e1625d84449eff184c31d4839807a576c6eb466d9072098c3364f7b839a02da7b8ccf106ee351a7a2c7410c953b9e077840d081e571417a86bd1f5d3b7e03e807f1dca3e647a74ec3806a10cca0780729d171ff44544e8386ee0dfc61e4d1f881a103c20882811d8609fa5aac6191e5919b65aa866d0da31b442f885ef1d251b467b085fd1d5519b65aa88390cda1b447458d1f1ec2010476f8e831ef537be2ea86789a3f20e45aa8e8b0cda1b4468f8ee70842010411f883d1142249433686d11d16010411f883d11423b7c6f7846108653b9e5aa8f45106e229c41c8edf16aa3d243098ee72bfa18f27b6c5cb0baa19f2773cee71071347e41c8b551dbe57ec41c8b551d16347c33686d12bfe2d547b486f10cfd3d16788823e9e6b3b941448f2e9e2300cc6f54e97881a103c746c0fd05e93a2e7498eab1dbe3a5c6ee861300a61184210892511361fd4222889d114e228c40780352bc9347e33686d11a3e3a4c7888e8b0ab619b468f86d11d263c4474587430cda347c3688edf1d2e3a4c75584611d1a11ecad44e8b881e3a2c5a483971d193a2e3688edf1d2e3a4c75584612c0a3a2c0b094630a423952788cedf1d2e3aac23096051d16103c75a8f3519ae1c8c746839702c205f4a318e549a3f19b43688edf1a3e3dec7a4842100823c446f74d1f9a3e57e40208e83847e20f44508e8308653cd63e087cd04c21d2a796c05300e93c4611f883d11422492741c4631c0937a601e81692b09347e7b08deb0c26103c019846900a608fc41e88370c32229c03a863d02c21c6c5a483971e35227e2ee86f48da3103417b96050da23a4c7818f6d06023da4acc8f2e8da30bdcb028edf081e347c7558e971d1611846f48e8d1bba00d40298e831d6a1abc1828e8f2b5a1dc421988a3113e203c47580750da23b660b095b49d07347c17b96051d1637a47468ed91caa0c0c74787992b5937a617b840d05fe0be475a95991d1d347e17b8f711a3e0c047418f112b5a010476f8de89e23010476f87991bd33d1479a84610866566c6f44e8380823b7c7c28fcd0c26118470780531e5a10ca68fd6051dbe3c5cb018f111d06010468f823c9d071034acb8ee3051256647804d1f88c252c2336cd1f0cda0bdcb028f6d1d063aac1848f109d070bdcb028edf1ee23a5c7578e8b0d5e3a0a7b8c2f72c0a0c2418a82611dfd3db674983091e0519b668f8edf0cda3d247b08e930c2637ac2348033047e20dc453863d1dcf1c8c1308f1a8cdb347c76f866d0d5e57bc7b88e971efe3db476f8f7f093657cc6fa86511f323b9a7b8d5ef1ee23abc7d48e089ee357bc35795f91d073a0c6ee4f07abc6122a741c6130462108424d8e9d1f323a1c32895eb105d19b668f8edf0cda3dec75580412bee08fa336c4211dbe3a0c74b8f071efe08ac02095c51ee21ab411f8835107a20ec45088eb124a1b5cafa866d10653a0e230960b1d063abcaffc0411bc53a0eae284610c261084206840f082257e475086ad1d06097c2ea85d705ea008407e82871caa3a1c01f822f0ca24f942194e8388c21084206840f0822012c00c801b05ea37742ee8925050e226c743822f1d0557e602084611bc752c411f4d1f9dbe10342078de32bf257fcb058d1f00360bd435e8f692c03129c7e84d1fac120bdcb058edf081a103c208825f0bae0bd407e8d1f1ed23d2474996011cc60ca411d803d1e3620f430c8deb2c1b014c0b480749a3f1034207841104be175c17a80fd01ce0bdcb068eb51caa0ca468f8e8d02d23772b06c041296223c2b05d6071e0558266ef96052c0f129c7895605881a103c20882ef05da175c00d825e9bbf10342078f691bbe3c0ab01c40d081e3c1c6ef8f84ac0310342078f691d263d9478182970d7a0bbc1968f2eabff3b7cafdd5fb1e9257f62348deaabf73b7c230846f1bdd57e6206840f1ec23dec7558fcd1f8e3c4402086bd05de0bdc1968f45052e0904afbc83d1142117c2194de39bc63d84af7d5ef1f8d57c60468286abdf12c47da55e3897211126f1d5e32be237ac704849b1bea3e640208edf1bde378c23095eeabe7010421095f504621034418883f047a0a34af994311bc557d676f86131bdd57ce3e4840d0fa2103c20895f30baa19a412f801904fd57ce2068411051a0a046f155f19bba578e76f95e31e923a5c7bf8f6dabe2126c7b655f188de010476f8f991dce57be14695eda96208f2af1d5e31d263abc2588ea4abd700d423495e9914210caaf1c61308d2014c0198fa91eca578c41a883d106e1fd430c88a72bcf2434af2c07309c618eaaf1c40d11e208f417b83070602398c79783f905320734716559b806611a402984111146203c9bfc07301b6) (ReplayFast.packedGroup 6 0x20ec433881911d60b6c08c86d5068a058438d83971e31235607686af0bfa010446a823e9c5358942fe80411c4e38547158e251c9e03b412086af11ab20d441e883b10ce206447582dd11aa0f6436b42d790de32c46fc95e705ae0cf4b128eed107623ac41e88190bfa0104206840f2c420fe41fd81a10ee2046c08e80ed02c23c5c77f8b490e361b6216bc5fd0082103471482d705ee566478942d785ae39c479a84992c5239aa16bc0411dda20f440c95a3081a0b5c78581a11caa0fe2785c11b01de144c7854eed8bfa38de020823e85af03b4020866d106a20f443388b11032046c621834505ae0b6a621c5131e463c94421c58d2b990b5e35a80ed0cda210c16b87c903ee103c289857f1f463bb42c6826b188538a63368e271c2a38a40768307068a08fc41a886705b61ad42898e36abcf32c44378df92bce5814b1296212c0212947865601ac0a58acb00562d8832581eb0c8728ac0312947e055e79e6a579cb1296072c0258ae0769632ac4b58ac72e831f1e2d579eaf38f13ac4a39e41838f12ac4b3cd41839624abcf17f4020823f107a206479a95e701da581aaf3c333081a103c08d811903420584b1d486f996237e4336840d081e3c0c7168e63007a0c1c076886f068a3c6caf395a31dca58dcb1c8f65051a090441e8819023604640d081612c5a3da4199963b87fa1b8c1cb562d807a37e478180ed060e38b4ad18ee5051a0904357962cac7303b418396051ed258ce3579632ac0b1034b025637881a17ec2fb8f691eca58161999598abcf3c0c7318307007a3cbcb02823f0bee3d94af38ee505125632b02cf2f1e06398c0768307007a5812437c03d060e03b4b1a8f690a263d547ad86b505b621bc4368819116e20ec08d95cd047e06cc2b485f71e5e3d3cb148f64ac6b17ec357823f05b63a1e433883490873a1c41a823f0b7216d416d884304993a1e43588671d0d58ce01e85fb2c5a08fab18d48d10022232b17c3331c41539610594e4ac5b103441e883b103223ac08d95bf0dad57be2fe95eeac570c241838e7eac531e64b0f55cd81ee5732b13c5fd008208f2b12c4b11e19573635a850691bf573446f4e3d836638f2724c66d045a10342088247048a20c43f9864d00f60a1a712c289052e3894acb8e489dc70a24ad18ee2ac47002c16e5621894a39c2b0fc6052b8158761e68c2cac371d243255619912e242a438c2dd10e220c2b0bc211083958563f187292c23242c44b841cac131f8c20e537f87ca315a658d37f1d252efe206840f195e32c41e58bbeab8b15a4283537f894a3a92750c80311453a1e12685bf05b5395637883fe9bf310342078df91d0e3a4c70d937f1caa3ad419786bd065a0bd400980211d4202bc33680db2c123772750c1ef03ee074a72acdf92b8a3a843568e1b26fe0bdc74996111d2e3954206840f05ea004c0738021007e5864b0b8eaf1cae159c28388b910365852b0bcdf92b8a3a843568e1b26fe0bdc74996111d2e3954206840f05ea004c07380212c2e24a4752561989223a72b0bc03f11f22064b0ac11b034202dab09c7f3102558462538eaf2c1717742e7867ca6ff5714206840f2a224dfa773c86b049d3a1e6fc8e870bf23a4a743cdf92b8a10342078e931d6a1af417a82ef065e039c7508e55007e17d42dc85bb0cda08b4206840f0d7a0bbc17b832d1d1e386c75795e71d0e3b9c40988b10a0e159c72b8e9d010e1fcc0288ddc9dcf046c0d98ea49bf30b346fc85fd0bf617dc7168ddf1ed23d9417b832d065e579c7978e631dca00f477382892b1a581641e8819023606cc7ad4df99bf256a2b01c013004202caafdc019016557ae0d080b4a727099472f4f35894e39e26fcd5eb2726582c79a95eb272657ecb02866d0082036c189823f107a1864b0188191bf13b9e0738ee69bf30c4c02095c5081a103c6fc8e0f01de1af408d82f50342583e0098021016d581636595c50a4957ee336804101b60c4c11f883d0c32580c6e84f35abd64e4c79a80db00825714b05960f2bf60c7c11f883d114210ccb02846d1bf1581618f823f106a22c407796050d5a168428255fbabf6036c33696091c1d583e33696091bcd581618f9604ac17036c3368dd72c1301442368ec2abf7103420786bd06520bbaaf5d3931e6a0b347b08e632bf657aab02c23f0d5a03bc213866d045a100c41a883d107622c440c88eb0a0a141c9e781190daa1b5c37e81450ea6163c0c382070fae1cb49e1890900a2222c0f387f3010615d2b01c05102d201c2afdc2f72be30c7c6ef55eb807a19b46f5826500a208fc78d883d02d237a430c84e900e14e4e79a95c5081a103c9c98e972a221aac2ee82f7064e0cacaf58e2d1eaa3da478d8f2f2be2109c7728289047620d441e883b0c3223ac6f580332b5219b4028886b081a103c06d80712bf6580c1b9837f18760f3436956038cda08b4206840f187a3134afec24704de20caafdc66d0822092c1b98c24abd7103c206951105ee0104af595f9909a23eaafbc5cf2beb177434055f1881a1044af855eb881e1034a8882f71d2e1aac9c995eb008208fc41e88a108661b542368e0eabd7103c206951105ee010411f883d11421c6c74b85cf0bae10cc22e846d0c963812ae4c05100e93cd6206840f1e6a0104af5951105ee5722af9c7230da957ae79a95eb2bdf0104ae4c8f1107a)))) (q (q (ReplayFast.packedGroup 6 0x5c440e887510f622ec40088db029652fc29882a90c2e092602b824e813f052400685fb00b21ab421c8047005a004404f865104920a6433e900484930924120409f8022011c02c809f029200342fd86ad005a08f4124c8351162141c2b3848d1ffe15a48004149801a17ec02c8047005a004407b80ef1fea027c2e2804701de05248028047096e40020a4c0ef008e003402c8149062a3fdc18d8ff905ee1fd400880f71fea376c6eb8009086e10e400984fb04921e5c80084a11ffe1234abe82f30bae533c220961b2005110624584b909823ff4232890c849310e434041498d5a17ec0168011008e03bc07b8ff5013e090441d88eb087217ec36b87710d0240143bc9000813f0a541458ff91e463fca02cc00d008e016404f80ef1ffe1284800409f801a01642ee86ad086e011c0168013001e027c7f88fff045617ec03f8249106a052417b865106360bcc7fc83ab1fe60a2c11e42498baa193421388b110661fcc282852708823e120a4d3d904824014145865d1fe5027e00685b9049217ec18f809f02921934356802d084e22e441885050d221104a97823e8d2310dc00785d50a4e116402c9077094241ea2dcc02d049217ec18f884c849301641244149845608bc80f865d2015027e02c809f0456092204fc5f30c9a1ab42138149013e20ca0a4c059106a0524124d0170942406a0a4c2991209027e01680590baa1ab421b800f084e22c4282852708b2027c0a487f2813f01fc80b831f013e3f020a4c441094641da02cc65b109e0524166800f002600b402384370b72199c32d864d0d5a109c11585fb00b222dc07780f5106a20ec6ec8dd5200a3fcc425883311d60a64493891519721b5c36a86910eaa1f5c37d88e110fa0e9a0a4c04710a2016407b80ef1fe901662fd800f002600b402384370b721ab432d8667116e20ec47586d50dae1f5c115864d084e20d441988b10baa141c282859f0a4e1d4c22c8e0d096e40d4381822b00fa24543f9840b0d2205240628249088201643db4e0da07241fc03e84410fe522de9ec824111070a2c81c48518cb6213e80f84b7203516e62dc86518ca20c241858ff08ca33fd418f900c8b730bdc333865b0bba1754356842705e60bc41cc85b91fe2407c80580ef062e08bc03e8651201e213c1a788b70ffe402428280570a4e116480a45b98cce196c18f85fb200a3fcc14c865110961712006c02d2042003484d82990bee16e42e2c835047916e60168047200e03bc810800d213617dc77890672c5242240098011109622c42dc82f7060e412c2e2848d0ace141c35595d88b8b177433382f320760e6432845b9805a011c80380ef2042003484d96211f810036b149089204208ac023900701de38347088439005a005400980110852109c27d865b091a159c006884b1162141cae685030b8a16e4355904b1de2179c8338f352bde40ec03e8cb904e61fcc1cc80c52c020524179909905ee3bdc41e8819023606a40d181e711065892006c0112c52422432d848d0ace40841158047200e03bc21b8439005a004c21384fb106a58ac17b830706320c4c825906720b257bc79a8ef7047a40ec84c85b70b7201f428388b910a2003465c960107320bb41c7864aac57204cb10811aac53128484a56258d661ad41d3562183624252b00c6230c4240a402b9080abb30bcc1cc83ab2bb157be14c828b213640ec32e8f22abcf188422b55d98ca240ea778c2951de156662ee8284a7270eaca184fc1a78e4f627c2c4591ff93cee18d829504813cd632e957d05093c8e1d582849e330c740d793ce9e271d842bd4f0d8cba1a02785c65d0cf93bfe15a95369def17c411e4ef1863206bc9e382409dc7196c2454e87863e08ac35680ef03624f3c409873b116220ec28389050ace15a41459087207239de333848c993b0d3c64e417f82fe05dc1014e618c2a01441274e5d8d5a03dc77b8ef49cb7184c23480530889395630984691f09392628395d3121919463288293197138f630a95229c57200c4184e298c2611a431e4e2788e23896352863a9c2b4e7c3fb4c9d864a0bc2621c7172ac12efe020824091ab00e40198fe490df03dc18082dd1d0e0902421ce87047d1b669cf883685af32c46fc886f008217f416b86d91086389c70a8e2b1c4a0c1c0768241107a206471e811a90872efc4218301060e3982421cbbf0bfa010446a8e61047e03b441a883d1162206408d85131e76210c79f48d5977e17f4020866d081e08fc41a883d1162206464e88d5068a38a4076811b023205847108c429c5301042fe823f106a212c7144c9d808217f411f883d103220d4425883f177e3274714d5a31cb60a241cd942d1cd61f240fb85130afe395c79a4c9d8de2219c210841101da046c0d985131f461ad416e82db07360f641e58ef11c9232725dfc5fd008239747808319047e20f440c8e771e1523560f781f7177d1b662fe804103de07dc19f96251c5223547808ee31e2e08fc41e883b103223ac36c8bbf83a62efa36cce551e02397436c8e7783663c3236ccf011cba07bc0fb811d0db2074c5e146d982c2103c1e686d89cab103461546d986e6576436c48d58bfa010446a8e7f1e8e03b411f883d1032046c0d98fc091ab19b4206840f11aa3984ad18e5b2bde0e6c73b8caf068a4e4a46ac6af0bfa0104336840f01da235411f8835107a) (q (ReplayFast.packedGroup 6 0x171c09e81cd0c2f1e7c33f45c78b4e395c7cf8ddb1f66109c2f8822b02c2384c019805100ea201c435824f1c7a0a9c1a18b632a761aaca668efc8903169c72b8f9f1bb63ecc21380431c6617c4115832701fa1f1c0fc8243069e09347c48b632a223bf41e086ab0caa0734419813d1c26201c0b080331e5907c613081f0849b0d3c5b185dd118d07c6438817d03e10806435880683e321c4193820110e2120473681f104991206438849d0901093607e87c70f7e07e4021813d039a0f043cf95f705e507c643880fd03e207e432e953b05020a0c1d580112c0108061508871064e03f46ed8e6d093a1f3c3e382010f7e169c16382691e6a09347118ed31d9e010c09e81cd1dae1e7c762856906361df4672424d854e0a844388e6d0cd61274719824d0903185c28f8e30849b0c9c07e8ddb06d61f1c3df8043027a07343cf84810b8e1aac3568b630686147c1268f5910d6010447244818be21204401842510423d0c79e85690a3e3ccc02088e510d622c412780090a0d208618d877d0a3e57fc7af48039f261df479c448189023ce428f831b1ea61b5c0209464890308ac2d285a90b4e120418d8f431e7a15a46418dab1b762e5441082a2890310942d385ab0dae339466f88f5090220ca150c8711bb60dac736866b093a38cc3e387bf0b4a16a42d38e1f1d6e3a8c72b8e9f1d12200c134865d011a0a141d58e9102fa3aa43cf85690efa320c6d58dbb172a0a84410c145042605bc410885a9d1316a42d594be9007169c72b8e9f1d12195411785ed1bb63a8c356842700860c9c07e8831100658949cdc1cd2735589619380fd0f8e07e41e0951105e60d0c1a785d71d0a0944025805728363a6ab10c08d0505586e32e88c6ab0b203c4564e7d80660144ac24e6d8a4221c270cc607278921c62d3849d1c3239b473e8e5710e139b624e8e190b4e16ac24a8e6c891f169c2d5808f091d577e2d385ab281539b6a058e6c9c4b229c71255d98c9e20caae7c22f0bd6577a7d6c08d016d3e161bc8eb382de50e420c48719cea124c73645c581ee1ad4438449d893a1c0c75985c5096e39d2759ceb30b893e0e77494571d713ace28f84b5096e3d7a2e2c5c51d653be635686d48b8b127471995cf1df212bc73e8f150b8a3e147d64f158b5216ac30a86131f0517162d385ab045617c479a95d90b8a3c5432684868b8b3cd4aec80390be217127eac02102793c56213884b106632e435a86ad07323c547dc8fd4a6eb01449ba560183aa04f277cc49d2b9e3cd477c84b71de557be1658261058d576614c828b1df1573e381849cab9b03f409e55698976391a7c1cf8328ae3b72ab3c331080154be32e8284a99b195441954bf8c2a184ca5cce8528ae3a6aa43c2190fd210749fa9450a07716a42d595dd08a939a641288cf0b5d127624e903a9cb316a42d586150c263964a2b8e68a8bb2ff42c48d88893b147c24e84b328b952162d485ab0c2a184c76794571edd51762508f529ff316a42d586150c263d3676594571e991fee2128ff901ee1fea7c4c5a90b563b84a2b8f88a7b303f4179449d9f26147c24e8f5ea0cf16a42d586150c263b5ca2b8f78a08b1e647a1503b9cea12847364ff98ad257327dcc6bd01fa0cbc1794bbf8bfa2efa7cbc72512062372723c0570c36111248cc6ad12324f3a719cf971c66391a7cbc5a70b56502c7cb84931f711fee45a87fa9fe711ec2b24fcb917e20127e0c71b0ac937be2e58dee9c6738cc24b8f969f0b16a42d385ab0912121c01085dd0a1d38ce2d385ab1c66502c7234f358b4e16ac04c8667091d3a1e35e82f29c6738cc3818fca9c6712dc7dc4e0d89d62e1a6fec3ab07f5376e2d485a7109937661d583f89bab0da41cb49278de21e7a48cd45d0dad245e1b2836705ca245612d85e691f3031ca6648b7909a1492428c4d31b29213e3f38416909b10bca0847b7863e08fa3c3ce3328ae388a30bc7030c2e3902381c5a70b561a4632d84868c2f12642598e348b731bf40a287e306fe1074448881f117e240c0b884418a6211a439644398eda06741e040078bf223d447c88671142001c21941a98fba1d4ca5c414b80c6521a0a4c3f32869027eab4956717e501661c6836680ab07a4a42400d801a12b480d400d80b20034356802d045617ec0a4809f063e3bc40a582cd035201541458905106a20f441d884b116220644758507279e1b5c36a81a303621f5c3a9878712322444445887b2b9e15d20d4c31f0d5a00b400893d91f8220d40d888b10a0e159c24684a3210501560168149001a17ec04f8ef1063e08ac35684270872241448f8835107a20ec458881911d6141c28293cf0dae1b542cf81450352068c0d887d70ea61bf43c38917123222fc44585310aea01fc3ff80551bfa079a21cc14b005a052400685fb013e3bc418f80590d5a10e40228047002216e42208819279e40d414283ab036911062fd883d11f21b5c3b88681116e3c8c832414b805a052400685fb013e0c7c02c86ad087200440a58299051611042dcc299063e17ec35681b11d0e046c34088190ee223e436b44b987320a12220d045206a0a141cc82dd10ce23d436b87710d02424a0a5c02d0bf63bc418f822b0d5a241448f8835107a20ec43588671162206447585070a0a4f3c36b86d50b3e05140d481a303621d4c3eb86fd208a0b7416d840706ee) (ReplayFast.packedGroup 6 0x1f143cd48218416530240dc37506e62e62401c7e12ab91ede230946c8f0f1c0c2578fbe8d4703bcae2463f86520bc231ac4df18cd183e07795b08b8f1af437a45c1807a4f1c11f456faaba15b645d88fe8a330c4c11f44b98c0a509c3cc95f4891f1f84a014481856a09fa150c021002602ba08ac0312c19000e001811483e30c7464141158b5216aca5c40038c6215b443880030a2a200a001c6310ada12740f888710a3200cc2f8822b017a109c31a8f890d5a000c76682a1106620d411f8ef5063604542e085d709010a86326848f09723dba001c6351f121ab4213856d0c6221c424e81f1008617c41158519017a1f1c3df85a90b4e16aca2b860f1cae3b3c00188330c9a195475c808d050a0a8441e88a1124a15bc3038681016e0fd43cf42a18a3200cc2f8823f1dea0c6c2e083ab0b8d000e318849d03e2146401985f1106a226c11f8925062a15bc15086070006117481d460f8c6a3e2435684270c6215b424e81f10be208ac05e8edd0c7e20cc471860e8c7f1934327848f1d9d18d62b687868c1f14642f880bd1c4e3b722b7c5a90b563d322b6c56f0a32183c768856d04c20a822b7c0ef01da15bc40186c70b8115b6766842b0a3200cc2f8823f106e229c41d88eb107a22842d285a91da256bc15081610c6a11742b2871b0e863e242b686d48c6b02f42d285a9086618f4765871b0c2311cc2b2460f8a320bdc18f831906260c1c7c482a10b821af43a18ddb1006109c2e3942704c23b74307883d1142249428e8eca8c1f3b3428c80330be23bdcaf2828d03e23ae404683ab050a0bcc2ea801b2835171e2d485ab1061170e2f883131da200246f445b5abc208fa2b8c03d1de115be2d485a701ce03bc28788028adb16a42d386ad0d5e200ca0885c0897319544638ee8873b00f43db411586120c542e082a1069e2d8a086c867046220cc16e864d097102f630a86130a32171c17b86130c2a18343188cdf0ada3e2405e849d10e207c4744817d00860c2418d85c101fa04f40e6839d1e6d02f630986150ada3e2431a8ff908de00d42e38b950c2216d42df859b061610cc44d88a31162206c40785c11bb6200c05e80ef0a0a045428381871b8d02f630a86130ada3e242e3830b0b82376c40186351ff211bc01a85b50866226c45885bf021a141c0b386130c2a18d47fc856d1f12171c08680bd172a058c2cd86110b7e11bc01a85b50866226c458830b0b82376c40185050a62230c41588bf113a229c307856f0ae2521446e87030e423c54351863e8b8316a42d58820817b11bc01a85b50866226c2e085c3009a1fcc05e8ec28adb184c30a86351ff211bc01a8b950c2216d42df85c10b8616a42cd85ab0a423964289843320ce200c44d80ef1162141428385690ada521479a8dcb02ce058c29888c3105601343f980811f05372e30a86130a26200c83385bf0a42396407786351ff211bc01a85b50866226c45885070ada1414451880f10362e54308859b022a371e03c80750412013c0268fcb0a61337e30986150c620a8466f8f891cda184c30a82a119be3e2431a8ff908de00d42da85bf02d2144c21990671006226c45180ef1162206c283858d0229337e2e383151d1118d63188cdf0c26185431a851d1f1118d62e3831f1d11171e30986150c62171c7fc85190c6a337e28f88708c6b184c30a86351f12171c7fc8b950c22183c2da85bf0b3600c4744823f106a20f441d88b1103223ac66f85111005337e07785050232141c36a86d7028a1c843a994b2990706cc3be89188c6b171c28e8ff88b8f18d401f85b508d610cc451883f0b8d2e562d485ab1b96515c6e346358c2618542da863110e23a2429080411f12378c2da85bf0c6a568247ec6e308012396404881490b700f408c48319e6e515c76248219e12515c75e48038b5216ac76994571ee51e1e3188e6c8b8f08fc74445198b5216ac6f994571bc1120643880fd093a07c417b831505420e741308ecc873b010c2d485ab28ae114c76281cd0ab204f2150c5a90b563c7ca2b8ec08007169c72b8871000603d4736839d0cba023414182c905410e767198f89073a38cc7c485ed1d0a3b3c75e8eb9045610943578655106220fc77a8de0873b17b42d485ab28ae3a6c7b78f091dd208ac21286af0caa20c441f8ef51be5000e07a8e6d10e2127471985a70c1a170c2e085b50c2a184c7448f8903e2395ca4280031d9a3af4a0d804b003237840198ef5106a20f430c88a100e6036c1508eb9010e1fcc07b8ed30a3210cc7fc42a180861f1c0fc865d050a4ed40e683be800738cc2d485ab28ae586c3098f090612169c72b94850b7e16f43e381f907863ba4043824d1e6e0e6c14482750006212c41a88fc849b0cc475f41f18b5216ac3c340f5893a38cc2d485ab03e2185430987871c6607c430a8e6d0c263e24308860f0b7e170430685bd054221c419380fd0b4e010c72b9485049a4e6c2f8822b064e376c3e381f90b360f04a88834f1b8e3b4c7668eb91d8a506c04382890636012c6f0823b006620d441e883b0ffe212c30c88eb01e603d4a16827300ea01cc1ce80bf041e20ac48e87210da909360218e330c2a184c7c4860d0be21974126808d1d9a0a14a0d83ab00963b146f0831b006608fc41e861927be01ca0f8ce33054221c419380fd1cda12743e387bf03e2394c02184811dc2))) (q (ReplayFast.packedGroup 6 0x209c0dd56c386f2335a5d2cba517420f2c6154ba587ba0f1c5d256c18dea4e0a437c3bd10de0efab06c19905052016b068804ad775aec1b456bf86fe54fc3679606ad5b1f5c10696acad7b177c34f56bb83e60f0ab5cc04302795ade32b867aad6b06441f882e1077d5ace3788830ad6308cc11b8362ad5f1984b1056ad87d65ab20ddc1bb02dd5ab62ca86cf2d2216ba462c8c511c15aae30e864aad53195c33e56a780664f847704b958d322e52b52c2e9077d5a8e5d783e519195a8600b8025016d5a7e1b98c4aad3b0de4759569b87d62e9a285c50b1d793ace1088eb2ad330e1c1299698939718e43d449bb885e10ac4e58c4313753ace08883dd1d655a661728362ad2f1ef43e583930dba1d2ab4acc5906e630fa624ce8318911b1e11b842f0d8e179a9a5c95b12be179a4eec9d913ba179a4e9c9d113a6179a997c2e506c91ea61ba8fca8e5f488423192188e571cbc3d4872aa0ef41dc9a5846f265d5a4e1068ab8ad232344467890311ee1ca43d6942ead1f02441415473814e51cab46c8cf014e2094a3943a58eaa0e92b45c3e306fe2482b3bc90311ee1b3cb3b5681ad021592b44d68906fe0dec59a568996760df4616568781de1702b42c5110a855a0e1f28bacad031424621541187265042b3fc3ab050159f60518ba8acf70b849e9567582ba0da28f8ce1f1c4611a43284e1f9c3e47c4b3a9238ab6f014cad99585ab0a01ca328c6512b6d59e68e2846b234d59de3c187ad0e5159d6185831f23e959ce1bf83731a2959c610e8dc6acdf16541f28898acdb0e1c1a05665828a5992b35c2e1029159a60f98368accf050c1a547f780e620243fb5473841a0f54a395665887e1bf4298490191ee24028f8ce1f22a5388e71191f0acc7515c23d551d924252dca8e558388de11a49094071ab0601c28bcc05322f23dfab30c0f902bd5276a4e8cd0acbf136c6a5565d8dfe0ddc396565b886a5966379860aaca7033cb2953bba776223ab2bc4db09e231cab2ac37906e630a2b29c08b011e371ca6084c8a6071dfc3bd9302aca311c4942564f8a121592b26c5150a85592e0198ee108d2014c9f053bd82e24ef4394564991c621ac12456478492591636c823eac8705741b3564189e22b2ab1fc46d212d3b9e7738834ac7b00cc01c8feeac77118c94b5639a12e4d142319354ac6f0fd43d042498c360922a5fc103297d58d6105963387ca2482b15c8c5111d58a68028307209158960c388292a3919463289007060e412ab09c3ab067906ee0f081baac1b21dc1a5560199ba2b742708ce6abeb2b7c1b88ad4abe72dc41be8d649ab32fb42478d58abcb0fc405b55e1a60a415c23792eea9570844a555225861645128f8d225229e0c2c8f855c59abe134c6a653bf833a0f0a258c4b12452486c24c92329e2b1bfc9df8f149083185473088410c7556de3289020a84f1f8c1089426ab5f2c1c2698b16ab4335342708d5eab370844abcc4192aeb586439655619992226467354f9828a050c68654f38d9e5572a66d0812132118483a54c180c214e422c54bf875a0bcaa5cc81f10ee240c1a5816f06161ca2a59c7d70d9e1ca2a56c6ff02864f5a75dc00f1d7547fe8fe91ff201d41f6021907ca91b022c0e280b6a90b40842319224a8db014c761546586564f4aa16cc6f06fe3162a13d5652b2210628ffc46323fd506e1ba8b36a8231ef43e586e90c8a1d2a9fac03120254f1e1d88284a76b19c461c539b82de07840db539781fa0bc293cc0f902794856234846f26652266a2893f5113145e63588072a0fb073409e8021015d419e080850ea07704cc1a04ff984a60d9a02cc25300b13f2e37f872c896312c490b849f242912c624d84b1244d3ece7d983df078e315a7d9cc4d07a631927c4c08d01653e0eb09811a9ee703fc1784f59878251dc0cc80b69e9b00d42378f3d80a23984100c20100e53ce635780ed05b921be04a82828ff707d49cb45c5884e1712118c2310ff51ad635a886e9e6f197c2464f338bda57ca713c5eb1c4d3cb618496349e3f00f4adb4de9862637a26dec05f1b793c6610695749e2b083c93c4e9b8c3a3a6a6f9c46d1be537860818de092e708344b94f098072579228cc03d0a311ede2f787b69dfb00dc78c4ef18bd6566a774c18b29593a160ac8e8499071c5c6414ee180663bda02cc15100b1235602088d49dbb0f64abc492584165232210c4211249244e1178912920b08ac48248998fd2226267cc5a719f13b4e11b82351da30fec767c40103220f0a766c04528e13b2e10e94f89d8b187430f87d29d83180c9e2434b8dfe0d2a75ec1930afd3ae6189831720413ade2ec85d10c953a8e751847108ca41e2751d34d08ce423274fc1f303d6074274dc6570bfe179a748c05d04053a2627284e909ce2c5a742c25906cd39b66a584dd1a85396610e80cb0405384e7098e591be611948384e599cb2384e2368e129cb337cc8344e5388ce4882718c0ed0b81093e30a824e9c47388c18483072361388e8bc831f2589387e70f92d5063e45f270fc309060e4712709c47108ce4cc26f9c46b08be41f26f0c1f903ee372ea6782f29b8f16ac067820299bf08440b74c838a2655824b9c5890b5d25c64b889730bcd2a8e105821504222a8a5cac6950bcd228e2d981e903da16043e28848913b08343f494f29137023414248318f7a) (q (ReplayFast.packedGroup 6 0x19f42ff86070dde50445dd83c507e62dcc44a888d11a621ec590836b06fe0dd45968bb7164d325e1b281eb01c92ede1e2856527a60b3419585250a6614247098c9712e62dea590d7330fc62eec1e28b73111a21ec1f986ef28220b245908387078a15949e982cd0656149429985091c262edc6228593192f349c9f78d7e988b4bac5e9c4a922112c8616486ef2e662eec1f98bd30fc60f145b9888d10f6224448194112de62c8462283310f96504c13381eb2dc2018cb264c458a4a159429985091c26164c6228bdb9a4e35fcaa58c9e97a71f8c1e28b73111a21ec448881f28225bcc3e58b2d17a6042c1988cdf027e1594133964d08a25b825e9c5250aca14cc2848e13176f2fdc5ec8bb72a962ea25ddc6ef2e792cb65958b2d165d2c8644a882711a6224448187e319de16bc62280a717a51f3e05382a28a6b1f8cb9c97330cae19f42ff86070dde0b24b79866b0fa21f1434287cb013a038c3e7836b06fe099c121853508f610f4224844d2dc25b6cb9d83c516e6224444a888d111e22fc469882710ba21ec42a8bbb0216010c28a948d0afe2c8229ac6570cfa17fc3e7836b06ea0dfc071973905925bcc30386ef2822172c3e58b272db614d4b9d4b2d89e22cc2593cb5916be13c45b047cf81c6195c164809d0fc65ce4b99867d2de617fc30386ef2822173c2e5866b0fa21f1434287cb083a224444a888d111e207c45f88d3104e217443d88552e7a0f141f987cf070e099c121937d08f610f42248bbb02160cac021851506ca52342bf813f02de2c8659081b703c606140c382b3192d2c865968b27163e552c5904bbb8fc60cf4292835909f6371c295818329f25cfc2c98bab177651a45ed537d8b9614d62b294650a691f3e1e287e32e6610744478855112a209c4698891117e038c04e80cf05921f443e287cf26fa14d423d843d0892130429284fb0202143c2c081832e7e2ef4295859329f114ae37e852aa9f331e465394691a612ef65de84eb18122cc468694f90a615cfe2d781bd177b2eb45ee8bbd28d309ac151537d8662010c133948d28d114d606787d10f9e14942b29653020214d49be4cef8fc616bc5e9882119de349c4e58d3297a71f8c5e98bf91396304ab9ec7c50f7a1e7ab9dc3872cda099c19d804306b25bac05b4c458fc6311463589cb19095ce63de9466ae6f30641f08c8aae6b18e4354531ba6361294249930aa6374c6c248930eae675c1c108820b165d34de69b83cd07ca2f7269bcd370796305a774c58b1dd115ce3a981870b1e15ca5eacbd506e62ccab63c81b1a25563e275954e9447288c4c053bb87be4eecb6354818c0a171a1a5c34b03c20e9a774c7dd079a3ba4a40958eae63138469e53bb8b2e4eea395d6190e555c9e02b8250ae1704e40eb41bf822206faafac4d71b355766108820715710d3609f834caa53460c953830723f551a63e887cf2e1651a412f4af581fa5ae256ad72716d52ad6aec8834954f2a9c55a8af506fa2aaa55ac37906f62ad2553ccd715aa0dfc5534ad395a657d457a4ad3aa520dec1ba8ad2aa5354a466b56d982a25c2aa1bc12b286d2b9617096d9077d2b7e37f837528052aa65728aa906fe0ddc56f4ae595ea2ad41b98ae4ae5f07a42d9572d88a201929cdc20702224e6ab56d6ad1b1d5cae0f096ee9cdb39b45785729889a0192b93c37d1985525e3e287bd292d5bc6b7884d309ca291a592cb2906ea2c92521ca1506ea2592511ca4306e6288ab65d7272d962df2b93c4f109b62e12b92c3d11a2d4b368de9231060e4b32982d305221612d497657238fc61062b5ec42b2d795c865f58d1b07b2358ab8fc62508b55c764358e3cae37455418591f6ae331af417856bd885a5af4b8bc0cf099132fe65f8cc91a3a0f445f657158fc21f8c6af5713861245faabcc4d51801500e3f195789ab72fbca018d5aae23032c032570f8dfa5afab39cb6106ea2dc2adcd6732b71566e3f1959aae1b00cc9f08238ae17017cb7057099a8a36341bf8b7e981b164c2c28c0c9a1b1bf437f8d0cae0f086410682131651558e7429562ae0b180cb5555f3abe63322b81c62508a55c06065815900c95bce2e596f2adff007400c800f04b24e6403256fd9ace2fb41ec8d1ca6fb14240cf8dc693fb2df41bf8d8892d725ac9be8cd706fe25824b5c9fd14860df44b556fb96de081c5f54eb3828a3aca5a6c37f06f62d32b7cc13d0a495bde1bd8d00adeb1f8c3f38d8c837f0f74b6394e1037d5716ae284eb09aa352ab79c5cd0d3d5bc653284d1149d5bbe10583dd2d8e53840db4cbfadde2f2c1e58cbeaddf0f741e38bdead7b1764b5e56e18fa21f143e787bd2dc15bb631c909126a2118c99f56eb8fa21f3cb74c08b0112080ab73c103075a0bb2b72c66105055b8e04a8202adc3189c12f56df838202dab6ec2f306d15b6e17081492db307cc1b2564dac9a1592b6bc00f003202da363c6c70a4946568ca8493232d5b5617493beada71f5c2c885aeada30dfc2c9889888830dfc22053a18b12061c9d0568d885e55f45444f19ad1a16ba734c5951cd23c62b67c66105015b364608894ad97137c5bb54b982861bfca5c4a1592d60ddc50a56c9803a115ab63c20b07ba1062b62c11107ba06ea220c1450dfa08443f183e5124252ac44888bf12061102462c5a31dd21d6c46241bb840e10644488895103e) (ReplayFast.packedGroup 6 0x198c24355438cb219ea42fc6f10f450776130836883b70f2413587e70d1a076c15881dd03c6550a0edc85f10ba21f444683a903b651f208ec5fd0c1d045e08e8005022d5e6611580512e433b5411c4c1b879a306a69bcd372e415e5e3f287db1acd36f607f8dbc8beb17f42fa56fb8cd65beaaa5c7632a95576610795d8ae2b1f7cb8a532f8e224cbab4cc7112d31599e1bb9666adab1d9cb6a5795806623c2784c5f71e11142e3b2850aaf271d84a4456438e2e590aa96c3f52a594eb621593aca9b31044a6c57919b0e36042c48bfaaf0f12bc24a9104a25f44bc2539786af1f5e3c25384af22015e3e97784a922195e3614c91d8af171f842d75789892a4ba2a34d77728d1298e27584d514c55e1e24a84af223d438e871829905264772871d0e3051a42f2bbbd7872eed4a8e91b92a3227d44be897849709524ce2897d125092244babc3c29b05220a5c85a5777aeee42ec14690e0aeef0a64bbb57858d4a51cabc1d20d22320a2c94256c789ce1394b63578182e250e420a56b3812e15e40cf4bf3ad662fcabb5d76b05120a5487140078d5e001c36b4bf397e613545fd577f844a504abbad77514855df617094488c6b31b431a8c6aaef717c4234805327c15de6902910d051649ea100c02f04015dde149829b23b55d16ba282930532402a68dd13f035e470a5dbcbb71a355dd64798c96ade75bccb545773ad962dfabb8c46f08c64d5a2dcc2110b715dbe2fd9742aedb2ef4630576ba3ba0a3c85e4fdd85123f72a2cd4591dc55da6147900aaecf181cb545765a72a512aa58cbbf0bfa0104a5857638bf248e2bb0c05100a6473abafc341069e0cfabaec491094e421a2fac5f50bde48dabadc5f10bee17f49a2526589224992bacc6af0dad5d5e35686d6aeab17c49ba5753ae9e2934ba8c4eb14a55d3e27284e715155d3634a93fd2e2d5d2e2698d6eae93468c236900296432c84817846b206d2c862388b20ae8f5d1c831846b20b55d1e238846d26215d167ee828d1fb12d6e1ba8b5aa5470a2c95148839fde220c80f574380a24f82ba0c0512e810b0e16196e4ae8317dc9f0c03327c208fa118c087046102e626080b8ae7f486c948828926255cee029805124c55ce6006908eae6f00f47fd57338bee08fab7dc5f52691346e68d8beaadd740ac146900eadc349dc14691fc8ddf1bbc30548c5880e2312b42d68517ca31641ea8d16a9f35ccca7c56d998922cea9bdd37b1b0e5b1e2688d9aad7b135463356b389ce13446014d1b9a360f5462f5685ad0a0f841e58c4ead0b2ea41e48bd8acbf082c56f564d810e3b52679c37719e5506e624941b16855836886849725f1552e1f983c097ab5a142b24b25964a2f52a99c4eb181953e6b8396faa8e7446414c920ca8d3446c943828b241d1cae3f1872b0839519633a9534977b2ef45d783c917bd2c961bf8b24a85b0dd41bf8b60a82b005401180b6a7df09ac47c537d843208445be482197f220846934f19843208444bb481b90365b1c1bf8b5e8a5b14b4b594d35a85a2cf2511c21104162caa50aca151445290e3f3841c942b290c1bf8a149a3303b47964cfb99fe137c67d4cef9a220dcc5cb4c9b84d60aba5eec23304cd2c86236928e8a6b14d459084f109be34f2590cd4509b2353229acd5f2cbe350a296c52d0592195c33e96f30bfe14d4110941517ba2c8229ac6570cfa1bbc296853517cf0fdc09c83408a6b195c33e94110a5a14d416487cb17ce5b6cb9c866b0cae19f42ff8bbb0c0e11ec2a3843d19de326cb8387e109d631845f68d191e32347264dcc5f16de326c5f58d1b1aa6029c13583d50dfa051469a853097cf195c33e85ff0c0e0b24b79852d0a6a099cb70800f0032018c05b847b282608945dd452d8a6a0b2432b839304ca0e442968bdd0cf914b632b866b0f8a1ef433e86ef0c0e5ce43cf83c507e60cc45dd847b0a8e149421e84fb26fa14b45f384eb1ac94df65b884eb16dd2f9e296821317ce13ac68cc59317d92f9e3f085af11a2233c45f88250a5631745f394731a3114b662f8d5319362fac68d81450a5a029c1358d35917a21541514cef9aca13ac6b04bbb977632ae27384eb1a852eee6a284e51abd258e1bf837512c514d629a83f70cae2eec33e4bdd8f8a1ef41fb86ef0f3d2ede5db8bdd07922eb264bc7e70d511b96372874a98a31854a654be18fce1aa4479947c977b0f841e58c52976f0f841e58c50922f0e1cb588916922b0e1cb58815d2c864cbc48a4b2da8925834a1a4b2783d607ec07245358592195c33e96f30bfe14d4110941507222c8613396d903025bac09780b68a6b195c33e85ff0c0e504416496f32e7219ac3e585351642224444a88bf11a62c9c23d843d08922edc5969450976f32ac6438b991b7e30546d780a7028a14c4a9a87051a6a344c1c396da964f2c9ca998b2d89d6164c60c4b21ae662c841b58b2d2db62f84a98947d1b7d2cb65ea96c72a620f846248b42964f225446994512a652c8620a841d0fce5cda29ad7392e660b2432b867d2de6033c2ff86070dde174cb5e866b0f961f8c29a8b2108f6015421e8449098211345dd83c507e62dcc1408891111e026c45f8855164e0e1c64b956306560122593c3c52dc2099c198852509f614ac5938b2d0b265102596d4f9014e31e2593cc07177a12b4a204b218a6a1f8cb9c97330cae))))) (q (q (q (ReplayFast.packedGroup 6 0x139c2748db528ce2c3a6dac7b30b3e077c2d087ef0fda36cc6d38d551b6a120c2aa8679171e0dfca01877b0efa3ef2703cfd31c0316842d184e71b2937ee1bf95749be3151c6bf4ded9efa117c7b14de38f66077c3d5837f0e5a58645214dd3819e13326e6c5a10b3a35dc698c4e71b59329e2cd86210c5237343e94c79ad56192c31084cc9193025c24648af915e22ce1bf8d56915f1ecc0ef81e50f564f02456c7cb0982150a454c46d1c0d1c3e30f870f0bcd13e62748b14888713e42218173115211cc25584af278a38fa454c443094e3daa27cc443094e3dac454844302e6384425584af09f2011471f48a9888611942558f76888722bc46484431ba5140632d85e6888705cc708844309f2011c2888e731c023a9c7d288ad2ba513e621d84730a223ddc4548fa4888738440b985a30b3e16842ce8de3087611cc2a8851f0a22151c6c98da52a9a12b4abe8d3118f2140445c88b3107e21a422184f91cce574c74c4c798b4216746538e392a763bbc1358c789bc738440228de30a0212b42888e389bc7011c02281731c2222cc434844309f2378c2568e1689f313e42398df09bc722e441f95d3095a38726e9c8c9115e05cc7088e0b1ba622e4459883f10d2110c7c0847327d639ecae98eb09ba7394470848c99192374c2528fbc9ba705cc252849127ee3e42464cf6702e619f432d8f5109263d7245ac54d08b522a622188a9116a1402457c46b02e611742388ded09f310ec9e28dd3001a37ea0b9ce1102e6180c30384f9115e3f242388e0a915f22bc30188c8915f11c44578de31bf714446fd4de38a0222e441f84ab1bc6147c7394de3807a3ec2457c4ab1d4d13e60b98e111bc63a047178e650d4a125425580450b4616747538f91011e3a5441e88af27be13e274ad79527560c7c7a08e73039a3b32740ce1102e639942558e009ccb181c75885e90a3e39ec1ce88351162394628085111f5538be71786071c9612ac71f4e2f8c0e12bc2568fbc9bc705cc30186071f9223262558fb6915b3a0441a459981b602d20b9cde31eba05cc7b185ff0a0712ac7b341739bc63d747088e510bd212ac25684931ece38bc7a88e9502e63d2c22188ad0fea203c4718ded0066014c03984ef1efd05ce74a8e510bd237b401981731e3a1c8c18a94cb11e216fcace41738b9e3a542e693ff0986395c2cf859d02e620d441e88b11032232477a85031e621df428085991eae06842bc8ec88a073a5477a85cd27fe130c72b8dc90bd2166cbec8e650a063d5c2bc85331d9206840e585c1022e040410180ed02c201840af83511e093b262998dc90bd2172c2cd96d7016a583c22c80db01c61564ba182031d920d540af57d980865f6a77ac2f706360c7c1848f311cca3c1457ac1cd02fa2bd20b9cdc90b365e5477a82f706360c7c7828f311cca03f417983ad008607340b957d7811e02ca6f1cde31c213f3e2538fbc9bc739442528ea70bd201047e78fa50a2a39cc18f8de2a833167c2d0859d2831574e18f9794a83335d42a88da49fa7168c2d0859d1ad215446c942d98d5e0c2416c4fcf886650642804e519ca23f3c236846b1c0d3f3e7288f631f8711c46f64fb1863e23c2728c5ff1ca23d9c7b5c4ab1eb91406356859f0b421402740c6ad0b3e168445885009ca317fc23684a71c15384670897d91ed5384670895bd1ca138467088e810c0e3f4c2558fc29d034f14728ce51095a3f0a708cfcf2fae3a042888fb12ba63842bf0c0df2d9d574eae98502afbf02240478848afbb11cc70c44438b4616842214f878a92192a281c59f0b4203bc2814e118b4211cc70895b31f0d5f5ebec97d6afb70734a3857d9894a3f0abebc51f1ed55f56425808504ea06243f956cf805e01ca402c4f709c6336a074c0eb01d203b44024f75ad9e3dd442457d3881e1c343e94e77813239dabe8c0632fa55f3e1fb87a2a6f34de412f563baf9e0c7c1849176a51f11bcb1d528ba5164a3c234902eacfb0294b3e5583a1860c2487b472fafa2560c39757d38c5a115abe8d01d2026118480a552187665482be7d14d061647babe6d4cf05dd567e2fd959eaf9746fc8d2849923691b0e36186bf0fa55f2618f85c0af8f181c21d57c58d721adc3e957c38ec60f0aa0fc21527e70f8c5b94e49824a04dca294b13842a0f245b94ae996260f3457446b3818e507a2b5c7e90432107444889030dfa1cb40a293f30c720dfc37e87e90432167420284df0d42521c20e8891111a207c45f88db19be561cab986b30ad603bc0298e48a7e70dfc9f957c18bfe192a383c7090e0e179abdfd4f102dd5ef632e889aaabf1bf439653f3aabe50e49f957bb8596036434e97a527615ee6a1c8a42ac231f841bd961110055ede3f5879aaf6b1124aa657b386fe4fca912d22523ad5ec610e81d0af5f008c246453f83a2027416b40798a7e018422c407780f2000403b57ad87e251dabd5c6290fa55ea6762864a825304a408f841128a6080c0c794b4af4f08cc16357a5a8620b1a02ec05d08a94c8610a8b7290cb168c205869310ca0aca986c1510301417e986932108de417aaa4c2330bb6174caa457a3ac32105ab64c5db2d915e86bd08c2f18b20f7c63857a1af42330c1f18cd8af430f6c1f48d48938f04b40e949c5938a271c015579f8eaa076abcec29124195876615961d187155d6aba841caf37) (ReplayFast.packedGroup 6 0x13e4abe857f1d7a140c216848303e607d430287931a6e228c2a58e110bce08cc11b8a8f14762a4c4d0836912c6165c35d48a38b3a1ed469b85a1180e2ba46d847b58aee130c0b987ed2a06120c58888a28aef22b42bb87b50a8a155470e47b58b3a167c45685770b4236942a588b3172115de2cf85a10b3a24546d28df1122a22b42cf859d0f6a355c2bb8db68f6b22b453e890711de24543da859f0f561674b9a8db694fb05cc36587b30f561ca248ac8ad0f6a167c0ef85a10a8a35446d385770aa235d431c97748aef05cc36587b303be1eac3528576915b130c456859f0b4216746d287ef1b5122b62a284c302e6167c2ce873d1b71131626181730d961af445684c50fde1fb42a287bb0f66167c0ef87ab0b4236ac6a88da9122a58b42d0859f1aa20dac70e83752942342a48ac59f0b420f141f283cd180a4e2469746bb8f0a52dcb9144c58b3a22b42cf84c30f761ef40b986bb0b42369426284490e7a14742cf859d1afe173c2eb864b0e4d22b60b986bb09861ef43dc84f90b9e05cc36f95c11145166e5fc8b7d0222334a27cc4c71b6a2122262c9150999130e0b98b0b0b36113c2628aaf0b3a167c2618a7d0f561ecc27c850111471474281459b8b3e167455784c3161605cc36587b303be07943d58c831a1e166c37086db0a8e152c6718db91afe2e441b8851d11524ef22cdcaaf1616130c2cf859d0b3629f453f8b95099a033c58a88a309d235fa451c5471615166e0b9859f0b3a18243008ded1be11316557859d0b3e130c53e8a7f161605cc70584c5149a131c35d8b94898b2abc261859f0b3a2c2c0b987b30f56131427cc6e10dbe1b6c2a58ce31b7636e45c896bf1aad131655784c31c1616742cf8a7d14fe2e542ce84c3155e167c5858449109235fc06784f889872c2c26185091145130e5858aaf0b3607d4262950d0985166e2418b0b02e638442cd87c50d721d842668449115a00542e9843b0d02140a456c42d02e6179c28086090a05166e585859b0a1215fc0f981f7115a1f4c29b84cc96172abc0b9859f0b3616842ce8da514e629c45858db10dbe1d843768b952a02120c2f38b8b099a112c3148ca71aee1f4c23595a71b912e2e2ce85a1155e05cc5858db10b3e36943b081f50a2615fa585caaf0b4216746d687710b3e36940b984ef161a033c58588a30a2e3802585caaf0b3a16845c58dad0ce22c2c3b88a7114e6167c6d281730b36120c2608b110a06373c30497c50bcd2e2e2ce85a11b5a13bc58680cf0ce21dc42cf8da502e65c5c26684830f8a2c442818fbd0a2e165c75e8c069623181433c4b0b8b3a168434c84e709de35dc586844b1ba52be63b285e709061602574d5bf0b2e3d0255ed58d007a03b4a144aaf8a8a16cc111946702e61b2c3d9859f03be07943d585a1155e2c2c6a88b8b2832154c0378ae91b512abe2d9822303d2519c55e8aae95d30dfc9de4aaf82e61b2c3d981df03ca1eac2d08aef155e15442a9851315f22c449db957d06fe2ba470b4abd8b6607a4a33821f157a028c274817303be1eac2d0851d0aa2144c28193b72afa19ac6be95711a492af62d08abd0aa213a45fa4e1d8b3e16846a8837f171525360ce876d077d06fe1bc81be915311b42338f4a8e4f38744548f628aef1074b0c87268987033c0ff81fb0b361f4c2bb842b089e130c224859d129a382c3b245778a8615dc2634e2f99de357a70ec46b1f85381e1bb93bc8a07140c7e78f5c9c0321247008e0b2d6e381a70bd3bd08e2566a281c4a50a05384634c844f099937b66f6846b08ca3d2a280c42d0c0a1402705c1730c0a18247008e079f3612447b34e01892a129c7a84de3832e00aa6dac1f50986160a6d7c3771e2935eebd785e69a63165ca724b8d88961a642664a4d898e13243e5891583f6150a457c4c709921f14a7d48a38af615f43e294fe88870674a524173914635ec2d185a10b3a05cc45784431b26367c2848f128887228c22185a10b3a24545c68d30922b152c2a48d7b1146151c457964f122a21240fa857c922b22bc451964f1af61f142bd48af9146110c2cf85a10b3a36942a58549172236e46db8de31aad05ce4518d7b088605cc70885a30b3e16746d78547149a365c6bf854b0a922e446dc86cf19c622bc2648533122922be2ce859f0b46365c0678b1500de22ba48ac59d0b3e29f42d18d9714fe1eac26488490a6e1f1434a8b95122a1b2468782cd2cba4ee4b334a4d914636bc2a385a30b3a29346b688a32d8d29360b98d7b114636bc2a3859d1c02212426380cf085636d44a6ca4d09d22532700cd7b1b5e1f14284857a9b5f16842ce88a31b5e34c62d0859d114635dc2d0859d1a61228e2a888a29b9b1fb46e648a38a8a167c2d088a31aea139c6d348a39af63804a8188a29c0315146fdc5a30b4238046b44dcdae5e51ba6dac4c7109214cc22781f50b061d963b287690bcd35ee2218db51f6e35ec2528f629af736d46bd844302e637347228547278937362218db5095a3eda6dac1731b6a129425584ad1b9a56f49fb8f669b9b4fdc7254db582e636d4ade8e3f095e4fdc7de4db59eba129c7de817327ed35ee6bd8dcd0b3a16846bd8daf88862e362ac8557171a36bc2d0859d1aa61ecc0ef87ab1bf535ee22187b303be1eac2d085511b6a34fc2a985551af637ec5bc4db58886381c0b98e110b42)) (q (ReplayFast.packedGroup 6 0x219c40080f105b503de17b8e93007208e40958f03000a20d443581470012062407880ed01ee398c1268f55081e1b4461e89b9082230840958f03000a3a4c6e4866d08060e6c1d082ab055209bc7978331066e3c6c7b485fb04a20d2430d8f490a66310429788c3117e20ac20988dc828f3a4c01c8edf081e1b444dc82f7028d1b460958f0305ee00147498dc90cda100c20882d5068a3c6c3688f2f06620ccc73182d71ed200f476f8905106a1b4c3c38425135e3d3c7cc8ee507220e4c1cf83a105560aa44ae89db04221f8ca5647879d26051e0a3866c8da719b411684111386309412287f28da300141cd824d9dca565c3c38f6482570bdc0028e930cda08b4206840f0822570c6fc8f550072109c1268e63064e0cac74b832f1e363cbc35585dd1ed20a042fd82391dca20d441d88eb02561b44afe8c248da30f341ba86d282570bdc2078c3d07960f345d186d302563a0c59b424d881e1034ae18f55084e3a4c6fc80391dbe0bdc126866c85a3103c20695c31eaa109c749866d1bf200e476f824d81de051ebcc8dea800b3a4c336822d081a103c2088005028e398c16b803d1dbe0b6461189bf048a093417b8239106a1fcc07680ef1e06570c7aa424d828e0b5c16c8e631d26103461583072be1051e0028e930cda08b4206840f08221ecc61189bf048a093476f8039028e54446158f0305a20bec3f98f1b106a0994368823c828f001420687b3189a051c1b983751672156c62a4147800a19b4208840d0f66308c122824d1dbe08b47498039137e0bdc11c88350fe6051c626810b1e360e441c98b3918aa08443f197be8f6b50e40b7424d881a00143d9866d1d261f243e08e2d1bf23c0c1a28f1b049a3cbc1808c2b066a3da47ad879f0efa315a126c40d04991ece336840d0f5e0b647978e2d1bf2073478183f9068a0cc478d4005881a103c61d82d91bf20b5c0028f0285b33a4c04e82991f52565c7b24005800a103c2068c3b0f5e3cbc74982d9066e3da47888f2c85b3103c2068c3b0f5e3cbc7498caf07f20bec18481cd1e363da4716960505323d92002c40f081a30ec3d78f2f1d260b6478180f701da00147aa8e631e360cc465783090a363da216cc0e7081a103cae182ed06563d540778e62800b3a4c002840d081e03b417d8e63195e0cdc7b485fb10860b623d7ce93052e0a247b295971dc91e1e20694312b463d3c2518e2c8b4b185431d449b9c5a5f6416b44818952129489d410d84220854558400380063aa207ac22f00fa1fca001c7871c6603d40868e03000617c4238849b09de4dd2086c7871c6617c408695df1f2603d42d285ab0902117424d84bb093b13ac6394481821a12047af95df1f26386424e4787821a1e1c7df95df092a3e4a3c3c4811ebe043423c8e18893b12547df449b81ea02f431d88e9107e3b847014481821a169c2d5940b090104367208787092e3e4a07ac10d1ebe03d424d8ef3051a1ed47df961f0901126e0868f5f1e6a12062488f92821b147407acfc501ea3bcc146828905163efc7a18e41021a0bdc18f8309062a39d47878af51e4d043677985a71cae3e4c0438fc50b5216ac0868ed728ae3de4701846700a6169c72b8f93084a17ec019822b047e4f8441a80db0fe602d43d781cd1ce9043677985a71cae3e4c32a84251f8a1ecc2fd822b09223d7c7018033047e20d4419860d0f8d03d67e28f351f2603d424e810d1c820a6403f8fbf0cba0c7c01e87af0f6617ec11595d71e6a3e4c21288670fe612044918ed700a2380a240c39907560b74787410d9f8a127418f87af01ea3cd47c984250f6617ec046849b11463c3c4548867021a0b7430687c70732120476b48a9863e00f42fd95d69147023418f803d1e6a3e4c21287b30bf608ac1d5828504fe19342ea82b51dae1f1c41995d68f8f16a42d580bd0c3638cc7bc847508a5126e046849d02163d7c24d8f0f1bb6149224dc49d1f8a1ebc79a8f930f661f1c24d8fbe8f8f0c7c01e85fb2a5e0e6442182dc893b03d43e3849d1c66197443ac5ff0cf91ff62fd95f92ead1f1e07a8e751f7e0a643e3449d9cea18c424e87c79c8202343dfc0431ef503d67e285fb0f8e1efc0fc8f430f3e0a5418d82971c823efc046953b0cba3bfc14282a71dae0efc4148e33017a1ff443a80f51e4e1c8c9d194ca90eb11742358e191ebd1ff618d87b30bf61ebc01e823f0b8220ec1f687fc905317fc33d47b5851a0a248228fbe8f5f03bc07687ae8f671abc35687af9e1e376c7d347ab8f32445a393c7dd06f624844489677111d1aee30395c08b4717c477094c91c5115de773823c86970dc416786ff0eaa0d2c47f94b2869721d443d834a8a07165410693e8898b064c10f81d289871b9c36d85e683cb104434d87d282e705cc2a28551098637ea0b9c4c30b4616742d08d930a8e05ca0cdc19b1bc505ce0b984c50b4216742d184c31b2635b42bb85490e4e077e310864a82e7167426185a30b42364c2a5859d0986168c2818d6d0b42364c0b986cb0f66077c0f287ab170a1aec6ce851d190622a47038d048d77167426185a30b4215246c945038b3a130c2d185028aef14740b944c5898613142d1859d0a0716842a38d9289f320a43c244c582e6180430484c30b4616743938d6c898705cc261873d0f6a15dc26287bd0f721eec36587af03be1eac2ce851d0a26) (q (ReplayFast.packedGroup 6 0x10ac217837f0f021e1639488030dfe36aa3c0c9091216234c44b897308325a341e58a368a071b2c3c08785131628e46d88989085a10bc1f2966f0b2a140c1bf874d0ea615ec4ba4db1885a10bc4d483e50b2a140c3a687530af62a124c5c7810f0a1f6c36585ad085a10bc4c5857b147e26bcb83945111a2233c46b890311ee225c6d889a9150a0f9470e4db19b6225644e7837f0e5136c61f296331c3a0dfc4ba498b8b5a262ca858a3f0d961d342818e75131126ee37e86ff1375273e215842f0dfa1bfc6d8498b8f8a1d343e187db0b3a10ac216842f030607cc0fa8543099e273c2ca89591352262c4ce899b0426102c46fc1450dfa237a4e7c42b0f8610bc0f985430e9a1b2c28189af28a20f94468895913522674481837f10051e1636587850fb616b42ce842b085a10bc2ca8d9d12b226a4221950b0af6084c4ca818303e607d43e1874d0f8a101c2678543133626740a286fd11be262c51c968b06fe581a46fc69311bd1e164d7842d085e08641f1945127d2233c46b874d0ea623dc44b857b139e25d23c0c6cb0b221e043c29451135d1e1668787db119e235c47b88970f0a084c4d789cf87c65a2c70e8a848f0b343c4ba87531cf61e123c0cd0f0fb6178c2e885df0bb24d2c4e782130ea616bc46788f70f0219c44eb4e8186fe26ba73dc3e3135d140e28193e90426256273ac3e5135d39ce27b89431cd310ac21684df2e2e291a733c7e90fba2a523d7c3e50f5d399626f8a5e9cc713dc4a44e51819e133a517c7550ea628ba725c405081628e44f84e458d161a345328d3b13e139062698a6a9c7f0f94a8f94e12a7d38e614183ba9c5b0fb44e94e1d8ea61f743c24e17aa7a3b720fcc1f90fa538562a98a089c231c341b14e0d83220eea705c22b007201fca614e07ab5a23ea701c22b0bee193cab782409c034f442bd4dfb9bb628026f8c7db1cd11ece170836306c21f0c3d94ded89c6250a6f5c315155d378e2fc8ec293ef34ec4fb4ddf8c365c9a6d5ca27188629ea49ac5950b0e24d24d7cdab135e376e215842d2e2d36ae51c82ca85570aac6d54dcfa6a611849a04dab834210a421696a1225d28fe6ce8dab135928e669d89af9472135451f495d935e25726e4c67d225d259e4ba844312cd36d650e8c4314e524d649a8d0f129536ae6d58a949b632644621899c9b5716245444da99fc63f747ec4da7ab0644f26d2c42d085e3c4a6cecd9d0b1e165453f4d9d9346161c4cf4d6d827214926a8c569211934ee34e842b085a03642674d2f83e607ac0e94d258f4a4c9c941828d24151e9669287a52465349614482972541343e0c9950a9a171f142674caf81b24eba653c2e10255325674393cb02064eda649c18d0246074a639d6130681315e10d94da98ab181433e4c3d8e7a1fc261dd21d25e20c4c8d34c2ba336483c18f932c984b309418d895c984b30948ab8305228d3096181831d23f1308e299852485c758ec1714c1f8cae19643e94c1b8bfa308a5efd6fd18362f7c1f28d3a98370f2c60d489f8b9a227a602cc05183e0dcc1b78cc88beb5d6c2fa921b0bd64862611c0412bd9308667384ed15b9307e5a9836d16e1025e20880d1012e080a602ccb716c20de467b4bb58cca0efa5d1c8a70b492e2e314870b08b52e160e696b896ab12bc8684b378cf244fc33c84a722452c568a9830323e92c2e06780c909152bd635782dc834b0694075811a95d343140d89152955f17f4aff4a938e2e59d2171c2e3243929f63b583c293b718b413093d304bd270eb3e8ac68d631ac431e49bf8132199c14149b98bae173c32549b396aa20f24d7c30906360c7c8ba495d92ba0c1c18c92b892bb467418091809247163cb12492184fe034c7ba491586e65372483c40d1d7d23fe16792a68b5316a4a6848efa99e0bd246ec0a729c90e8e0c283a29167057438b825306d122b635680ef2b29065e0cb850d0af922a62a0845a914717ec79d4843844a023c26587d10d32594a411c21d03a52046adc8b9c8f8f1f1c5cb84d517091f1e2698e0c8f6707cc1df47af8fba061c2c794e487a71d9cb52434b87a60d2a3c3c27f01225b8a369c21129e11b4625684ab224908ee2f8823a8cf312a425793448bdf196c246449b8c8219142f34481acc2080a209d2f7220212448824403a18e0a2487543a18bb6174c325439f894e12021cdc29b21710d26a0d96d885c758ec9608307234d0b6e2f79762815300e4120881101510b66aad8c8b0cee3712168c5e10ba619e2155c5df0ba219e2126c5cb08b106262ea85cd0c95051e11a97a682571c341b240f785c60d82078d0e32522486c1459124800b3a4c00280f701e204ac76f8039049a398c0a38f031bbe0c7c16841478cda103c1838147031230a2126ce93025600e476f80f701e20014336822d081a103ca888f03028e06244dc8c2905a60bec78d82651ec237ac0288e151c79062611682d5059e09144d99720828f103c2088c1f059e3082095c0f701e200142068e2d1bf20b5cad18f031dca0e6c75f8f2e81ef00143e487c103de07dc20784110f5e0b647978e2d05ae0734ad187b31dca09ac5da849b1eb616042d98c930b123252078c2f7000a3a4c6e4866d0806103c208812b1e061b446108c3d01ee38b416b95a302163b941cd839f05523cbc19b81cd1ed22e8c2fd86af041608ec0db88351046) (ReplayFast.packedGroup 6 0x36944ba82f7005210a400b842d085e04f44ac852505be257c1f396a10b1a1eac89742df8bc617442ef85d9014e4d2a0b6c14506fa1bf44d787e3042205b4a77837d103e240c0b7831d0e5105b610887e306fa10a421784191f0a224408589030b3a1ca20a0c0290852005c2178ce92df103160a089e1018a05045088aa102da26144b985e30ba21bd4214842f135e1f8c10883db09fe3e12155d14522ca0c248b8416d828215542ac8a95055629720a0c5e30ba2031437a816d135e25ac3db814119ae2584108968b1122225440f88d306422824214842f0a4a151408582df14050c86a2885872cde2814687898e828303140b689af0f6e25ac25e85d10bc61bd40a089812a7e224444a881f11a60c8c4d483211a1e2a44a7b8a84864700a42148017085e0684b7c4321885210bc2928545021629e416fc14519bd05063ee814105be5e8ca5942df8bc617442ef85d9085610bc37e86ff12e2310c4b241418d9e1f7420f8429085e54fc10896bf1122223439387ad0df21bec37f881f10e621ec33796fb0a4a042c66f8323064207840a0822b051a17241d4886d05bd1ede3ee85e30ba2177c2ec89b512be27744dd96be8c6f12d48874543a626124498e450384265b4a0b6c0c502da12f64d783df07c626d20b6c16d135d106e12f826682db03142f185d10dea1554014842d085e05b42218d0f05e60ff420d9383085210bc0be852488372824a7a898e82db178c2e880c50dea10a4217816d147e04b4292416da8822a445048a7f0a060dec3678e1d120252ca062c0c50aaa03140b68559097a26bc20d8d3b05923b1a20dc3910ab204cc014801f004a005c1658221287a4c3420d89c509e2275a20dc7db07c6106ca2088910b0e240ca858a4b150a2a0c4e58a1a897b03142ac8a5d02da0aae215842d09b213cc25e8a6c82db05b44d18a950bc617442ef85d91c5a03142ac8a4f02da268c54881330a8618dc4d7820b15be0aaa3c0c42908561c9675b8e128c6f15645278221129e13d4546459d8d9614922a1c639151905b654a8a910fae03140998429085e343c53f859f0ea614942ac86cb149e05b454642aba75228720b6c5031c96391431c8f96818b03140b68a8d018a05b41554503885610bc37e86ff1b690aae26a8a651bb613bc4a7416d855610ac216850302da15142a189a72e2e13544cd45438aa23adc2ef841f085210ac216842f1a1e04e42928b110a86167452c892f1492292c2c586712f964db49a9934126ca4d7c31986370f6e13f423f93e48b3b19c4214859d268a4d0431c858b15091676215859d085a162c24c8a850c724d822ced36d08c24d4a2a1cd0f085210ac52b8a830b16275c33b8dcf26d905b62a882ab085210ac75b816d1c2626620b6c59d0a8a140c75b8543085210ac2178d0f027214940b68725041e254c4a1894b0b165bb2392c4290856384c4b6459d8a8a140c1558543085210bc4c089a912aa04e4107816d0a49150e3ec87d7153105b66878543085610b445d81f502da1a142678a6912de251c52f8a4714d61a3431c806f13da4f0c1bf8a3882db343c0b6881d1006150c36587250f0216747cb88c112a618e44a148c1817e230469d8a3912de297c2dc8a46918327d431c89ea8f03255453580bf13ed1c96687816d103a200c3c0859d14b2255427a8a988b3b3adc2f185d10bbe176421686fd12e2252453b8a490e4a167245dc21f004a005c05981d0915f0fc4a84481d880a26ba401c5a10b3e29ba0b6c74d0eaa1d4c51796b502da292c4a58a83150a286c3c2c6391b5d1e066878543043e10ac21688db111a1e040c181f527ae13244b7814514bd1e060e989af078a2dca2a1ceb70a8637b452b4543885210ac21785430e4a10fc3c08785103a01bc4a9880312a92076214842b085e26044be88038c725bb42b4934c8f0b10ac217907b0ad241e23c0c94b09ea2a0a392c5e30ba2177c21485d9085610bc4b88a79129229dc537806f0c723544b7645438bc617442ef85d9085a150c21f897114f2252453b859d80de18e48424543885210ac21690768a070aac214842f130a2a844d681390a4a1b2c2a8854514ba29ec54e86fd085610b43ef86390e4a2424460966514da13d425ed71712ad05b6216842f12cd03161558503085210bc0628d6d12b103162818429085e03146b689a8818b084c06287db0a0616b42ce8429085610b4217816d103a207c45d88d10b5e149409c89cf1b3a110ca85857b115e26540f987c31336564c2a184bd2b0e26720b6c503085210ac217816d18863a046b68213085210bc4ce814502de13fe085852482db28541098429085e1494085813902de050c4c840c5930a25cc55087e1042624c428185ad0b3a107c214842b085e14940858139135a1e0446888cf103e22fc4128785100606e446f816f02da0dfc1bb802f1472289c4fc8c43081629ec2b293a12ae6117406180bf018a13fc3fb4973885610bc0a281431b55237e3c2842b085a10bc544968d2a1615ec51b81f303ea1f0c3a687c5080e51342a184cf147229ec53688df13f1200e2c989ac8f0b060c0c3950b15111e063f0842b085a25cc54488af14da137c54e45038d96140c4c28aa104261f843c08d0f15121e142c285ae8f0b23444818e810f091e062818aa1130a1b2c4d68781135d1e163f0842b085e1e123c0c7e10426)))) (q (q (ReplayFast.packedGroup 6 0x10ac216801700de384c4a987492e2e015c534843f0a9229da00bc017003d059610e81d4817703142ad897c803f0c8452b4017802e0314214842b1c261d2400f4057802e10a4215846d25cd0096b759056803f413c22f9050802f1e1400b80bb12a6376c05d801f151a1364534401781b6005c01280b300ad02ee00f84f5003e1e1405d84f1129d007e190801f12da156c062401f8f0a05ac00f832102ca02ec527416b951a0c8400f8a57085610b426c971714d105962788e68817710ac21684db09e25c5c53240578ba2177c214842d1b91007e190801e80531fac372401f803e00a469d805712a6136c4a340579a76137427a8a68805334ec4a18a4709c6295a00fc01f12861e141d48a4e803f007c215842f05860d0c01280bb0bbe0a1c1b580c5083e10a421684070e82098c7088029204641b4834906b205e404c83a822d00ae186c12886ad0caa17ec71540298bc602ec01482f305ee10ac0b29081204240a40b58dde82cb178c05d802905e60bdc062871b085610bc2fc81650daa16fc356902520f2406402b825102d71b64776416591ea23ec435883f1c6e40246ef901480db5d14441401f803e24e403789ea803f01b400f806f004a02ec2ef8287127e0594135893682cb098c214842b251e4a2a00fc06d048605940b5842b085e0b0c62180bb05be28ac4a18a49017e16840c581e710c600a400f8025002e0ab413589c48317062c0c28a4b1a1e2662036c0c500da01bc52b84f70aa6293a036c0bb018a0dac1618e1102d20d0c01285df050e24fc4a1893900da24dc2f1802905e60bdc215842f04d60c8c1c1916b25263ee4195929b23be4a041eb87fc87070bdc062871b0852377c231884522d221e41958383079249fa191c42908560c8a161c2c3135d0c8e91f846324810b0e1b9893d142e13d450f40bb935e0dcc05d82c3127a1e1450e83a90643155c06242c3935e0dcc05d8a1f1bb6286406284df143a157426d8a16817726bc1bc82c3017624ec6ed8a01018a1e1450484d913fe192419140bb818a1c3405d89af080a10bc216844306d610ac65382e12db604fc0f981fb1c22094c27087851cce1d3c26783210bb11d3e0628ca703e60b8401285df0f5517665308a652742266a270c0c506d626bc05d8553018a0b847088253194e07cc38696db085e10b422184e1151229fc1908a3f133e0f94a2044e1818a1c34b6d82e11c22094c65381f3027e10bc21684430856310c401821109a62a54190875113450c8601285df0f010b0e06289af06f20dac16184e10e9e0c82270c2c3135e0de41b583210f0a1384062870d2db6399c1708e110486178c2e885df0bb227c454a86b310ba2234a0f89d28f0b154c0624321818a138470a42c3817626bc1bc836b06420b0c2778a0c85870314012842b085a329c17081f303f638443c282c3099d1e1606282e1194e07cc09f870d2db610bc21684430856310c4018211004a177c5308a6d0ea2266c3c0c3f11c711d4620281872c610c860628d3b0ea102ee4d7837906e60dac06280bb1a760c840608a190ea31d3c5004321935e0dcc1bc80bb06420b2449e4321935e0dcc1bc80bb06d60314190874f85c2094c7084321935e0dcc1bc80bb059224ea05dc42d06d60314215874f0e1a02ec19096db13c624ec0639717140102ee05d80c5004a177c215842d017e03044f189ed194e0b843d643218e9e0dac190874f01760dac06280250bbe10ac21687510f0a24e449d8ca705c21e043d6c1f3099e1eae3e294908f0b03146ed87810aa627c23c0c0c5018e154c5324321818a00944fc8a1112ae031c65382e114da07cc1908e108ea31d3c1b580c5004a1e043a88a0d13ea329c17080c703e63844534832186420b0e3e282c307851e06062870d017610ac2168939127624d4a2080c7078a251c6858ae48ea31d3c1b587511bb6137c4f64751818e37ec346842f085a110c0628ca705c207cc70882431bb629842c39451288223341e2885d077609a4157474f885610b44f280bf018e24f4b8b8a188e4b1c341b343a989e60ea237dc7db0b5d1be614183c08cdf1d443a788d88b931bfc1ba87288b3b1f0c3cf453b830e16341f088dc89ff1f7c3c244bd8422290a20cc53b0e310c8e214842b08f505069d28e28818b0504062895506462a442a88a9909ea2962191c0c50282255427b8a98818b0504062832315210316a7480c486470504215842d2e2e39020a0c1410a8e10ac0a0842d085e293420c96f08283050453b841906463994215842d2e2e398a20cc1410a8a15443c08a48880f10a42158e1286470504539842b0852151c3928a4e828305042aa8323080e253c2aa8a8d09ea1564527440789ca0c8c0a085590753250c27b8a56864705042aa842b085a1564b8b96f0864310ac2168e50828305041908141018a15444b694e909d224ca0a0c141103e224474089af0fc6585a0a0c0c502821bc40a28429085e3a044d784ff19bd0b7e203840b13cd05b62f68e8b121905060b682df131e1bf40a28207018a0c8c50487ed0282519c2a886cb135e25ac49d89ff0fc601bc9de4323885610b4276832312750b7e0b680c505be33a450483a909da24ea1d4cce9141210ac2168323ae2e134c50042df885210bc3788d6c82db05b416f832192f213b426989331bb625ba16fc2df19d2031216fc16d018a) (q (ReplayFast.packedGroup 6 0x1f742b647ff878a30923edc06313b51ede3b0879a8dab1f8c36a47ad9da6009a3d5c38b194d1ea631488a88f4f00e445142db8bfa0b6a28cc5f10a31043610c810c81ef055407b478b8fd25e5a3c4c3f32ef91e1600b82a7028e514a3c0c7d72d211d6e3ee93ba8eaf0dc4a5c46e5ae9a374a36ac37f1d6506fe10881be8bb30dfcacd45d186f25b122e2c4692b6d15d606b9728887f0dcca13442d8fc61ea2061c14713f609ac4d84027885a10fc11a8147004e09ac94185d30bc219f42559286804f030c11b8235004e51246748246887f030c11b8235004e5124674842d087e0f24123443f8186009c6748244885b030c0138ce9068d10ae067884884df282c2758a06848b28f42758a3a8453258c1378a20818708a406185d30bc208d42158986845308dc11a80272892030c2e889968187030c11b8235004e512411489c10ba2082c11b8235004e51244de81850ba6178433e89d5085a1f9ca3e89cd112a1d6c2c6888b0aea125ca724229804e505411b82352892174c2f0824514521744114442d8fda53121d3c30122b1030e0618347868e2742061c0c3074e08d42e985e10857505411443a7846e08d40139449028e09ac4c983e11451030e06189d101860d1e27589d4868b051c16ac2a70595030e11b8235004e51240618247946213ac51940c381865054122c23507aa174c2f082298cfa51a2061c9a101860f244cb40c3848a08d40a389a5046648f4346892b132e40b4a9881db00a222343ac87570452217406182b0848b08d48ed823724e2009c93a82fb131a1bc419d4229846a476c11b9271046648f41148265250a40b430a85f1006620bc46c87ff273e0b54a914027804e091c1228235282a1b52136c54727c5009e0a38245004e09ac123823505a20d149434027868e09b41238027068a0b442c58591145a28c4262851f072b12949894347804e091433b824705a24c9a1a2c2450cee009a136c26d046e08d41dd8191282909b612382450ba6178411a867b28d1091e0138245046e08d41f183ed087e38344cb4027848a08dc11a8a45004e0f241f08a351c1a26aa013ca45048e0dac013838707220e4c5128983153e08443f1972303cf0c844484027848a051c2f282370ba608d45078027146a09ac93891db059e0c2451292890e9e1bd2013ca0f048e0dac1228a45046e174c2f08235077606440c189ab0416105444a8827004e49c48ed83070cf606dc04e9468804f091c1b58a45028e08dc11a83bb032226ac1058415111a22540628a870b3e1b945128183077a1d342058027072a2a7c3f186ff11b61a3454d4027948a26ac1058a0f028e102c0138233002a260c09e81430222079c154915a848f09140a38a45046e08d41a2826b146a03141dd86e503222a1c0c18a251356167c1058247141e0db41a388950829091e11b8147048a0d14135826d06761bac11b833b067228d428d82f70dca28945228147045208cc54f83750a464a9c8fd924d25ba4b6412385fd0b890d165228237046608d491e927124ea0d14512874f288e2a7c1bf8982868f051c2058237046608d41b692a7249a49d41a382a903cd09be1b9837512fd091611b89c113be17641378987124a2254447882711ee09141d389b106720cec08586cb0856273406289bd0b2e51321d3c9c113be17641378987048a249444788f7046e08cc9c187810d96384421589b7139a1e2406289bc848b249444788f7111a21ec448820b0fba179411b85d30bc2176c11a8265074e26c412289bd018a0ef41dd89cd0e9a060c2c78e3f285e4d2c2ad89dc874f0dac1c38391072626dc4ad832113b109be4ef85d913821f743c289bd085a0dac13284171122223443d824513620e1c1c88393136e256c4ec8211064109163aa87dd125a08dc1198245136e2a4c3a7838d13922764b87895a848b051c11b8229046608d4167927123da491495a83a7207e09bc1228ee100665f5441a442d8f0a26f44ef85d9138208dc119842d13621e043c48e11136d10b611b842c8f130db447f4785846e08d470645d9938208dc11a85d907ca0eec0c889868f03179411b85d305ee5b023a7c23704660e3c70847499e3228ec10989688bb317644e0473d8436271a372c237046608d41de83bb0f8659a236cd23d23960a3492c46d585a251a232ad15505fa47da30dc6f12f9d178ebe183f88bbf325c479884e8bb30f344de45d18ba2261c1e589bc8ba30f241f089928b430854521443f938229141eb8a28828f051c21f44e183f60b1a0a3c2c9028e13822b6c3cd2641138627084d509de2512270c95109ae299a0a3c0d90d3a051a21fc4e113de27cc273843e89c313ac4f944dd8ba6178433e443f8aa227a2217d32924160c24959442d82720ce2215c58f1c3910a6099833c818b0674062441f8d2e0b1a203c21f03a10ea63c587a70f110e0e135868d28561aa2191c01700aa02b4a6f43218dfe050c40f8877120605bcb338729021655b216fc5fd08da5d0a161c53302950ab61df83bb0cca5882143d55f0ada561a128c7330e7a1f4a0c5cd8b17f2163c6bf416b841a082c1048af0818b08dc11a876d078502ee05d905b08d24c4205dc46308c2418a02bc2112f72337a00fc5f90865005e0628553002e015c00f80c4802f015c00b80c50aae39ca02bc4e7002d007e2ab8a4e802f02ec00f80c50852) (ReplayFast.packedGroup 6 0x2a166118564950758e490a907308c241fa53fc6810eba179a53dca7f14f6418a53fca7b08ce4c5a4efc9df25c529ee232847120b929e605380a5157528ee0ba817b040502ee05d8a3b261129de29c847a94e745a40b4927694df05e48974a6d811a0ab413f40af811602ba535c2430cda268c1ad89c10bcd277e4ef932a94d3090c336820311ba26b2532c7eb0f39298649d882294bf15240a54a5d9cda13645764a5983ea295e0f681d2949f1f0c3dc874a949b2934809847124312936235846d203928be5268a2f17c929361f183e117fd292e2a3950e949311a48bc4a4797f60f846a24a45844e080a520c15f040528fe07797c894774c5c237905c94730c7c5574a37a5ca0c7c8c14a358dc20d02519c14b0a66417a518c03103e128be1f68d48945b14e422a4a2ba14a0c7c88e4a29863e1ff2513c34f1db5289602886151f5d288618b9210943f32645a3837f194528764d880b29437189c12f4a1981c6038410144f9830e1d4c27c4a17942e431c2f590c4942f17c42fb913e91fb1bac47e4a1595c22c041ba8aea94270dc467a4a1186ea335a4b4cac515860dd45674229845229044b48377142528262788a08941f03fc0af4811ab7259cc4084a0d9a9e0dcc6844a0989b2341a503c7c90b010e762fd839c940b350c1ba8cfc9407268c1784a0189b613646e049ff89b630024fbc9f713fe44ac145929893ff0a3414c90e493f75cc457549f9a79651fc42649f7a17e488c14991de8b0f16542c38bf693eb06640ca802a8a831504a7549f393525b5a4f8c92b01c927be0f694ae93db103c0a882028f0b1a3464d41539d9e0ef2097c21d133504a60a9821b02520602090c121025e1e124f5c221019a080a4afc95d12be452a4f4c389286d279e3c282c693cb0ad44df49e380be016c10149e183ea50249c786950999277e8cd931920ca276c40488370a32483a4edc05308d2276a4eec03703624f3a4edc169006201d24ecc3b50405127626a849c93af070410149d39e8e0c2478049d19822521a4e7c095040527364e58c6d0ce231c24e5c6750cee363a499c3871265272624584890cc615fa4b3c20312762712001c00312cd189600186248d77000c35d4251800609424e3c0032f9927160019278812f000c04b49c18006307a4dec00318ad120600184809377000c9d9417f800605fa3c3c0030f0d23be00188ee83cb000c0f249b78006372a4dac0032f5104a600181289363000cb7446c380061b0a4d7c0032f8926b600193789357000cbe949a9800639624d3c0031d89268e00194ce933f000c9d6499d8006551a4cdc00329b5240600189008203000c080499980065362313c0030c4d23ce00188f28e63000c39840f9800603e207dc00301f51f4e00187d28407000c10141a380061b0c83340eb81d6068c08d4701937e51fa2b5c37f0ad513f627e87010a5d1d6e3ad9554815306bc14a80a8932f20dc4538f7e817b00cca654003817a000a4cac0332ad6503c4c9c0332b9126460108284931f003ca8249838656260a4c6c46f155d262e1b78cf492db51746c1496b8be201444b548d98072567a438c5fb06125d62326c0330ff916ae028847127c1169e108896c817b124c2d385ab017a11e432647039b2613546d6464d892602f42d38ec10c9902f62d384930179169e38185a6817b02f42d5c4a51ea502f605e85ab1c3219362568e34817b16ac4c5865d1dd608bc3268e33017a37dc239851d0a3e14447b78f9f10e23e3421185ed0d5a00c446c8869114e2024ada498b8b56181c33e497d92fa33aa4c4c00f2bf516ae25584931f39169e2d385ab281612ac2568e4c930f5c6c18f9712930b450c14592a48eb716b4ac746e986f61b3c338875a8dbb1ba436e85e6930703f45c24141828256ca456c31702d222b24c0c19d0eda10e41df89bf03b2110a4bfc5910b16338a4becbc90b1e338a4bcc74d078525d685c910f061243ba4b9c31f22e525c68eb829323ed25be149923a92d73b840198835107a20dc4358619114e38f41a1896a92db05147c2496b8c7a3b6403a453f83ee07bc29f496780c23a424b2c7d90d9e0dec3c194b7109d258e02993da92c349c48f6828d256d257e908830b23d9256e06b802a92b302ac05688c08e7b064c39e49578fba19dc1f1951c8e1f4ec4be846bb8cb6181c31084750876003c008845708b21234260870f0eca1f4c32587eb0d7525562fd83151c0e3cca4a9c60727ed00060008009023125460778506929f176c311862100ca00aa4a5c08b2dbd25263e587bd0e95251e11597208c4b1894bd5449b84c60b1a00bc0170935130e00b84c2928b005c6bd4943802e2be23b2c0170ec91c3e00b870e8337005c0cd493f802e392249ec017280d24ee00b94de8e0f005c3834129802e04a249cc017294d24de00b9764922f005c48b4935802e5bfa499c0172ac524c600b8b94925f005c74d492d802e5622495c0172af5242600b94b49203005c9f848ff802e332a47bc017274d23ce00b941c91bf005ca0048dd802e4e62460c01727291fee00b87fa82af005c0ab402b802e00aa2f3c0170bcd0ea6a5b83a89177394c80e48a9846e08cc1c58e1091474edc1fe489d851a0a648654873a16621cc8ea4883a16621ce14991c890c7162444e482fa4860a2c86d481d84225e020fcc1f703f1200e1068df08adb))) (q (ReplayFast.packedGroup 6 0x40ae1d78325136d40a67e78b3a825f100409783faa04b2ec41f28c8ea0470f2c9bf501987ca2e823d0c7c50f412ce65a283cd16713226b418c8898fb2eac1f28c7ca017048c09a802a9ffb1f8c3ee8c8e9fbb0514a544fd388ca42027e7cb4507ca2c7a7e4cc7107ca2ea25d9c3df07ba2eca7e2c7e3082d3f061cf8fc126253f0e28f851d2ebd3f0625384af22213efe6168c392cde2e822f1c5e308013ef623392129f6f0cac1b04fa7843a56f47d346278cda189a7d8c5d527f93ebe0e28a189f57521c6354fa998e231645d487af18d1380e2128e029f4f01540e84fa5808a39127cfd621011a3e762ea94ed08b53e6e2f68a248b132d2c8904587a0b64b640b491928317062c2c38bff0b1236127ccc22501c93e5e2938fc09f27066c2be4a0783ee281a7c8c28b20593e36861828f23c53e0614a828921cd3df67648bc307c62f32191c0270646074a1eac3d517853dee05580ad1ed13de617082ac9eef0b841dd4f75ae8e29341448b209ebb3d7451d4f71a5b641348fd977b25c12f061e483e117813dbe87f91fb051649d27b5d283222e0a2c9054f69881e2374015820302060da27b3c9bf08721a427b2d0bb095a482a432c0c710c93d8e02a97b09ec3050c40e4ed185e23b4271bc055280a504c71b4f5f895a124c252911e9ebb252c02a47138e2618ba5e9c4a517a5066604d893b03320ffa7adc40d04053d5e37197b69e833d0414b8f41051a4a12796cf2d203d01c601980709c67073471984009e1f3c3c8ea4f159e2a0a3414b923c9e9f3d3c238846d25d93cb679690389eab3d542388f409eab0a3414b96509ea749d48fd828d25c520be41791d49ea317c4ba14f4fa09e11ac82a4f4b87fe100417083c29e930d440af4f47851a0a648744f358be23cd27a1cf4320160a448084f43851a0a5c8164f41af3a479279dc51d08f53cd601991788b8f0cb42e34e33865638ca201d46908060a3c14a91e69e6711c480a4f3188ca119c80e4f2f9e5e4d54238907e9e5f11942339096915b00c44564f2d85124192793d26524bd3c760718a1900061ea278dc40107fe3c661928e4a9e2b472414891ca9e2349ec14492e29e1f490c14492589e0b40e423392989e07405414690309da719941404be39da62f8c5eb83d717e13c06029805124a53bd633287d29de75e1cb064eef9fc2403c14c90569dd70a548864ee9852e0a6487f4ee785324bba772d0c505264792516c003145a080a76fd31320ca11bc9954edd88a611542e595dc9db35de476c82932f193b6685c828d21bd3a4e140827f0b9a3a4a76bc61f0e312f8e1e483e317c53b4e1f083ed07aa3482767cecf1a920f5c68b4ecf87c60f246964d019a022e045ac837516d53b261ed83e707d22fc2762c6c506753afe3c895429d6f362467e965f17f13ace10c8ade9d632f142c98cd29a033dc41b9837f1a01354e5b78d612b0e354a754c8d50ff93a9e5758b01087e2b8274dc095278d1b0e4d786c29d3307bc0fe81809cd3100473483fe9ccb17fc732472d8fbe1cb274bc5f90bfa5bec91d4da587861d9c6d242e39c460b8c328946d1c460b8c23186509d2b17fcbe08def0f2e1e444da494b8086252a08ec16902393a4e008843a9d230b841ff4e8b811a5794add4e83864a0cc40844e818ece1dac00b4a919522415a73dc127005539d63b383c29ca31f0c7284e73a5de415c23192f495772aec3c34e69864a0f0a733c491225939964e0867a9cc7516c3a5870d04bd3966080850e927b02ac49e4e53937e10aa71ac6651c6939463348d4e9c9b570c2924e4b8eda4efa687c1cb1a1d3926302889f0cf539164d880b69c83065410180ff078538fe1a882f0962300645884e3985b60b8a71bc00308b538d61d982809c670f0c1ff4db19a4e33f46d88cd29c5b172c4d64e2b8006116270ec7c3075e0da270ac6271359381e2a3815e9bf7155c2ac83969a3f347c0f6968f0baa26b26fbc3fb05d6054a36ec38b0dba1d2a6f8c3ff0a5a0fe26f6d20723d60c2c8a44ddb800611526e7c049005523061538147038a02b44604ca7a40a329c8c74dcb8e1a0e2c01449ab8fd626aa6accd591ac93726b0796b895f73ba457d498b998e262c5b74dc1872204826dac6590ece179a2d4c5a90e26179a509ca131ac133d695f830723492a5667a8a951ac136c61a58d889b5f084c55546c38d8614926d5cc11113105062f68723028136963b585e69b3b1044312940c9937175464d4d93a386469423790049af7449c39191229adb19dcaac4d519aa2468c8018463235935466a8846f08c23ff26a8cffb08d2467a6a7c7150e22179a69dc53728ad2d7637f8b5c9a3b0a142ee82f49a1313ac6844d0fac0602cc0af89b09a17198c3e94d0989da56ba683c3330801332e3f785b2994f0c1c9564c9b8bba1c6264bcbc519b23354a4e8cce98af1f7c3f08d86984b41ccbbd9332983f0b8c328846f1c3d300638c87d2972b19742f34b118042057a57cc2030902057c520c1010a4926764ce81c903862902572c3b107f12b0e1d880952a5d2aee1d8820295431e443cb87d2953f05fc1cb8a9d8e721d1c3e94a999532417422f905a9533119c236930893d733c41b88d469183104446089ea952b0ddc5b74a9188da4bba090c1ed03f604840c0454180c21502546d02b08da49da544cbed07aa3472543c7232629) (q (ReplayFast.packedGroup 6 0xf8c1f08c16815f02bca4f8cb5811228ea509ca1319ae331c1ba8cb49a27237c3ce4a1394260db41bd8d1293d727ac7de49cf8122273a7decfbd19ad048609082c69f7b32cc1ba8cc288bf117c7de901288bf117c23690149f935a3c55d4c4f82ea26c4a4f44439c9626fc22148ad8e4617b445643ad875a0d825acc53723d129e67678c59189e0f346384a2f945e3f224e1ca7913851c2638492a486df56945ac8b6b06de33c298bc1d90a49343e05a80b30032343a981cb452d3e31927a9d303260e1df4980476f876e1dba796d69516793b167a18f2c82b7056c7a94bd39d8a3a325a6c5490d86543a56acad5169a2f4c66b4f5381ae5cb277ad5a31dea226a4fec9fd1a852f3e580837f15592c960508b25179e2ca41bb8bee95ab2b546a34ac581e211b403649fb93f6350a553caa709da3582552cac5159e0dfc5524d61a62e35847a98b6e9ac30df41bc8d60a63b1d8c1fc49d9941e276298bccd7198e0dfc5a84f5386f62e62788c1250382000c0154eeb8a1a3af25bad6e125dd2da67758f111ea52d965b48b7507ae2d9281cd03906814c3636f86ed0bcd47be82c831f1fed40868f782ff24394036810831505fe4032810d04b05f6408297cd2a923fa0c249784e8d86763a341a052f780c624e23d7cbc9198e33ac3d78ce2a0d741acbc492ee8edf19943b740cd819a3e6297acbbd05e125f6608897ca5d7306c96c52e78c4238aa970c32b1bb109f613e82c6a5bb1a7465780d92f493676a2b8d9d083d4b6e0e680b4a56b353c1b352ad9e165aa416352ab814a3d32953c69d25054a9638584588a830d8c2a08360a50703641634b6987c60f245b451e98fa6189438c51d99a9e0d8a4b7d0c912de47a2788c291052e4762775cf1124090e6e1cd92831dd6481294dcbbd05e93ba63398d8a87374a0c774839a91cb239408b4e7b827639ea94cc1cd1b9103ee07080faa5274c1c902831f0612463c9cb92aca51f0234945c2b92dc94a26498842aa50f0f6ca204a37946e47ea942cbbd05e54a0e87f91fb05324b8a940c9f9137e10e256dc4ef09d62b6a93dc931098d49e686381af22a9396672c8524a4ef290c20e97151b7d49d62549312948b0d5c5225175860e4ac2155c2ab22ea0c1c18f927287fb55f41fe5271852a44fa932d4732655494e891921905324d12926c4eb0b22363a923ccd509aa333a368c30724910e7e1cf86d0a24313bcafa46d18da24d0425791208b6b17c430a85b4a48719d43e74cdb89d6135466d4bb98bf64dca201d77708050ece1d983fa8d171a343458bb8a483342c4a2844b22d148fe1a883ad040548f63529218a44b4dcc14c914092bf257c18d83012581257e90e830523dd1ffe3ff895ea42b347c90651f38952430a8efc69d2e3d476e73b93b092471f5c49151d7a762515a717c4e509ce38ba69bc4e519cd136664284d918e9160e2758d368337066c2c151c9846e24ea8d6c1cb038a080a8cfc40f177a545a728c7cb1ca146662e5946a9ccf134c63a4bbd81fe399a544cbbd15125db28c8cf350cfd460e3be936c92cf08cc1aa8966a2f3064cbd85175a44a47a28b9d18d24060c1c955467b8c0a27043c6867aa2d71abcae751699a16121a8b2d47f27953d6eb8c86bd0207040c07f8f5b05dd456e685848c87fb3af41fe512b8fd61d2a685c65f1a15447e7c5848ca21f5dccb658b8709b22e5a56cc9311ba52016b00880515b2137c56d4cdd99ce134c66e50ef86fe5b0a873c8f31542009a872cbb321c70fb41f08ccc97171f2c2158b8aa197103c38689c0a17312bc24a912ca10b42144df50a58b262ffa7e4cfc918b142363f5879ea10b55340bc4e9186823a4419e4c9b8f8a14b473446c98f961f14364893093ff326c3e9409f813e2fe44ff8c12805300a46f75081926213327c2c7c509993cd63028793138219f2764c52d1541347e68f8319060245f268fd2b5060e4662054c3190151255e2c589568b3f082c2cf4ba58cea4ed2460c8c117492ece7648bb2978311a479a48c187b62f02160c0ab118103ae1608d1e806f00dc07545c98fc6172224dc69d0935382e10693cc8c7f1af431f49e982a227a23d4c0610f51189e12186268ea31094705459f8b3e1d423c0c2111f0903a620480e88d9f1b3c3c0507f84325842812c3190636464263ed02518c5317663e8c5ca0d7129c24892f89d6f41ac75b507988722132622d15d060e491a1f5cc4507d60f7c1f28bc8a0ef0c6c18291f29ebf12b425291108b133d7c2c4506d96d604445f2506b894a12ac97743eb998e0fac5f54c45982e358c1ee8cea92735ac449c4bd386f22e025afcd9117060dfc6a449eb93d60db4b7b4a9597a6311425691009037206c54a498b931641ac5a8836d16bd41ae1b9837919692d66ad2836d06f22d62834ccfd16fa0dcc6a15067a5c6129c96c4eb7a602129c9754e678206080a6d8ceb71a850d2e5e2834b17f92f466d88d8a9697393419f434b97b22ffc1a58bd08b1316245a58e66a0bf5a245a196c318c5417659f8c8706fe317a2d4c5a90fa53efe5d98fbea03330e480c8c2ca09b3eccb0e5045a08a2cfa59ccb3916752ece5d9969b18c9411659d8b452cde2c7a81fc2110e4f0f7c3934fbf9f7e30d2644cc8918bd1cbe3978d51063202ea81cc33d07e60bd2818c0ab015a00aa816c49520d5310e2b285151885) (ReplayFast.packedGroup 6 0x4ec0938b0501a6212204bc51f08f61454113867f068a1c4c09d8547024e1134015815f012e0b2a4ecca87262126462c68bac91ef197459694ba911300b409c809a910f0e1c9c64885ac0602d4a6b82f4805b1544016452b93221f4a1f7d1db254d00b694182652c160d14016860708e619f432d927a805b4f8cacb809b067e4a0c1c3836b2c1619fc33582cb04c20adc016847b07de02d41138049177a0bd4a2a88f7076a000a1f7c1790cfe582cbc981d72c06292a016c2cb054e0adc15c826905b60cfc17b877108ba0d1423d97bb2f6a10f4226839905ce1d8c13c91e913b200ac3ea8205044e00b402488850a4a068404e84fb229654ac443841d07de0a8c42b88bf1aa614ac2768aee910f224445f852b15c613b42758b0e910b2214444888710d6228441d8433047e47348098e6124314f8e94193a1859609849538b04a5070d0404d42bf8fda1e7a04dc55115b60afcb0583450136157c0be9383272e4e344e2c92f08ee4fe4a00409b857e026c9d0826501360afc9d08397081e19fcb9e8547131e147c7b693e30aa2089c28a82cb04c24a0c06c89c5002254bcabe91daa743154428a960b068a4e0c9ec93972b9a55f400885ef271a17fc23b927a857f156415f53358486099a15fd335057d4e36133938184a60b2a99acf6d068a181c33f93810cfa196cb05834508e649ea1eac8c119760f5461652778fda513a8cec7e70a750afe2a88adb013628841cb855114421ffc1a8840f0cfe089c15f865d0a4a4f2c3b183b52a4a080a162c2c52d1d0afe3ff960b0a4a4f2c083854726690a7615f82ca81370a74096809b12cf154456d409b81360a74021960b0cfe3e244b3507f8a8e12024b3d4d727b24e0c0e380432c0602cc044973d13120e5c207896713ce0b2a14ec5590aa20a743ff8ada853b026cb01960b0cfe19ac17882f329ae54ec785961b056e181c2ff826706d60d444cd8205043e2b6c134809d0a8e452ca95829d27420f6ca3c9276853b13b42758b0f15662bcc83f958107b60c7c14e514ba29613ac2768acca2972b2c2778c848137075c096809a9f033e047b5409b8aa20b2c0eb867f2c160d1404d839704c24e349c8973d0b3a0b1c1b493d901fa09e45829429026e00aa04dc2cb03ae582c33f938d27225cf42ce8ff9272e2d24a96809b058e4ab4a1886070825026e0928137068a095415a802b0136196c33e86071529409612996429b73098cb314a37a4160c549944a21946e46746dc8a21229536e6188830f22ad28de51b9025240e0c748a445a98f7616a260acc150b1a36e2a15d54b05e950a612c81590ae918be6a785e71262190c12d844b0c5d509e10b9692a3f74bac8fd538ba7164b7a607c5930b0a303a6dacdb507814676189830d062a467248bcd4f122d507e1319642a83b46dc24b90b0a837190c12d8266a8332f0c1bf8b22a81f11ec76d82669b772ef417647b18b2e36ea2efc7b10bbd4f0e26384c90f7a4f0aa03d19724160c7c994409b831e026a5e3c5850b262f1aa01c84909921a6422c40b194b202c2a00c4c716094fc658280d3126221229f5d4bf03a14fa670f84710ca115be37e81450ade14c29c0c7ed27294d567449380a4f749ec58242dba6aa0b6c90e85ed24312c1e27384d109d22c1a9f2c353075e1f4a9efc0d309994f6e8c9831f26294f4620682ec8d8318a43604aed95da2bca9e6d1a3060e4af2821c5f10ae1376e6e38dda88c3118482153afa75e11ac2369098a78f1514a8753c383da16ca7b4c9351ed13c460e38f109b7716346dd4aed95da2bc24dac78d0f2626d252bc4cd13c2295a9e0c849160923964728074916f2d2ca3f88b6a77f3b0c9045381a70213bc2758afca77b4f2c2924ea79d4e2ab29ddccd90b2e2f128ebd1d708f517463f385d0a77300d401f8ff0a6f74dec275974aa76b33542758cd2879732f466183cb178938e62c2859317ed342666c8cc319a659bc5e242e39c720b8a582cd0916093a867508e3ca767024c77153ad9a8a363c1f28bfaa7534ea49d684a924114eb646a935527594ebe83a8471268d4cd621c850e95db137c27b8aeca243363c6c584df1ae5352e99a852497bf138c6a54ae395c613bc5cb83211a212b8e558832115c52c168908b0509aa56ba0f3c1e70839160e2c18bdea743357c2778af097b31df43fe495ba7421f4a069c0d312b50f1e1e38bd8a75b08f460d883526224944b8e905aa7572ef447753a9a176306c88848b7916e0cfa9d3c7bd0c5d16763dd859c9b67343468a87051b651c4ea2c8690889f113c38953a586360c64b3c4e8fa81a0b1a4e9c9d31d1d4e8e66a84ef15ad4e86313869ea73f23ac43853998c2a15da9cac8df0f3d4ac690492b106124c525b1d51116c61b14a3b538f91ba0da29bfc1af22714de63dc972ea6ab0b6c2fd85f1268d4d3658184ef1b1d4d2eb669586a61f482c60d930ea0ef25fc6754ddf832615f2217d077085d041608296b2915722ac6ef5079867e149483c8b4aa66b07643ff5077a0ee48d418092d08b531f0c3e587cd0b51232632d88c88207040c1784c218c4a179a56dcadb18414cce77185888cc7198c9ff530b838e2872952d4cd2ee24cd42349346932319941db899111dd28165028d88a1cb129c24a930a9ac7334c6c4837b1a8532266b18c889f7b43947be4d639f7a358c1f68bea9f7b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x512c0a789ef135a15541108e99287a152c39e82c9083605341e281090852396481c82f50eda1fc450d82670c623b5c3e986851a2236c44e68bbb2882086460e8adf17c233fa688cbbb09ca139ca0b8d111b7e0dd473949ad9f6238b411089ef289650f40a785590ab60fe420682c908364bd42f196210baa06244d68266a56754dc2f15283ac16143a7d8ce2d01c23ec4716808d0116027408483910bc637e40bf501999a6330c6688c2f10c62f127d8c54b07220fe420685551c5a15640bf83f9033a02dc0078f7b0dca500c7d884589efb4d1423890729c733df480c46898c0a1bc43444c4d9d22100258acd1f162a48521e8cc4d07a22e9a4b6c96d1c72315c93d528187c22f228c6c14b058e4a9cb814ddb80aa50146ed510b9b1a2fecb568d86932b483c9899065132a4962724c77b150527e64fc8e4899d707dc0fa8cea9c5b15642aa92808cf71f0c3dc867a99d72ef431f43e787ce0f524f6d2ff231a06c488541098ab233ac110810913da05440fe81f305923b049e28e2d04cd228eabe88a293db147c0c049599dca01b423489f68837175c2e7864b08351cf697383898296099a084d283025a08846758109046e25642ac93c50b9e03844de873d03a607dc0c6928507120bd239ec325038a27b41774109a50633ac096851d044205842ac855502ee1444ade8e19278a17342e785d30212074c39e833f0ffe1e8c0c8897f1136365c3d292b1985e0b062728c34821302b411081c505820424b10892b235a27b43e087c90f360e447684ceba50604b47b145f399ba48dc2f9923899bb17c42f685eb2475336e824901f0612426a5e6cbcd0b2633aa63fd6d71f252f1e66d8cdc9323264463f4bc3978e2f0a951d2a322711da6abe9431050a1da42bd52a997f6165c6c752a3a6da128c9ae4d0589b63412941c5590aaa152c94080e11d9a3decb6b9402a503088493fd4131ef549ee5fc8d430a7635fa93ac67f1eda4e52789cf131e35114e2ea8452a3b7181c7ea5127853643127a3c67f2c163c2ca154ee5a5463d1c77250ed8c0e3c2a7a3cf472545321e64584eb190d438e7348f1b2f3542e67ea8688977308fcb998bb89ccf12747338c849e8700347f34d97a4164acc8cb8f1f26491a26b5b8def0d113576634858b18e1356e33f941719124c9a662c58d1b6d30466df8d5f190a36dc60997150a752fc691991bf060e4b3a5e1cc110b1a338a10bc58d09aa365a086c10d042d1b3e0868f43041e2bc2217c42f094a257a247c8990b5e356c44c86cf17e2123c6ae47af99ae1ebc44c8bc3091e331283cc28d21d940b6426928127953efe1a983be9e87043410b8b6e9dc72abc25848b7916e26fc83c4da7851a49fa5b6cf4320c92d7637e8b5c90d3129c7f7481590d22052577d275223529168169072827b155c2ac8345027a3efc724878d0f260e5c20786df012e2db416549f98dbe40aa09ec551027924fe25484a51b4d04f62ac8fbf072e56a4132847b0cfe00b43cb87910c4a0b2c13083450a8e5034522845b001e006400d89f9131e04f40e4893e93f327e42924a45859656a452297ba93f356a4132847b0f2e1e4431282611f7e116c00c815915de1f2c32b8369091627e2577c26508f656a43cb87910c4a116c00d801904c22bbc3618ac30a1e3b8ca375077a14e0c7c893495f92be4ac27bed0e31ef940ae7b687191e69291634e92a707ea2a845618a449fab3db4b0596a90e322a827dfc67f0de219fc1c9802d07e615441308bdfaf762c12576caed2b4213dc5ef4205840a0744a7c4dc39ebe1294bb54daf8642224210bc2171b5d034e5d980d294074f445014d9d816a010c9854c21938230825cacc2d290e30d209ec1c302792db60f2860511fe14042f38b950fa64ec438b8d9c8e271c4c29248b78a8e22da5acc139115e2d2a38ac65916b227020f2c71503c92a8e5518b2896b72d6c5b64ce5a5e20c24954497f92fe41da60bc473099130465e38bc898171eec9d3497f92fe161467247b18f62304460b858b18153076a8d8c1d0b26370a7d9c5910b2e2f2251bd41919ad0c469c58a3706220c3491a4fa788964202049c09321013e366068c1297d32fac2c28be880eb1864004807499e74edc2f748a994424f649c146dd91521b724f9c9f3131128366798a0c9f0355145104f7bad8e4dea3d8c5930f613c7625590b88cc31ee478e43e987d23eca227c699089d09f63ee93f281a3034413e40eb83ea03aa24dc0d909350b1633082c4972b08d45ca419980320662190c37706413dae10e8f7a864708741914f618a3e3e9a36ec70d0db913e62c784f894d308cc5344a6b846e29aa4b2c3df12c93c763e2902a8f9b1f3478e4e8f86e63d82344d5f72a861fc460046878d0e1a244194d5394424e5c9c144e185ca353c1b388ff09c133ce1bf8cf29a4311349ef4bd79f023e347b54b2daed24042100c0df04012bbe1658e8f08f50f9e1f388c1079e2f5a571cff903f634e2543c25313cd165661c8ba10b2a30d2069cfbf01a63df2525c261254e0b2a4e2c0111fa924fe1cb88dd127e080a444d28b0fa50fa61ed83cf07d23482092c137024a00aa443c2a12d711c4e0e9818d0326143a069d0e31f7d026e04d83e707ba317a04dcbad07b62faa016c5590aa200b204bc26508f500b6b058345138a2224016809b0cfe221cb9e8097068a) (ReplayFast.packedGroup 6 0x3c7422e80db086a151c2888fd500da3b9466e8230918b034c07196d72c1e01147038e44878753a42968dd31ef50a9613082c9067e0f141c9838705ee0dac1e18097054a01547b183ff0aa2231484290e31936374a462c67f01b65c5ca3f95c50f6236aca0b8960854b117419f83c505ee0274022948d143204fc2a882a5118a374c37287c51f152316047851113910a9633f80d301b65c5c3e395c51cce20741088415111e2154462896119d65cec1528cdd27c12316a0b84ab113108c6522973b2e8608c2349c6751acd0f0e19f82f7078601547b186931ef6374cb8b908519351a4e7b18055164e1a4c33f80db044a5dfca338bf30f7239a44df8fc90b9a10ec28888c5139a25845228c2519ba32fcba190c70362455265fd7391fdd30969b084a1227d231633f8f1d1e5d0f0e17b8693067e011421d83c3291a17347bd8dd32e2e1f14047911e8d2719fc06d8e13139a309425289608787519c3de8dd30f721f5433f82f701b6011421d948d1d1617a42e685111cd20f0c9ff8cbf03421a4c46289cd148a340c80f97610461340eba190491c624012675c49326c12916813926d23aa5dec93148c5948a3cba349c8c50d2631de27396bc98eb075c8468bd70ec22f0a62dc02105ce54ba613c5451db9231664584d518ed1a4e6138c4718ea314c6468c810dfe1a4c2c588c492b30d444ac4c41952605744acc18b0405079e62d85b904221f8c0f38c408d6325644fb8ee50d6201b2662ce230ca2387c8f886b18c26014c0398cdd0d611c063808e4a8b8b27dc77285c500d9330e0698d6c93ff38d44ff8aba997f377c7894c5b98c2136c62d49ff96224a2c4ff828290e727dc772806d2ef621ca118d01f2466455491491e7245e47dc0188230984b4d14612921a997b5a8c6304c15a4664dc49b290931cba4b3a607cc0f182930367c68c0d198926462c9899087cf151422a43d191820f9c1e883d4996f00c47cd46898d123042659c0d316fe13ac5be42178b26085a3b7c9a30ede1f4a632d5c718c91fde21180530fed2c2e3cb867e8d7f342c585453d8a7a18a435f87189923504cb6489f0985f30bc6488cd5197a5194661479d8f7a1f143ce4ca5a90e318260ec0db139a28bc5e6cbcd241d2ed6b478bb50f0d1be63f6879c8d8b36ec9cb86c50bba1be21e5c62508b10f1e549957708b50b3e1e582cf07ba0f1a3adc75b2a9d104ebc793b308252f4623884651e863a8a5e6d06526565dec98c4bb3ac4229b42ee810287730624164962083f307e41dc8ef4948b2ecc45d828d14892ece23284711e05291681b8467252d286e4c392d724760c1c8e34a119d2e4d224fcd217051a4a324dec14d0ffe26f24f5c23300c600aa4ded44907a90e562558394932b501c92a896120c25d04905497da4620a3494f4961a12648cc9a9977b26d9256e7aa8471265524deb4b94111261200e0138db48e7b0a6c808463f848619b44e087970f222a8415e895a8b2b0cb46d2441b804e237c84642c1829a30d42ca94411859088604a8bbd076a34720c5c095076a566494241099992510467340d38ab615640698e2d015602b409681092a9224da084c0d3021238b404e812d05ae03840bf8193031a156c2a5838d0316582c2878525205619fa0c5c0d3025a38b40708109013a0b5c0bb91ad04c208841c689bd072236ec05582c904fe05fc2ac826506d615540b0818b05822eec20d84ab094a4d1495f91a51e3e486a20dc7a51f550b064ca84ab1b2d062e2aa80d3025a04241108f7503160b021a5d579182504c65fd84eb17f1034e069840f044205441c6944b0262391471642cfae4a2f920cac3192b6105f6bae8a4482eb0a2414b9290829b2ecc71c4133a2ea4822069c0d3026605d40a68027287a3a644f785550ab2152c1108a3506821cf450d41758722034e0a680d3044214840be855b0aaa1564716819502ea18c44dc8d5319ae330c6178cd3178a32cc1f08eb282eb05d4098817d04ce090c3368e44832b053406985210a2a05f42ad85550ab2152c08481951372354c16781f70f8210343e483d50afe1e7c4be8f3e859f034c09882211c5a05d4722419584ce052c709418bae8e29349d2830119d610a2069c1091c5a027416b855b0aaa15642a5814d0442034c4f7943d2dae1cf4164818b083627ac97a82ad2d0a54a49da418badae027416b82c91532106c97a82ad09ca2eda069c221021238b40a6854b0ab215542ad8177032a027416b89b106d6058413280e1059228641308183059e034c0c58dbb076a4bd40ce95f71f5240644ca910b0d4a3d020c5c183031606745e8834b100608346c88d4918e2363c6818ca51a5a2b7c35295348317062c6cb42cf859e33ac98b4453a8063dea167ca11276a5a14add809d05ae1ffc90a89f9132a1a946368d2919fe0b3c4b04195813a0b5c4d8836b04ca03841648a192e8e034c0ca8cbf09e22eda0cace130ec606545e6863f077a21bca768452979b4c5c508c763077a53b47bd49ad9f662f321b6c36d06f63452344d4411ab1053671680e1029a04cc1fc840d1eb910a6214904708d64102214c47108da4af20a7ca11196d05367d8814f135a156c2aa944b029a3a642a586890cfe582c81c414f9f62156c2ac944b029e26b42aa943d1d3227bc110854b2a921cf4164841b0852286e37990811ef510a67d885590ab6)) (q (ReplayFast.packedGroup 6 0x2734a0b847b0f160b9c0ce87b1091d0b9e3f882f31bc2175c05c90e485830534ba3867f01b61b64160426d829a5d1c33f82db030609b461582878aa22732136c14d2e8e19fc04e80db0db230dc61c8ba1185a0a1c3538d3083cf19fc024819b0ffe079c1c7826105920384549814d013a0dac06d826d05b65d1c17389ad05821ebc4a695bb0db10b9e0a697470aa20b9a1e1cf9d2c410b9e0a6809d185e12244a68c9684db053402280b7011a022c1dd826d135a0b040848675264d09b602280b7011a3b34b6b814d013a1544617940309a20b9c61841e783361ffc02481e706d6034c1308397029a5d1c13685571a1109b6b6b855d0a923074244845483cf012402280d32dae583c05b808b072e28642a4815e83371004024c38700920c940f3819b043a324c45787a32c160bd20cdc04903ce09b431c82c904c20c941c394e90786210c7b68055164e14b411b860708e619f47858f4711be5c446e9865b298e004c0838e6703362f5ca998493095a2edc88943c3870e012419281e70a5a09b431c94e900aa2894164838701a60f0c5a58dd31ece1622512c6070876004c7a34a0f9ca63dea4ffc3e12b89274627588b692fb350c1f08bf892b713ac65248b598da1a462758c6a84db079c2968049064a0e1c34888b52dae583cb058f6d28aa0bd4164953b1eb20f0421c8045119210ac1368f7a916f164c5d748b5a9d2079a348c1e7009218e619287a28b0713c45444533a4a25d0c82d42e792b63b120e7c21d039d079e0248325070e09840f3821d039e038411b821d177a40c4173806113362d6417a832188e6173c9e241e780920c941648387072609840f386390d2222d41c9838706d6034c2b2853307862eec06994f90cfe25f4abe8e930b06100c6438415208a3ff404b8891064230fa348c055164e19fc164832507260bdc1b5869108ba11ecb2d8511116e100c4df97170afa57144bec7b113a2356a45bc67f064a08dc06d8e67019e420417493fb0b061ec44ca46918cfe034c60e8e1317aa1f2c6e996c68c7301241648387072609840f380e30c720c9434888b588e6210e2a388b68db32db436c80512e864efa348c04905920e1c1c9826103ce038c31c80d30aca14cc29c8e45008a149231cc67f064a0e1c17b80d307ce307423d96d70a8e10dc5078e4487cf384c76697172d8d079e192822503ce0f9c0e7c055039d0f9e19281e7044a08dc0708bbd20620f9c001819105ea173c5ac855127890f9e11b8225177a40c4173cd2f2e210a1e92b906326ea48320f3c32506d60a1c0f3977f1f32032c45a41e787ce15447cc80c92efe089433f823705ee30747098f2f0c7209fc17389f10a2215140f3829717e61a445e88ae883cf034c81481e718f918e633f977f01a6100c8148c7d0a8a079a1f3c67f05ee29ec2a88c1c850f03844ff855105ee0c944be843d2dae0dac0698a2f07ce210c05b94ed008a3dd48148cbd18fa1f7c31c82870a8a31724bed6d7044a034c4be96d7044a19fc0698c1d1c2601147228545141d27fe19282f713fe28942a884898cfe036c42180b7008a0b6cba389cd24b2122490782df20c92896b6b88b58aa20f9a22bc8b508ad27feb6b82250cfe034c53d8c1d12fb153423d8a0f1f4925b603684711dc92316238906e8d231a44238846520f51a469a88467212114f629e84711fa514f69ab84672131041608284712036524c81a410592fa4db2080c5dd27f9025e27284e71909012613082c9067e0e4c1c380970092040423981050a4a14f4764839e820b11cc16d833f07e656ec1fb960f2dae038422e80d329d214b417b80db0a4a151c29e815f1d92286408288491cce3b8c24484ab13f11a2625584ad0b57436c8638fef142e5d0a080c04929d2025c06983c302020154024833f07ee53a41e2839306d614449db8bbb0b56226460887e709ce49ec63545ab8b5604c44b689908b57139c2728c108203034c19f804929d2025c15283c28093025c13082c9067e0e4c1c382f7009204042398f630d121fc433f860b07fe01542d585248d130154593822528ce15343dc8e371cd217547e445ab8a7a16ac1ff89bf1e3639d49204101867e0bdc2a8847305b61fc407180e1013a117433f80d301b614942a3810113fe21cc7d78f1b0f621a44344941690e701840af4689878a3c6c3d884eb0d111a4684992332e8649aa244d25f24365d0c8394231955e48ca024c097067e034c118848900920f0c02a8b27044a376c64885331d05122619f82311ec60ffc04b83c509121a422d5c0db28fe1ec49518cdd1e3a424c91985ab24d51a4633f839306d6034c2b285110a4e55f43d88bbb1b56505c60a936c89135dfc6134231867e025c15282c9070e034c11883c387262a12152c045278a52342e594c1143108c607180e128ce1ef411882a5099626fc1e1948d038a003c78d93fd0baa50821e1c0e301c2034c50c80030a722be2152ca2d291a003c1f34231808a4f14a4685cb0a8a38aa04bc261067e0f141c9838705ee0dac06980db054a0fdc29694e91ba653e41e1845d012e23149bb80550f8e571473384151122207c45f8231210a122428893b689131224348807b0b8a1ac443989f700da0514ab9822d02de03bc3fb49618d4a2892118c0d329f20f14ae28415111e215473380db086a151c7ea823104d23c74a4c89608463) (q (ReplayFast.packedGroup 6 0x106c54e86070ec63b4c6a58c74840b5cf42ce960b06d208145079432840b0bcc9e580132f8e14920f3c09b054a30d20a9c79d1ef610ac4df840302a622d204dc09b05ce0aaa084d4e900c9041e024800704c20b2403294e906d6079c084824701a6015410297b11eda582c33583c5054a041c27584d3068e26945f68c0311321fa4a9982870c0e250a1a3c0a70b2642ac89e831f2185041e1e280552f62034c10282a51eda582c3c88b27020e0d2c59789a117d6105444888bf068e0d2c23d8589087a112405c8c071542051437b8530850f12b4252907728f5041e06980a7020e2dbc08890ab094a16348538d570a22228a083c0a701a608147b6960b0cd60f1420a8891112a223c40f882710aa4e6c3e787c7172e25dc13485750fce178c29d8b91114616042428943020e0a1a1a3c607064319f432d9288854b0a94171c4eb116e256a152c0d3175a317c59f8c85054a04443f384ad2e561e02123c0071ec60124003826103ce0194a74810905c60fe43b18b2726ee034c06d812f073e091c6ec87c72b8a01b47728cdd08e627dc35885c514921b542b5957885c7091c73342a581a6317c59f85d11909091e418839f08e6374a084c3c500aa2c9c1b5826f178e555c2ba82472c163db415283f90ec6042415542a5979213ac5e54109878a0a94275859302110a966638ce70fce14ec1528ce285572e845ca859318690a964518581090a250c28682878c0e373a123cbc72aae11741b580db0d1204245ca867509d62f2405385aa83cf001c03294e9078a01541b580d303ce5ec41028bbb082a224444a881f104e091c09888b5014e4e6c659424781a6025c27384e518262e5c053939a83cf012403294e9276a066e2738d3682a725b404b412fa84a5edc6ea4105a05a1492062d20f2e864962032c0070092019406281cf029a041433f8c2b025e129c0f3412f8592073c0a68261020a19fc615812f019e505c27289cd182e26fc201847301b627444ca412fa82e399cae284ab250d041633f814d06d626b40828fc108e6054a082c14d135a55842738d08818b19fc0e7814d018a30ac0829747050d04160e7814d2efe19fc6158551139a309c53d40c5aefe073c0a680c52e8e154492340c5839e05342a8977f039e309c33f8a7b18390196003804900c9030e39c86bf225d01967b18400800f0124069800700ca098406180c5072e1faca27810510460634b9e8b4c820b1e8c2ce973d1eda181c87340c5804e038405580ad043a237450c899b031a1e8c2ce960b2db9030e07082c9000e019467480ab015a087404e8049038a0fd47d795bb018a0e3c6dd81050186087406980db05c614e452088728187155c10e8c2f1c262c84061899f0a4904160828435033504163f58ce91c320a943db86e51ef50316069839711ba0d440a3826f048e0aac135834680cb001c10e809d0092098416480e1018a04bc1c781050ffe019419081912b7609342ab8c2e86430874070810500ca1ffc04e8bb3055a09346fd8c2e849b5d1c7ba904c820b36ec08181910ece2ecc1e0406580ca29b40c895ba80cb1ffc10e812f1996009c070867f015a0274706882303e624ec0c9806512fe11cc6178105012d068e126843a82a719fc06d9561174a2f32097c02701c202ac056821d01a60e5c46e8a19133624ecb80812f277a087454983690e221c4a097c12f06424a12097c0d315260da43dd94670c210316164800700920dac062838f025e4c5c06281c501c2054c71a96af153d054e1fd81c514fa054c72593fd0f721f142159443027f155c7bd412f81c2087409f812f0206173c0cd413fac4217340cd412f8e360384097813f07f607141e2867f01a6036c53e81531c964ff43dc87c50856510c5e386511ef61f1cae284730422331420a80310f6903161fd80e1025e0f1405580ad01a60e5c46e85db0bc2174c2f287ad018a25143dc87c50856510c73387492b8a298c54d8a810cee54e20cdc5572789001e024819b0346001c1c782c901c603843f5960f29d2114c0818a032c161e72229c0d301c6114cb078455011612243b194492a762992244c19f0ec2423222ac7ff2c1e5b5c07180e101a628645d9815f137a29dcba393b488a7011405b8e450a922c42003c1a3033601240698261059203840718397000e0d4450c800729d2034c1cb8351136202dc0228bbd277a067417584530a8e3dec61186e488a70674a8743c3a90e13ac66442e7a502331a0f3d3db2411001e069839715261ffc1a1877101b65b5c0f382db29d2159422e847b000e3e7c4de400785822abc8f6800724210b06299920883cf1ffc0698ecd29d2159460b8bc68347066c02481a3071e0fe43b182c901c2038c0f381030fd6582c3cd41e781c20fe43b18a9d2d5e5f0c0458e4b0e721facb6b915b29d2155c2a484528347066c02480d304c20b2407080e307f20e5c3b1923f15260b043cb953b2d76392c3e581a307f2149402281e68583034c1cb8a9329d2159454983f90ec65b5c0f38011008a11ec1e194252d75079ea4681e684db0234a7641e7816e0234be1419b809205340cd81e72c1e09b41c7874705e20bb4501876704c20b244c096af1eb2011416d85530f62501c160426d8cfe583c024814d0336079c04e836b01a60e5c9c3835114320b2407080e30316391402282db2e8e09b4a7c82c11856) (ReplayFast.packedGroup 6 0x68413192d523f200ac825804f257202bc0e08a6d055a49cc1448261255e0cec3d28edb18524b142d1837716691e9682f904d023f1c3489540afa096098c96a9181022e05a413092ae8057013c13192d502c200ac8c087ff015e06848258117a3f2045cbca40af81a602d2015c0d31e2e010c057811f008608cc78b821b0382278c65a802a823f034c08f82a0809f013c1c2c0d30595013e13092af04c64b548fc904b078a17c41c59181067a14641898169107a20ec30c887913b64b1431680631db61f6c1a18459169e0e041c2845d0dfa1f8c6f48077009e33b499047a1839a030c83e479f81a6313a1c5c1cd016a47e40e68f1701860bdc4c6879e82570e2c095407d80fe01f496389e524e51e7e28f92c08f3b037c4b4478b81be412a08bc817022d1e0618c85c08ecf009c3f586410c8a344a3afca5727fd1d760fa818d129d05d60ba931a8e93580c17947398ec658da258d3eb03ad126612b82c682eb12c40ba87a505120a5c24c929c8e23095416546dd85961b6615d8266824b07540c7812483bb07741cb46c58f961f44b9e8f3506151ac66338ac709c631b22b5cb35186e15ac61646a794e640ba349c19d1c9636f4101468987ba0f6c27f4135826a24cc74646398f821f243cf461186ba4eaa0ecc1d92afa54622f2c4711081114ebc286a508a6449a2e8d6850b8b50cc51745ab9d8e151c8eb44ff89fe2c7c0698ab70ab215545d484f3175915d612997ba8a133a0436e44ff8a1213fa299c75d0ebe005c6e5453184221bf41bf96148a1315445d485090aa62ec2284c545175616e45d344ff975a13ac5d7448f9b0e521c6a244898cb6315222ad4050135114e14b978485830bdc16090112422472c9ce80511bc50b0655793150bf60b02081c351020510be8fe8ee72201106e5aa925e882b5ac41b186bd0bcd0f9ea908888878f4284857828d21390f0e1bc881c8713385c492434781a6443c29a8373068e282467d434781a6443c1b98cef1a0a33f2193c6f10f6d0c2e3de87a085cf56ac1c442e38fa60d4c4e3423d807208f2167c30b1e710aae29c8872854b31b456384f718d5093609d8bfe801b422c0068fea839f2bdc5738aeb15f62c0a09fcda9165a0a547c8412f89fe312a093c6770d2503ee92c92ab2625030e06980fa8137011c1c78393000e026c093812f00aa099433f960b1eda4e5c061943502ca034c4c785530a92155c22c8e13059e4ed44af84a921e104be00380470136049c33f973d29d21faca278e57085604fa093c38f0726034c94c8b2700aa0b2433f960b0f2e4e5ca338109043a555c4d480e52de64ecc5508b8b04ca147c23d927e8213271495940c38c0e106a04dc265024e1e8c084809b008e04bc10e80e50e8e030a097c00702120704055809d043a0b24093809b008e0e3c1c980e10d8a2ecc156824d0aae10bc6174127800e04240e681ce8213011c1c980070136155c08481270f460534ba389cd15dd049e20083f90ec65eda084c0d307263722083c7e10211026e28f8006808f099404d800701a6049c593805504c20b241cb812f0cfe582c023821d2aae26a467480e5019254dca6b93d915260f1c28f8ff2808f026c097960b0cfe049c0698397000e0b241308055164e2714a9b804728664f642ce8368808f0b2406989c52a6e19fca748f6d072e01543cb85e3020e57340238589017217bc23d9680825f026c0038055164e04bc10e89a901ca03241528125804e0492152c09b025e087407280c900aa2c9c4d4812701a60e5c0038261054a50941b4823702490a96593826101a60e5c10e80e501920fec70e87ad024904be003809b024e098416480d3072e04bc15289c5068601543d187f1029a147cba393a908060a0cb72827f0cca3efc3e942a581a62c9ca3387a30f7605341b495cd008e3f02097c0d32ace0fe43b18261164e04bcae68047073d04ee2cb858b17ed049e003809b066201540b282a506620b24193867f11ee049c5eb851f1b85049e0938331004e04ec4958f99064e015433f814906d60aac143845d05ce0b8c5db42e79ebe4c3a155d60b004e181c33e865b2512399a152c09b039f001c07cc51f073d026e07c81cf004e001c02180d31b92252c05580d30136286207cc26501f10a1e04b88b481f3001c09c800700860e1c07c8205129619fc29680d32dae02dc04497df1ef6038c83f4247951213ac5db4205a9d219fa07cc0070272001c07180e101f2252c50c838701a65b5c0af8547000e0e1c06980e301c203e44a58a192dae057c0e7820505ee14e41f387a318390816003894b070e08940708a1901f204e406996d70a8a057a0f3c51f08f5073e00380d3039a0cc46e441b5894e48ca084c7e51915001e1328006820f0fe49f285e2813723741cb4065a90e2eea024c6030875001e003810700ca0b241308049021253a40e78055164e026c069836b2e7a06d40f387ff0a8e04142398dd32b8a54cca4341e797860f0a0dac59d0ec215fc284908d205a375204dd4e908ba0dac04d4153986a339c6638bc9233a338a04dc1cf0136036c0f38153280e12b45158f6482a72f240538f65036a44647a890ce8213001c083806505920984024810917763dec1b58153039e015410294872e7a10ac4df865b286619f446086071ebd08161b581cf02a63db402a8b2701a65cf40f38205072e)))) (q (q (ReplayFast.packedGroup 6 0x5942a385570b3a034c05c9433286a3c2c42686070a4a0b2477f8019138a5b6c12f40b9813605942a8845d059252ec05c81092c16154401386070a3e091c19083410f39091e28f8fc314422f0a084cf5f2a662eda05cc09b02ca034c1888bd70ad60d0428f8247261d02be06482c9280a0f5409a85570f2e15443c8877101a611742a382670c4e15e4057851f0a2a079c6dc93b72aae162405c8aa106b6042417b8a950a1a184455791f28c23485c99d8ea9268514362528c0f095a35ea057c1350f2e0f542ab80c9280a0b242bc879104ce189c5938f630a1a51bc0574579a3b6503a057c5790c0e43b4bb38a6b015d15e66dc8525085621343e583648a1b1e443cb82670c4e0b244a989bf281e11ec05c8aa106b602be05785e289834164184903c87ab1154064c3d501921e946fd43d589820f54b0586070cfa17841908437291a04d42ab85472c163db41338797048618fc336871906be2862064c4c107aa582c303867d0bc20c8421b948d0f2e04d4064833104ce18fc3e681e681930f5426083f72c1e154406994f905ee582c303867d0bc20c8421b948d026a19ac22e80c9081e3d1c2ab866d078a02743b880db0a1a20e42bc8fcd2ede38122bcc66d0be223c4ba1883b1c1e4e7c6f2450dab8a1c4c3f1875a81930f5476484c107ee583c1f9960b0f2e032438b809b2071032621b80b70192181ca4696a90aa2155c85c80e3143218441ab833c89830f5404e84c10a1a0cc416b80068a1b13041ea809d0136241c16b44c18a8e04d41ea84c1081a0fcc133879101a6038407187a12c360b242928e410d264a0a260c13504ce151c09a847b048619b411983d52c163db4bde85570f2e1e4403194570f5e5f6472b84c10a4a2a848f485790a1a0d6c81887b5867a178a3d7d457019e10ac9d88df101c602ac05681c514d10f5634586390aa204d42ab973d0f5e151cb0582c92a76009c22e87b51ba60c8421597df089a181c2f7843907aa010c788947087ab0d04510832319ae0f543ed84a5155e482a3edc9d925b11ed6a2b81e70f151ebe345813504cd1c4e733947b2b891a2e31c809a8a7f3dbc8fd42c196920f547b7856a826b11dc29f87bb0f721f043f587970fda582c2ff8f0b004e0c84345804708ba151c23c85ff1e164fe4b058f6d04c6038407182c90f5e04d4401944912960d040824135804e0b0405580ad0e2604d47b4879c8583034c06d960f048e143c292810b1b921e7c16047af8b02252c3c5c3410f151a2e0238055164e098ca1983671d1a1e7229fc5ff0aa2582c43a85e124ea0c8429f8649280a270437b87ae8a7f192413287b52c1617fc43a85e1064249d49fc85510cd6281c318868b039a3d8429f468b88220f1406994f90fb6085e60682170d162f845f447db8f3e3c923dbc81b09d6204210bc21718191ed62ff864910ea270437b960b0bc20c8493a85510f5f0f1431880d30f8e57142ec875a8f5b17e436b47a5881e026a3cfc0d30f8e57141bf875a8f3b3e045e3478b94422f1a3c1c40f1bf51c7e38f8299052e433a38fd259052a436a35dc6a524051aa697786a525d918f610896148ad7335c61a856b1865125e4fa9432870705cc33987df0d1a0f5c3aa84970e3e0e0a2d1c7bb0a330cac1b144a184e609e417087cb0f8a5aea24bc7550fbe564c47689110d521c8c3c1438b8bce23fc06843819622273a1bbc9b1011a0d445b142d59a9235044918be4855b196453f42738042004413c89e6849f1f6c0a5411d8626047203bc51902d201da08bc6011e8901de4878076818718542f8803300a218f447382cb0c324f7203ec031145100ae015924b00fa4b54061904b08e2014408b90fd01be5b3c403886b05aa398208bc02b2496412c8fc807d25aa11c42f880c3022e0b544204117a09647e4015924b00fa4b5401980510be2030c35282cb25ae0a9c127884710d6229430c88a111c61084ada92c12fba4b12061c0c3258201f496a811708e2412a08bc51f23f24604015924b00fa4b542f88f17209601446f48007255d01f603e80c3258101f628f807c81871294968407d8186045c963904b00fa4b043018475278a125c87e411781863c5c825807d2582180c23a93c5087643f400a86bb095e4b5a03ec02b249601448fc91810bfa11b46f4807c81874b148fc91810056492c13292af209605a41898467132639f440385f70fea4b5cab493f9258d01f613292ae805700ac13192d4805700ac15a9273054e47e42f8904b04c24abc1648253018643f403e828b047a20d441b884b114e09cc2de84710c7a1c6c3ce40c380560b2413092af20960ad493991f9022e4604061828907164ae2061c02b056a412c13092af0592045c8c0825304aa49cc153823323f23c5c770838b106a0cec9c1884b185a244cb2a92c7166a023c48480c2822f47e40b483132bd6045a061c17b0f3d013e2f88ee108d2265a015c02b21fa47e4027828b24e626fc96384a125a1013e825802b21fa030c8fc826325aa592c02740c380561e2c87e40af84c20cf2027d2c509521f6c0a58473258100ae027802b04c20cea015c02b2096098c96a91f91e2e013c15683772f2a20dc453883b10f220f430c88350fea00cc95c85f10186460405795b5258a098476d92af068605a459a83e107010dde17b87ff0187030c44342ad809e0ab41309382855b) (q (ReplayFast.packedGroup 6 0x37743368eab0c2a0014aed80510f06085c22e87d103fe036c039880f11d2389c75789530cfe212445d418185ae11e40fe81ef115e00140c082170aae230445b48c7941a2d6c5c448c1881e1eda45bc2d71bce22dc4a98f2109263c9245bc8af000a397c0188f2908ba19b4ad48f2b01b617ac4b04783916e0f5c17b878286ef0b5c23c83769177032441cc6f1178d0dde457800508ba19b445d837705ee56a406d8839118219b430a85f111e25d0c41b8e251c1123067e397411c0922ee45782d72b5219fc28e80c8916f11e416b481b895e38223d2c7a52bb22a8a278c81b27890dbe278836e85af0b5c457d4052b5122ae0b4807085af027400282d6888f575422348a58e4638a2148c291052e0a248b74291a2aa0a448a2481d903a5cfa451d46124b122662ee848c9113059c0b193d68103013404087f2910f221c0d981b12231221e9bf932490f3082cb044873836606bc89e43bb88e20eea426c77d237d1836ba484710c19210e73b894d2861207640e82971b4d20768ee82912411137e26f8d288e7b3f6439e901e9037173424642b38d1a0aca299c533135520262fb88b9116220fc47a88090481205e4f28ee480eb00f41ce95b100ea20f2404c6772ead01c6ad8800900e1200e24a84ab26b9125e01384968717008c1c547af88e6309a35fc1ff0d7d1b3e00e87ae8d2f0014480410d8d9e16b408646618f921982068c69701a11f960e3800513ad086610c85ad29f2034ca13419980220662270c23709c11f6e17b92928f9b010c78847c1843a24f23d7c00f1a411eb64558e46890f13bc26b8d6e879f0f3ca4d4283939e0a0a049c48d0126121a1a5c34b09d6134c6014491894e1294248935e89bf348c26f8d268f4b081c104820b15551e8645d8f311e651e766808aa909ea2042232c46525e6119c82a446588ca11c482841498042316c0a4952e8e271844730470787c23dc2349c2c90d25011e02382668d3f02bc2b24693aa7626fc78586070b111a2e59383648b5316a438385648a9b1fb42a68c008caf582c9fc892f085518fe40884f110350a3e86291e5051e5e0a31cc6570d3d1366b2b84d88c4f44845008da309e2367a306d00308d63fea2f0cc571b121fa46a345bb9a8613dc6a245b7851a49f22bcc31f268d14362eb85cb29ce1bd211ec5790a1a11e411e44a381a615549aa423d894608f428686030876003c80384671d123dec8d880cf0c4211642a48c7885a74fec4a1423d8a1a401c301843b001e08f402991b10c423e1c22c423d8a1a401c76090b101be180c21d801322ae4ddc03988071012212c41b8f09238e08f42db85bb0bc25c3417b860d22e203d465c82d3073200acb0582f28c1b14343018f0a8bc30a2c7859170847b3c248e3823d051643b48b844a38a1a180c21d8011001e455c76090b1200e178431391c71e1220d43fa85450aa656ac3258189094646c430691b700a63c1a313c50d0c06154c7b6864a8bc31434301843b001e17848d886212841178623390068a1b401c28690b10bc2471c4a986268bc347142f5850d216200bc23880df0d4a29248d884730c72455a286d1c50a1a17843528607238d178602286a50bc2471a286d1c50c7e14348ab82670be20114345845d08e646c45e08f7f01b6238c05987f5011e396c25d91b68a1b0984286468b9c32471c9e285cd22ae231c14691708c7f471431f847118d918fe31f8473236118fe8e2804f22ad143628691568c731a9414c8c6c8c4f0274a0e450d8a1a469c31c80450c4e1a948e386070bc338644a9867f2c1619f406485510bc2580c9f84627a2c617c431885e5054e189a30bc4710be200cc02896a70c2e3bda31cc50d234e42c4a0e84af12a6471a313c2671cfe001c1654617906e13bc5d1461180a217c40198471108e21ac30c88e300e613bc2d2458385f600aa2bcd1a70a1b12948e044818902165c2c88bf8890342946c543bb81be3e6a1bbc66d0486103c6fd826686ab264427f405d82964a9c02e918c82eb05d405a41c1976e160cb42417582ea0704674867e82eb073402180b3011e00146ce81fb1f12071c09681390a3e07042a985b302ea1ef4af741c1a6aa26240e38005025a07046ce81fb0a8e12042ab8551008602cc0478f890272073428f850d02ea0ddc1aa83bb17bd14362ab81cd0a4200b2263d67b02960d8a0bad06b02ea417a1f4c6af0f5a1dec8c143d58d925f7a1e4c15906c10b7e5b28b38800b001410bc7c128ce56a2002d5a90a3e001404e8cb11bf219b412187c90fa207dc20880db01a60f5433583e9078a0734bec83c929f210ac2c082f70662099c318821705be37fa1f4c5210f921f0430b43d5ab46036c04e851f196237e400285210cda1f243e081f70f3638cc1ea83e905be38221f4c51f094e00121ebd3350cd90f5620683e913a50f26ad181f7039a178a190cf5325ca4b7c3bc92e2862318144da41058bfe37bc082864a858b0fa41628ccd18720f2466042c58ee241341eb83e31975091e26382c5099104d615a8266820b1d1439b8e648173032409a868b020a0154a3780b8826b1a2c084c1350a8e091c1a0810904cd091e06480552e7a009c0678dd3109211341a080b9090a39ea084d45703cd02e609a80b904cd04162a389530192034c7658055020a14544e28cf2820b0b2408240b9815e18e404d8f6d0192) (ReplayFast.packedGroup 6 0x50c435e83f705e600841778fb9192a12c40f68f3706ee0d6c16382ca853b0c2c35e83f707ea0bcc17780210f2a1e3c31e835305c60f9c14e86ed13a118f635e830b07ee0fd417782f302aa18f418583f50d7a0fdc179802105de055439c897f04fe08dc3768e5084ff0adc13f473986160fd47dc86bd07ee12c40f682f305de0554674863d0f964f0231ec377057a0d9a185c6ed061618f21e7cd7f079e349a185d4d319d21af411b830b29ae1ce47c4801300860b2c69782b504f6179c42f82f11ff20994605935508962c123a4c60d149a0c64ba3430ba9a61af47dc8d2f061602347c4827f00260ad417a8e8706520d9a185c30b29a61af43a486bd136e221232dc78d0f26146c3c186052d51146e28d87990c7b14840eb451b8a42196c28d8e570f9610ac06986f70dc61b2c674875f195a1f1cae2837b0c791d7e72b842b1071196e7b686050f32296435b86e319d20b2c95682530e32151c9aa451b8d6e1f2c3cc80272f2633e4280865b0c52146c3af81d68f8303843e048ff9ba613e2444c2a7028e23fa0b9c1731111281e0b993d681d305cc0744a0182e6564a416c173105920060b98800905705cc415491d82e62472470c17311c1236e0b988da86ef1e543c787828437086ca1e81d0854b0ddc15284f309ea3212497c18910e920260e687a2855b3db42ff97c1055a2302398d57d07f51a0656580d3167d183e47686808bf31ab4404850480df31c4568806f16890c4618981690c1d0b4616887990622009c49742d185a237bc2fc431186221e3439845f9925e1804be085f90bcd1fe605284fe8cb3064c20345f98cb21cc200fc5f9003e1fe49ea4665819e1f04aab454d8c0a1f2c3de85ff01361d2c06980cf0c0e5a042648e131cae19fc2968ad51529106e2a6841a8c57199446040298c5600a24fdc67f12be44aa4fac99b132527cea42921c89f3553416541cf890e073a25dc4bb13b1082610484f893c7000caf349ddab0e00c44ec49db8f061d844b049d99cb6014cac249d78e3e42ca4e9c307157927461a282cb11fe57ba15ec2bd05951a6e34d87a2939f2d244b949c786922c945544293878e0a4c14c9144938b23c45dc49c1a386454c14c90ac8daf1b5c2f685fb246243148a989dd2459126624c82ca937b2bfc58d8ab3161e16e457949739bda25cc11e89bb860e00aa4b9c30912e51a6e98e879a89331a6c24c49b785960e1c57149b3af2a00cc4d9454d8952129c86d4005800a1532023c005008d26d6002929a93630014b384381800a0e02082c00502090c460028310935f00144e743e7800a0f9a003c005000d0b8e00282e2879700141e54959800a25624d5c005247d26a60028c40934f00145da4221800a08820c5c00503151dbe002876e934700146dd49a1800a4f924cfc00518411c560028714933b0014687452b800a14aa3e6c0050f99265e0028a1c932b00148f44993800a4a124c8c00522b526060028bbc8f8300143e0467b800a19ea4bfc005235925a60028d0a92c300148b4495f800a46424adc0051541253e0028aba928700147d7493d800a38aa361c0050d85248e0028af8922b00147224911800a2672487c005147524260028e94920f001454f4901800a385247bc00513c523ce00289f291df001450c4003800a000a312c0050c490946002825091db00144e048c1800a26ea0bfc00502fd1e1e00287869177001447748b7800a26da457c0051361218e00289ae903700146e3480f800a269a3e9c00513451f46002899e8f9300144794731800a1cc23c1c0050fa5080e00282028e57061c43146d38da629744fd46d393f613cc736466d85f60c4c8be464f8626468a2cac315047910965f1842489e3084448a442589fe408c63240bba54a392405d44118be24e62207c1450fd25a72206d57d28610f5e2ca83fe848f55344df824687770114beb43ad861e466c255919686ef0a94b208acc861f0c3c4a99194861f464c252919685f3151ca2b409b800a026a16bc2d705f2484414c932c85f30a5414d923a85af43248a1829722390a0e0028282842f0c3417c830f228d07fe1bf872a83fb20fc1ce41f786fa53ca0f7c1f30759030e4978948800b00140fe83d6800b001428e82d6800b103420881ef03fe001406183771fa20a641468e4f2b763bea061ce0f06ee3f440fe8fcd1dc220dc453866d0c2a389a002c1ef03fa00141bb8fc703fa3ed425b8e4303ee200a002c1ef000a030c6e883771035030e23880c283031b4c66f40c383fe19b4028821709e2103c17b80c30e360e5c06995a8818719b420880c2800b07fc10b83bb084a060416b8e19000a07dc3278e791cd6127c738464f8cda01440ff8217063e13c69f080db2b511096002818105ae38643368dd71c120e7441b88a70d4a16921ddc1ff042e060416b8e19000a19b430a822d03ee13c47388fbb1bfe3e3cae984250c9e20d41dd88330d5a3e8a278c1f703020b5c70c84711c12127c6fa41f783020b5c3e481f7011e4f142e6911e8777144416b41ff83fe060416b8e191d5e3a947ca849f1d3a023c27841ff9c363ad40fe8eab0cda07bc6ee83771d5e00bc0ff437783025f1c16b421783fa17c4ae541ef842e07ba0ffc6a5077507be16b8045030207bc93f935483fb07f445740758bf60c7c03a41fd85ae3b040c0c18104ca56a416b88af06ee))) (q (ReplayFast.packedGroup 6 0x181c21d88750a3e144428e81fd26ce48ac9b1800d237217b400480a9263d002628881fd226211cc28f91b90a3a4d9c915831f01ea181c21d800d10ea4d8cae9883d103200dc41d88eb0c3217b47d0801301be11c403885c32d9e5d0c0b3816325f6002402692670b8220040a588cd111a15141f396350df6350a1f3d22b23720c7c36b88710d56327496440a9a26215c400580df015107f623980f510ea147c288851d095a44dc85490c122663fa42f6831f2ba620f441d8837103223ac45384710b86441c0fe83e7222a1df40d986d70b8216fc004863b09de4f821f3c5111fd221d489984730a3e42a486085c3220e147489b831f0c0e10ec009800f0a4643d4192866127763ac43cb83e68a4711cc288851f2152430443a91330a3a44dc2f6831f1fd2170c88385232ba620ec475859710e1148e2e08bc501da0c9487a41fda15206840eb8f630b8203b487a8325274503d628f80f50a22011c28e8617095a03d6288804708e6147489d923326e24d94356851f237e03bc07a85270a0a07f445c40f581de109c91980390456052c935909300a20e7441a88b101ea1fcc9e492a100fe159c73b935e810701340418946881b02643b48e76845b08b4a7e41a3ab3e0584291404788e6068c9aa80470b6a147c28e840d0a4e12bc25590c3215644f4077803d063e17e2206c47310ea14740a5809b04cd068e02387af2efe11cc2a287af0a220b2c0a593b100ba10341f740478a3a19ac44e87a308e64f142e6804510ea147c45d85450f5e154c0a581a30032035c0238ebb098a087c24685b311db1ef442448bb939a1394a0b489d88e64f142e5804529822216a4688ef11e650849aa45b590ea147c288851d0b6a12ac91545b589564d8c84591b926ce1a940198471063e170c2da92fb04c2499a43ac4730c061884024864b001e1524ad5481b8a22147c40d847126da4da4426d37309b2470a40dd08f200a426c26c90928b070c542c1477ba2da454414691be8ecf483c26c93228d3f0eb43bd884c8d173a044604639a10e0a34819461b913a20ba2a6d30109b24812291cf970a090b4616886df2bed146e28d91850a46254c8c484932315148e8c784ab2315146e252918a8977188408b404fa30e463c3528ff7008a013c8a443c98f261e0a027c04f17820a3406d8f8922cd0dbe23884ba807700ec01a80411fb10d7e1af830b23dd0d7e8078eb91fe1057610a820f167503e607c8557023f04941af811f01f20dac131815d0e1a3a143a7872502aa2c9a0aec35f07ee33a40ae411f81f21b8c3f5836b023e293c13382c9043a24040e2805486bf03e41b5815882bb262c1b78c0482b31b8c3f581590c8a1cdc3b388ed0cf90566371859d22550496674935481f333a407c812507ee2a9a092c0f910ea0dac16586c5024a534c28d859c824b3a147fc8ae303d607ec9c886971a5d03e60ac861b02ba056443a836b024a03e412c83c904660d7c0aa868a87930dac43a825919d2358410e836306c2545ca1281f3079240c4275897b14160de451e43c983a2148c1cf425984b20f22092c12529a63a1207cc23703ca509474291c901f205564a18155206103e610e80f903a105660ac815d815a04dc02a868282b30dac43a865b110a0fdc3cb869329ae582c7b6815d0f96153400d815904b222dc1b0454d90ea0dac7b6960b0cb622140ae871719d20d7c34f81f323920d821afc21d04660d7c49d894304065454495415d8592196c44287970f22087467496b112b63a1431c89311276206c057815d07961532442c59d1d0a049610e94d5004e40c409281d690eb0dac5a486f117cd18aeaa883f11ef1005e315801690bf1ef43e588ed10e920e600c92f6900b50244e447658c2641ea3afd0bd214e0c1c87947399fde3f6414b8fe28c7b1e0c3b289908c6b00ccb9b4625867a0fc445d44d9807a136230bd0c7215e450c9bb84d92269165691491b509b30e7441e8819106a22c418f87fd2792163c9e743dd829a51dc162430b862616520dac11107ba0eb20c5c3290dc6034c1cb83510616062c1a993870a3a099406d81e512be17d40da881d1eea3b14761805106ab3c5478741b581a60ca4371839706a6099428e830b01c603841a888ef12be1af44c9899b29d22604b5c819d03ca0d5426c8617036a485a30bc329270e0dac60d86170c4a468230bd31124a2185c82d462586322e5226cc45d2e8e1834526831925610c2e06983290dc60e5c1a982650d7a08dc18587930c0a1e344cf946719063cec2b243c18ec601541e044b189b218d20c5c0e301c2062c47742ef89d635820f2c6bd0f2a1e643c7823705de0794069946709621bb4312871706ee24c47bd46259eae1592258c1e505de1af419694bf0f2a1e643c784b111de0d641a8835d06ee099ca3386bd046e1804407851d0e82179c49889690f3e41aa258c799096211e41cf44b18f323cec239839e87cf1894a1041e58f3214740f2839e85df0bbc3cc830b8a3a0e7a177c6bd065a3dcca5f879911de0792171c53713290a865998b2906f62c8a0f2c2e30d7a0cb414e82a105e24e041d582cb254e1e543c781e5046e1b2c37686e3261a24b41c5841f06ee2684a4f81ed13de1bdc2d987a505de2014584837b15d90bbe584961515d90b8e35e832d053a0a84179429d8d7a0c2c1fb83f505e6580c18583f5053a) (q (ReplayFast.packedGroup 6 0x3eb4ade80d301c6000428e8547002a5234b6b960f122a012c0af404d8f060ebc45b404b8bc6026c0254047816a002400080e301a60114ade85470a3a079c02396d72c1e24540af804d01360cf2026c32500970d6413340478a8e038c07080d306820cfc4c096d71e92245200ac047002a2882023c0010aa2002c00480b50dca2f1a00ac09b0169003607080890161002e004800d0a223af46ef87c50016198a006c045282a5b5c76685111f25002e6e983ba8003002428e851f0a220004005800d2b7a00540d093c50bd2273475187a10a7a28fc800846723550056255800c80174f142e68e19008a20c43d18cf919d200dc9fe81fb009500060048001016a3b34b8b804680033b349e285d30a22011463f80451f5a00349e285e90a22386428f851d2b7a0024000800b009e422c00a9095009a406a027cfad0016200c027823d237246ac3bd915123661ab421386131dc208ac55a404f80163eb40278069092a4d6a034c0ef0062002c7d6809d00d24a541468fa880d308ac05b807b0b321fda027c031245648d4918922723c6478490f842701de1ab43098087045e258a000c00d278a17a42888e190a3e1474ade804500123a8c7d68001002a013c80d849f202d013e0269095093e4222026c03d0d5a0c7c0269091210640d414687651c05013618f86ad125223d447d88b1107e1a8c31c8904802b400424f8ffe800302d405b807b0f4214f400084672352127c8d54001806608ac21380ef063e000466180691daa2712000c22b0062090441a883d0fe620640348000801b4f142e685111c32147c28e95bd008a002400681f303f600547d6804d00e23cbc0274071a78a1734004808f09163e1488f404f8afa002c9a9923326e24d948df936d21264d7c950842300a608ac18f803d01de5934bca404d90624edc9fe80b5099e011ea748f7a802b00340fd93c50b9a144470c851d0012011c00a883119f233a49fe804b899e3dea023ce192b7a002479740158a3e003469781a1278a173c2f485111c321474ade8015008e401484d8a3f203d011eade851d0a3e386428893c50bd2173c00681a11a5e00540239237109a4db2023d5bd0a3a147c70c8511278a17a42e7800d034234bc00a84270a3e34bc0d093c50b9a17a470c851d0012011c17b83f11136012c8aa92331d5a48ec91191e701de00c448c86ad279e184c029822f0eee1dcc223881311ca3e0c2948081106602143298172809700ccbca8835107a20dc3fa8619114e5a1cada91ae808f147c0fd81eb278a173c2f485111c321474004804b24764dc411e93590622011c9838307020600aa025c51f1a5e0f149e285cd0a22386428e809d0012012c8aa9233006222b42a6817707f655f49fe8d5d0b2a15a46c28b7b1a821ddc0b3947a809706840fd81eb278a173c2f48e19147e46fc8d78047130e0c2c4c082f106a2013a023d77b19b2036c2c583bb1bbe334200ad36b245e46ec9b4908f0b860c7c97e85c101ce03b496583251c7d00369e285e90a22386428f851d2b7a0114004800d0342005401bc9430396265a00ac04d269e4dac91791bb26d2423c01e95e32ba5003602280370169002e005858d0499002e09d8d84801311cc28e80470a22147c43a8009008a38649e285cb0bd25304005800d110a005201bc0e31229005600a9371047a4cb40d98036802b0054025807500e245540d9923280eb40140d9909280e3005418d804b0d5a00cc4e287fd106a1a7c1f688b101de068c0ca404d806e0054025c04b06360c748aa404b80964554802869f0c99012eb4392331462407a01bd23b047a4cb40778780802b4c9c3b383ac801b1ebc2398009278a172c2a2845901ae0064a6085cd008a147c05b897f043e13142d993fd11d9002e2398009278a17a42e58e19008a21d428f8511008e14749b5922f23764da418f803d001615140a5845924d2423c0258019073a20d44358e3d103637a403a93e118a202dc0b380dd034203a42e0400b88e6011c28880091c324d5406d851d26d6147c8dd922f063e4f142f4908f00e205a404d92fc801311cc07a86070876003c00a80091d7e2c2c1e585372c16267a004c00908e603d428f937710ea1444023851d0016003401b804d06362f62026c23d10e603bc18c811b0e7620ec18c958d11e20a548a040378a3a11cc28f887501ea002402385110016003418784d9095a4472006c037001a3d9201bc4ad219100369bb800d095a4272006c1f10bda12b4862400b884e181c21d801126ee003400590c32416454491a92311dfa03bc35685ed102622c49e485050ace149c2f7814b244e474403f847f0459002e005940706320c6c11e400ba6ee10f4005830f26524c94077839d0ffa1ab42fd8835107656c445888eb2792141477c87532b0e1c849f388bc8017002c11e936f227a03bc821400ba6ee10f42fd800b01de00dc2b8873b227220ecbca400b8d5a075c9bb90ab237a0a5446c89550e421c7428d84ff0ffa1dd43b890ab0f4e20d4458884b052a39bc2fd81ad034e0f6435a917b009a002c0798f0d22da09d41388653054e281c51382a921ad013685585fb0d5a141c28285670a4e17bc0a591b321ae01443a840378d5a109c07793cf1dfa069408c8887035638ec0b1979500fa20d41f688b12b3e4f2428285672b0e17bc461912d010620aa004c47301ea) (ReplayFast.packedGroup 6 0x32121adc591290d0c5627f810718f6079c5a0835b190a31842dc831486b731840f383bb191a03e45a0810718f65ecca4388910b0a22fc640835b2ae50eee0f38b41078e140a07acc61020e31eca2080f5290d079e2aa80d30ab20a92083c1070a962d02083c547077631842a48c8b0a8a036c64297b31122207c43b8903079211741ec8c47020e27540f38e6687b30dfc0a1842d0b9213c4ab28cb719bd0f262a28286877731b4566854509e632121bac265283d041e2a48375191613fc08383bb078f235c44b97b318c10eee10385af0a8e01e21bac54519090c562a88c6c81eb31843448c37151232f407a83152cd6311c1b983751682158c645431583e60c542ac8b40862b0dfc1dd40f598c231b418a81f301ea2d042dc83bb86e6322c3d58c46862b3184b358c4706e60dd45a0855b191503d62d680f4805700ac4b941e1816a1622015c02b062a07821d7d0e50a850e7608583c509890dee492962b29050dc63a081172332187c30e837686df0cb4726436d800211ea1adc4fb19f10c76096821a8637165cb1a83e529c50c460ba830f8a42026a182c8b3072d0bfe988925120b60bf630a896a85635574a22978a82bf160c0af896f05fe25c2154c3310666149214ec5ed11490a4e2748486831f07cc0c742098b960822046c0110119065e2ed819684ff024413f428f83ca171a145c65b053907d600788388083010431a41e983ea07a2140c01b0d9d09d61a280d312f509c618283e8800b1574002425d804e49d20ccc023033102be3cc80ae849b269c10142418bba1c52116c58319c9088617084c6831f063c3ae42098bae3e9a03dc07b269907a60f4822083fb1a2c5e988c083e30b841b0404d94060d6c02641e185fe0c5c8a3402b847a00ac17e897280f316b403c84e50b2604c208fc6bb240901e627281f10b5a3dec0f080791ba61f1477580cf041207f4aab954d0906588475e869901a613ac926811f0a5a4c3436294d7279633545c2809b12e507f62d6974f2ea101e60f085ad1ef607c40c989b1043a000c116876119f23bac03c85db03f908b6272924c841321243e2948883fb40c4aab41f18b5a4d520f0c4e509d616146c0415f92ea160c0af90c88147028c56780a7158106e646888cf103e20940b781e10371079ea14866483af0f8405082a2839f01b476c816900f9070e7bd8dd326a906eea068d3883631ce439e8299052a4192046c021011a279a0d6c317062a45520d5c65d10de0a020a7ca1309ee053a0d3d5f321de2d4c1bd8b9c834b08541078b70829f053c67b8cc906e235920a7c36d029d068e599837917dd065e2e585d504ba47620afc2ff216d04be5688b4518e232340978c8e807700ec46a9013005e42f2009c013001e0e441c3815e832b129482941778fb208220b9c70d1271059e876813c82c71f8c3ef8c6082ab5e0c1478289052a43a209dc3ad2a520c4c17e91ec82334994087c10f24e248da087c297224d040e8d28297229903d606982a481e7065c70040858c42021200fc723003d03a6750842081cf20b443082b0803b003c00e801b2dae27c206ec78d0791028e05187f881af008413982f280ff17fcb54807e81634a247bd40a985c611ea044c21902d62faa043c4eb19f9021623b94c081071304807408183860724101403f80824ee201ec03f007a4fd203fc8c1101e192a03ec293078e4554145916e80f713a42738b1c80d334f426b8aea809f01a48844047801200dc023804989f22c1201bc0470a3e14740008009009211e42ab80371ba611540274071a84a0ffa027cf630696034c3e3804f1cce254c3cf851b00e2029c8844071836201a6255910c809f036c733879f0a3627b408780a7220a440c1b78fe0806f00040248557008e00240279717006e0b24b79879f1de5013e2888001009201543e2857f0f7a1f2c28f8f63086a11e4023851d0012258432f89911cee553434c8023128a1b244a9809b00321f143de879b0f62099c12f938505ca37dc21289df095e445a024c0471ef600246e987cb01a600040248b2717a9012600085110012011c7bd97171ba61f2c3de87c50092147422a89488093012402a80110afe2642023c001001215142aa85530aa2013c034946729d21f543de8dd317e6036c02380711a8a35bc6c68b7f1af24aa49d68a2306fe107429881450dfa52ac2ec81bb111a00c47cd885d019a1acc650407189aa35cc6b48b771a7a35c42cb892507ca051437e837f112252ac2ec81bb117e2772034c00909f215442a985550a8a017e583848715ee13544de404f8aa2154c2aa851f0002002474f8ce9043e196420385b313c206443dd93c30cfe3d8c78e82cb009e099479781ce809f3bcc7fc879c809715f49bc857a808f139c2688d951b422e1c6d184411a9900562bf857d0f8a023c6e989c8801b02ac46e897e80171d1c3f84001802a011428f800d000215440058009008d002e00580378a3a026a00ac00b0a3a026c0048045002a00dc0fd80010aa2011a005c51d0096147c51083410016259c000400b80960024000800b0dca147428f85510f15012e02595bd04cd012e0228015006e07ec004804b008e4e042a285551339012e0228015006e017c119851d03f6072c0e6800901a640c40aa8001001626042a885570dca0cf44e78bc6808f0eec2648b04802b02d4023851f008a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e0c56a843506d659ec1708b790dfa113450f84471a69113612c819708b255341494447842a0dfc5bf82a707c61a34223444186fe2e0c56a843506d608941648b7f143e1a342208b672cf60b845bc8d350dfa0f8c2238a23032204e431544478fc60dfc2028b73111a236c3a9870116f511061bf8b7f0592287cbcf8d348877155421b8d9108762c041648d8d143e13546b884411a565e7c6374441819e36343388ad5086a0b245c0821106d659ec17082591a6a500c1f189bf2a72392c6c1443b8aaa2e042778314886f10dc2aa94e9179d10de2aa84ef2e1110d66808555140a340406984ed142910ce12992b48607011c23d423ba1fe444488e8deb217500e6b138239047600e489142f985f25f4210bc16913a504ee09d82170a360c6418191ea84370bb410d80f8885f154c7bd442d80f25102213ceef08da10ba1bdc37b240910860a681910589107e01a8432882b357c0698dbf06fe2e5a1f6c74f0a650fa67748c6a87cf0ccc04d43e5802a026a1e8c0d30691058e3f3816318c50ebe417861b11050dc60f983590f690bb609680f884ff03f497083ab039209fc4ac82ec85f73f1444889030b910b4604e80df00d9013e02784af095a4c0215fc65524090a8618982fb22fd0a4623489b2851f098c39241a3857214aa0c7c667083d05e651b82a106fa068a0a4c1491705053e01080110596279c0468a6e822f13ac82e4093a0260a5c839405f829e2b4a025c291075900f601e914c80933fec1839040802b0994024805f0e82045c30e84bb002a4664a7481c2802b148402f80490e8212ec08b861d0bb606242eb80151ba6180419c804b01264ffc0bc848b08722c9c010891705e9012e02482d10a3a0e7c02f80490e8212ec08b86230c3a062400a82d10c02063c0e185db0bae1474a74851300960ebc3d98425057d0056024874100be0b4408b861d0c020b242ed81890bae188c30f84bb0a3a0dc4147837706660cdc1b18513002a0ffc22183af81a6024c1e8401581a600547b183af07a341ac0ffcd0109ce204200ad1790326005202fc04926aa01243a081170c3a12ec2aa854511fe017a024c55103fe01221e4d337092a4d02024c477009107fe2a881fe875f1b94a0541ff84ca190c23b84790e8218040ff8dd30f961a5413184150036034c3db8eb683ff1d0431880d30d961f1cae2821103fe1d6a0c7c0ad031e208a1bdd05726ea493a177c97f0f450afe7e093fd075d078640f88bf1206059e12d948f00a6059a0d4d4111111059e3ee84052abe561c29886fd0bda3dfc30986cd11c6229c3fa88330cde2434347891c82130dec2b98569035102c60f080b10212059c9d0427385de19fa0f0c0b102124d52058c01b0212026c30284dd2c161224058414996d60e245b341098aa6078433f8607021209cc2aa82610c0a0522139c1e10c0a026a0f0c67f2c163c2c3f694e90b6607b44e8414982921514525805e8293582c0f087911e162b0c303827306620fcc0a494310b024f1a139c1e11e16181c32e8ce9016a1e443f6839707f2376454982cb28be0ae413982bf131e0f2c2669332857f33a405a803b072e0d0c0f08909079202d44e193a3127e1d7a12ec54500b9078613087ed04ba181c15f87632e7a167467497bb13b607821e4ca4d275e10a468c860c878314d404f83e50c4d077e301847503bd05561b5835f061627cc18b914f08c6453204cc2ab040502460488099099d04fe09f847102a90ef6ba3800914f50eee2db930685e70bcc230904685e7118c23792c285df196c05a42ad8bfe5aa415642c1889a1b9212dc21126965822120c4e701e9069e11d8bbf2b1a468a09ec2ef034d042600d813c81bb2aa440884e3118d03264b7829920f102e62128f77029902be17b88a8803702bc05c80dd08f6181408486930cf619fc7b6960b09ba257c244867d2d5209443c9865b0f324a243d48d3b0a6e09041b0845b0de2006cb6b83c105e502e628e80af8cfe151c06481090aae53a4b05869301a602bc02a8b270b3a3b2ca1980b906ca4e0c74682c08213026c28e867f0f32122436286050cfa1d0c349818b0f1a0ef432d879301ba11ec120838707a24c6a06ec2650cfe096c064867f0212034ca74865b04b64fe401380dd0bfe1a4c36f92892c1e5b5c6e483bb078f399c4ff834a87770eec24b843726350eee743813b178d096e06e83c70cfe096c3c9878d101e0424a748ecb0d260154a1980dd07a2009c2ff86df0dc614049448e670f3e3dba12dc1090cfe1a4c02a943301ba3b2c1e880d329d22c9c2ce8a210aae02e42a383650ad6096c7b74109877619fa06ec67f0de2037433f80af0b39037633f852d12b6037408440af819202ba1e3c67f08ee0eeca7485212e7a374c05c9383178d0eee1dd80af80aa02ba1ddc79901910dce3c885490296099c42f88c086b7187cbe043159b1a0dfc6a2425b81a62d22083c8691fc903d607a85530aa2322c0f38b41020e31ec63685b918c103d6642825b0342164c07a425b98c20c5464584ff03ce0d6c07c8c8d04b616441dd425b83ce13fc1ad80f9191a1f745a0821113aa0c54645836b06f230dc1b98c4704b6314c1e68b73112a234c2a986fb1909096e1f887b305c25ad412d93890ed614221adc31519160f1c1ad8c8c878f0c5464584ff19d23214a43855700f10d6e1ad83bb8aa6) (ReplayFast.packedGroup 6 0x2e604f812b1b961eac29a82cd0782189c53d838909bd025e1318fc308f500a6130828900aa2c9c0138225019a098c0148917027e02e47e18096827f0934170878681732c9c02a816501a6036c17b828f017203dc09f8240817304ac3f78dcb0e1a432c3a580b908060cbc06889df01d71a9407a4029844a0984131805511ee03347cc816501b60bdc12f80eb051a0a3c15281ef0052100a152c55307a10a3e7b884650ba10a360668047281d0a261308047051201540b280db051a1a4c2ff86051c26081414789491ba610ba147c2f7006a3dc42e281c0851b1bcc02382630c150a2600d82890c06596a144c64708f50a0e05b97df1ef5092e1b68f7a83eb034c6d68b971abe096c6df41ef81a6204421a81db09b65dfc463414f9c26003c76d41279d6e045e26e82ac81cb034c1a480f5022e032e0008551040a003c06980f71d6d007610285510039025e11280e50196504c5938bdd08f6115c2e585d50c5a4ad200ec00f01a603dcbc7400f88ba07d404b8189125e07bc11282c90482003c59382831589003e0fa845d012e06240f782250592588449783a11372038400a837504c6467c007845f2e0240c4a74801d1e0a0a2454c814f0802168ca33401d99860b64146812706fe2a32007d5ab0006003c12c8061003a252ca46966d13e907be0fa809708ba034c1ba8564812f1c3474281f50c8a092cb58845d059203841ba82632b5638443928f6b055a07cc2a984e709ca304c22e80972d8e070c5dd971721021f1432f83e1292e07bc54c424b83ea2c9c14741f588ba384c0fa8a5f04cd08ee462933e844711b423584a5212107d67a781f509ce0886272841483eb07d43dd946683eb117470981f50a8a0b9a0f8c67f2f1d07beb3f8f4a83b7034c31f80f683575884947894f113e0d5c1bb41858906067a0a8c0ad0019053e0698c4d29d215920a3c12d287503de01a8ad481cf006c70c40d1808e4c442529324818f05141ed83c2817f04e41a0833d07e20dba048d1f521f20a6496940718622099a02cc6b706ee0fea008c011074900d60088385002210d41b58a1f1a6a5c2434680d100e22d7c07c803500b205241a18b6b17ca081c68b826b030a024416683a310fe220445f8861055e23e412187ad2c86561c69f409184d64f4c12c8d3f028a024469e80c7017e2bac2968dd3029611643148362818f102c07340918816031c9f78861105900d60388b5f006a004421a836b05c21e241f996db0356534a038d709002234d406887df143e1a342058035086a0dac3b883830ce605245b58d172cf60b84b5a8d3f17ca28bc37e814500e235043a9858f27ce2382038cd3501a21bf42218e4b09f609a429788bd10aa1f3a01ac011086a0dac3e1874d0f8a00d450f80712cf60b843b1822106ca0d8c5af81fb04860244068c1491a8d02463eb81491a7e1bf443284cd1a7901c650f840b1a6a1d3421a836b00e20164048831506fe1a343ef8d1704d60e0c5af87611a82526c440887d10c223843c286fd0486590c69f40919a8e363465181db1a5501c65b58b7f03b62d9a02cd68501f23b3a01ac385002302440c4843504a60a9c0cb836b002201644fe80f7006a034403887cb0a3103de21a825306d602440c4801100b20a9c0cb89fd028e0b843d982591cf601c2068c2a7032e0dac21a80910312004402c89fd04a60a1401a8d3900e207ec7db405984a6054402c8dc103e21f2c1428d38802310d412982a7032e128400889fd054a350a01ac36b086a0a9c0088147044634d4812825303120054142833b0682017427085e90bfe180c201803500861f0c4994071854e0044038809186d610d4129826680e30dac21a8189002a242419e82e1050a0cf4170809103d6087c0388ff8812302447fc80958f7616ca048c1f303f626643de85b280230dac21a8147032e0e9400887cb0f7a3fe40f585b2806b34d421a834306d60d5440e86f91d8a00d40f78f01049657a44234011886a094c1b582c901a2006400880f7204a2a1c04a81eb1ff210cc3dd87c30796099c048860306b6053a04ac43504a60dac16484a1002203dc543808d01a226bc1ae843506d60d8c11d809504ce0054a7384071d2108ee04a836b06560cbcaa996850a3e270c11d435d8f761f0c1ae8d4f04ce18042ff833d067604e43cd83fe8447094c07b815100b2088c3e583cd002226bc54343cd80b21f2c129815103e210ec09043a595aa15546b14197886e065c56a80d3029216b42dd8aea832f10d41b582530b5a0b241e68197074a5eec76343a587e21eca0f7c3c50f663b3a0cbc5ad086a0b24113836b204a094c22082e10f6607bc0cb8363127a1f2c1d288ff0da511062d683a52f761b4a1e6c43504a60dac0a8805903e21f2c09083cd08770a140c48266879b10d4129836b0b5a05440f882c9204a00641e692dd1d8d10de0a48c98879b052c22c8629292905260a483a501a64d52152c0d30bc2361c6938afd1d8e0a94589888d10ba508c2ba8c9e874b05244fe83a506fe13ac6c643a5829232cc0a489fd09da2f3a0a4c405086a0dac21b855508760dfc3f18b8308822ab42238b67079a1d542b6888d10f611545a39025089a2de416686fd02920e945008b2b04d21a14a2187bb15c5115642e843506d602fc5bf868d0566236c12186fd2c862de2223c55508760dfc21b8441155a)) (q (ReplayFast.packedGroup 6 0x99c12182b303c606dc0de859b07e61202007c01d00360a1c069806709ca304c053802300c603947178001001d039600e801b2ea60a1c7bd807780023d3c32b802480c7006c0338b2700c63f84236846722020024881406381a6007400d806709ca2e5c5dd84151c5e0de43d5819a8047007400d828700ce139460980a717760f847bd80d31a66008c59382c91952248413590df21c21054717818707f1008e00d8067003a5d4c7bd80d30046195c0738f4f001e38ba011c01d00362eec143806709ca304c1f080d3004637c41418045001e38bc0128f4e804700740698001001e38bc833401b8aae06bc011801b003a018c0ed807706da1b946e99717048e191c4988ecd090a02dc021949701ca04f40a6840120cd039651a96d51be101de0d7800108ee099c1648edb0aae006c00e8077027a3ada03bc01b2cb6061475b8557035e01dc07241858036596c0ed80cf035e0b2413682670046082403181f306b2061429086f107ae0ce20c2c185067501de17b81af01c6076c06782c904da018cb078023003a23bc457932f122e252c9448483033e1e243d88077094e27e203bc01b08ba08c403b41db80c6155c00e80d32b8a1f1c1a583c70eb61e7c7e296d11122240c0ed847705f2099a0edc01d0aae1d6cb8a879f035e0db4318955f0a8e1c0a031c1af00c6078400081da83c306bc1b6864700461b942858ad880c711dc03141db8aae006c00e879f1d6d018e10e82c9035e02ac056802304ce03843168063127629a20e0c969251106be00d804f808e0e7a011c01b01a608cc0118237004e2f7432481af0f7e2c9c1b08229009d06be5ee8015046e007419e802b04dd061e3d583ff1be20fb20c2d60f17ba034c0c289830f7e14541ea4185819e0b2413680e304ce2f7419e837105c20b9447788af122e0614944402588ba06bc2368187004906be22e8b75030f0b2411a928f2b761a2c1dc416d8776481a09ec0d30279059e8fe831f25e1053e7be846b2c7d032e07080ad001a298200ec5510196098c00e82c902ce00040a74167a9d2154c00e800101a603dc33f8eb680b758f411f401d8196098c7cc805b0592081400e87ef1cc61ccc28e86bf225d0076a748551008e00740f781f080ef006c22e80db268a469483980772435032e2a980cb02ce05b4023801c82db0004069800f0aa203da0b3c0d31022139c2a884348197099c0b385530196059c0008015040a28440b3855329d205b42a889b9077200940c38a9125de48143ed8aae830f5b8423689cc82db08140c394e90aa205b20c3c0db15220dea0b6c0f509ce27320b3cf992efe011c2094165994e0a8415f415181be01da0a4d6430e4a159209fc31f075904ae023905b094a4182064c96f01922612092c2f3257a4aec2349040819b17c42f5920e817308ac117829e80cf019c0668125017103e61b580f905da50ea060d52d07ea0a2c3d1406780ce0302066cd4500ce361c09f80cd2f2231b45239440819b019c6c3813f1b0208747bd927f0dca02b40558c6d019a06340c889eb1a520fbcaa08ca0819b019c10e8a5324fe02ac09f8f7b0dca1f3441183c5025503066c78d4502560f8c63640b997f6019c6c3813f1b0231b4053872b1a89019e0668d8f0fda519c57f85531b1a02e45fd8d45019a1554b8488791122240c45f881f111a2dfc105813f1b02061cb7a84050a8a35e40a285310daa096ca4784fd2abe200403380c102d903366a280b9019a15545bf40b98aa636346a2855516fe5c246748d8f14a2295405c821102a2582209fc1490aa6351409f814902ca363c6748bfb0fda128c5bf85451af2036c6c697090daa335419380b1016a011c54a4165894605242a28d79027e059c2a98d4516fe36343eb814506fe05941ce818082cf128c5bf80cd1a8905966c687d716fe083c5288a551a8a5c2499081519122225c0f04149827e13b46c3413f95fe35140a48d8f29d204fa0a4caff01a62dfc5298211019a08740c9814919aa04e47b181d30d0631b41e287fb04fa04ac0a888910aa633fc40f887712060f646c6414981a62dfc3ee83df2a7e2244481812b0a8a154c6bc81f71b1904fe6c387611a8a04fc1e288cb029201e4247413f9a8a04ae2168d86819b08443ee8771275a2dcc44a88d317f604ac3b882110fba4eb45b98891120622fc40f8897019904ae7058d86819b294452a85451af2154c6c6831502cd02e62a28d78813f00541334035806a3fbc2549072806b129c2578fe4805302c401480350136100c28e8a6e806b02c4014840300aa0b2404d8921137e0ca41df87c5085500a61f2805502ca13fc07a80b10052036c17b809b066a00d404f86a5110e12bc856409fa6ee49e411c883d0c32346c05c9161013e401205cc1af11463fbc04fc05108e201ca01ac0b101a20eb435288a320ca483c2389754805300a401a8387005200d404f801b1f860e7a04fc2630592027c014803500aa0594069824f2fa20b84bbf892103823f0cba380f70a7d027e01480978aae297a01ac2c91db500a61318303012e00a4130805502ca036c17b802704c600d405c84b1013e14d41a38706817324dc6e9403580aa059406d82f7006a091c0ed828e806b12c401a809e812f00a41308289164e01540b28027265e2b6404b82630962027c05c8035806a0f8429a403581b60bdc7b88a7b0069) (q (ReplayFast.packedGroup 6 0x1fc53a40078036003c18880ad01a60034b1780068047003c00d831101a6032c03283968037003c1f2809b00aa006cac580248037003c01383870036026c02280b1004601dc376860907d61004a0b8395264d008e01180270592033c02a826d00c6003c1c3801b0136011405886b90dbe1af46fb83eb282e0eb490792b7264e0c1c4d64077804602ac02280e7001e0dac00d83e500aa0db421e802703ea018ca0a8387013602c437a92890c5e062c766848302a601dc96686a517e101de00780b10956129467a921a804f039c011801b001e0f9404d8055008a02c4069839705ee0f9c37986f10dc2009c9448c89282e3b341de920f155e4c4a011c023001e026c02a804501a60d2cae2831100ee01e45e3839711fa06d203cc045078e003c13096c700360f9404d80b101b60bdc1f386f101a204ac0669417018901de02a800f01360c4416480e101c60114ae2834b004602741b5838f070e1d6c5e39715022206d4b778d0707f226ac0d581832f85008e00d804501a61f1c5cb802316de003c1f2805506da112c5978977013601945cc808b00ee006c02280d3001e026c4bb87c707ca01545cb802306da112c0328b9916de2cbc058965b0dda01e2045c6e10dbe01e65a886e9173501de022801b01a61f1c5cb8023001e0f9402a836d16de1f9c2258b2f12ee036c94485e709062e4429d868080cb022c007401b801e026c36583e5008a0dac0698077003613ac2728cb304ea2cc479d844b015608342c98b71171e1fa4158808b1739006e03b807900ca02ac00d84eb1aa9006e00d8077001e0f9404d80651e76112c05b8593001e0daca434065808a003c1b5806480f30114007836b01ca019603c806481cf003c3a1809a81cb006c03b800f07ca026c79d844b016e0dac27585571aca59bc2078dc50de2335a05bc077001e026c27589a51832022e26187350e7e1b9c36d81c0803701dc007809b0d960f941b5808b09d6139400d8f3b015610f403f8c0881171f841098077001e026c3658055013a01141b585932f160ac446881b912060444394808b00ca02ae00783e50136112479d408b8e3613ac0078ce1070e36ca03fc7e10add01de00783e500aa0114125843d01a61f1c7bd809b0d960dac3a185470eb61f842b784eb10a1018e187800e80ab00dc00780b1073d01162a8801d803a00dc012401b8036019a012c02300ce003c0588223029e12ac11d402389ce006a00ec3e5001d006e00d86710039006e01280230036003c1b580d3170601dc2a98d910a8a519c6be87bd00fd007600d855309aa009400d800f01a60114bbf8b771ae240fc00e8cce808b0114012801b001e0dac069809d0a8a519c3dc87bd00aa288c031857f03060c6c5f98bfd16562fd403fcdd3087a096a031c063001d0156007831100aa3af2022c023008a01dc012800f06d6034c26a8b771ad608444ab8c6680ef13546b94045804601dc4e6804480ef006c0118553001e5dfc372843d013a00943f3836b01a6296c5c18d851b22096c6be84510f822ffc29d8fa8808b006c2a9800f00365dfc372843d004a0dac06980450b162dec6c1854504b635d2022c0cf0036003cbbf802500460dac04d82c90d9609b403b8045145d01de1d4884e808b0f1453c97a106523832012c0230036034c5b58d4909aa19c43ec8d3d2efe0274012810b008a2f942cb82071236345c2a98d4700ee28bc16a4077801e06743b6857f00c7144c04d4045801e0114a2181930f7215fc02ac513000d0116007977f18b2352411280b11a82162ca338ccb0f7a132c73b93fd01363494014c333113d009600d84d51a7a5dfc0118d490ce2003c18880b1000246fc25291a4804753a400dcf7b001e0dac069801b2aae53e42758b7d1a862fe43f38a43112a223c413888b10aa009434880291b160fa40848d7f248612040538269004500a6348801b09d6350c3f380552aae003c058927b073e4edc28b809a804b25f4635401d87ce00a200dd753013a003c058836b01a613ac6598cab097a1f9c44a888f104e215400e801b008a010c05688b5026225f493d8675248609a40118481094a0e543b091a51eae166cb2782a8804706fc4108cd31e3210e200ec0cf0032022c04780ab2fbe22d4a01927b0f8a528a00dc00f19560dac65984bd111a21ec27588b5016e00740ab801a803b033c10e88ef1336064c0c686e517b627ac1f7401b89d635dc05b821d116a19d40078cab06d632cc25e889110ee223406781f311ba33f43829507059a006caa693b100ba1f44206401b8fce101404e826d193e1a34a9a88db12f2349a007c0d3003a006c7bd828717765d4c067800f043a555c05680ab05920274a76802309d6139c33a8c9f26fa54d4693899b29ae237433f8d8b20d2255c1f18d7f25c61db42858eeb07e23b42011c01d00363dec007955700ce008c1108001024e3d3a011c01b00ce00747bd800f2aae02ac0569753050e034c0118025029605cc7178076804b006c033801d1ef6003caab80ab015a5d4c14380d303861b943de87c5032626c446e8e2f08ca000403f80248047007400d8f7b001e555cba980d30f821c2c742815b08a238bc1318464801f003c069801d29f2006c5dd828709d6139c33a87e712fa2fe493d8b73014e2254446888f104e217442a924304d20b2464f868d2a6a2f8469386310872) (ReplayFast.packedGroup 6 0x78e9fb81aba76203920cdc5ff18f100160d587ed03c61bc405880e52c163db40cd93b101b255341f7869d1cee232469c81b52a963a343c8895b03ee0014384420980ce13bc04d41e38a8a078c2a886f11062039402e88ff00d1078e2a8819b1cee1fb42d981ed0de220c4424806883371fb419387ed03c61e640cd41e39b9a1fb42d981ed24ee0fcca1885510a8a01a40dd84cd0387017407241bb8d3a03920cdc761124d06369119213096a42fa07cd23d2435022e2bc91a280b3039c02c808a81cf001ca18405983360164674820904363b640c5405981ca5ed4104800101ce191c377818d03c60164a96878f2862066c07c418d8002082430540e781ca1a7447f844b01ce016423b818c80b3023c072869d11fe112cbda82810dc6078ca969431033606ec0e180f90f2a01644ca40f983c61b8c674820901f2051c5b48521027615aa0e1c3f703860ce20c6c20b01ca036410781eb0d3a23fc22580e7041a092c0a9818c849707ac0f980d90d3a268c483813529ad091e24d80e4841b083467482090f46004c0158182848b154c054423b8efe1df484d423981ca553411bc55102ad08d6b248ef084670a9c07242318de20cfa117c21f2a1106b618581ad247508ae28e869a84531484397422786a61dba0adc0b502b6004c4bf853905cd08968668307213d05361e28397029a108416283dd043e0efca928958819713a426880ca8447337476c80c900da27dc391880c8443407414c8fec843b31dc07a4195863e146a0c7c195008e413a0c6c69d01b2094c69c93b1171a04c40c7818d0c8e04d20c6c0cf05d606320acc1590dc602c43d142078372081a10cc12d1221022633d808884270dfc12d420f84120bba106c2091011030e05880c284170824be741a1865a0682003c007041333a405442058c4a0d020fbc2e30f050726270818c8107403404141c588d227620a9c959069e0b1a044c2510971008e0a98022805b155c01640238432008c044414baa9a15140a540b789de02da0dec0a903571544034c20500d105ee0bd81c901c506863cc867b0c0a5adc1289480833b1fb433f41858aa202a60c380a908ee07dc0ab40a9830e155c0c380470cfe06140ce87c30f76582c058826701ca094c054419d816227ec4af895b0059061642f80b103b6099a0b8c047241103ce8b280f282df041c257907281833c9c253849524b5010643b9667103e050c10887e312161bfc204816f02e21d5c7e5872907b203b402880310c2a17b43578073100e219c343883315ea1d6448e403f97e212bc87b90ab060e430a011c215004500f601f80410079023618091768027098405a80b10026001c098808b99d2055a009c01301ca0984132815b01160ccc3a183fb2332151c289957d06da0fbc22d408b802615440058001016a0c4429280130a8e02c4132860b01ca04f40ad81c506da477c361850f02ae112c0de4013830e039413280010026036415b806904ba384a034c06705261354045401381ca098405a81cb0b661ef404680b30002332c2aa8ce904ca04f418881a1078a02741b5897f033a09a400988ff1c26019c4e681ab05462164449884f00d1004e05885f50a72530415580130a1a0d44060860d149a307c71884288183273450d818480ab13a42738054800f001c0604207800e126202fc00700bd08160038b0683fb001c13940dd800e03720fbc00709f1003600681fc83eb001c96d40a3800e028a097c007025d0226003808883e300343454069800e01a20f7c00d0c79078e003828a802f003400b406f800e01ba0f0c007138d076e00382bc83a7001c3d240c3801a030a0e1c00d2015070600685a8837f001c9c04175800e05d20dec00d05a506e600386dc836f00349c741b5800e1c420d7c0070b5506ae00386b0833f001c753419d800e57ba0cdc00714950436003810c831b00348ec418b800e452a016c0070059061e0039354830b001c9d1407b800e01ea0c1c00715b505ce0068e7a82d7001c552415b800e26220abc007160904a6006812882a7001c0b5414f801a140209ec0072c0504c600397ba824f001c7444125800e54aa088c00722bd042600687c881cf003446f40b3800e02ca05ac0070169039600382ca81c7001c11340e1800e2aca06dc0071281034e0038ad6819f00342f340cb800e2b22062c007163102de0038aea815b001c55640ab800e2b8204dc007158d022e0038af680ff001c57e4079800e2c3203bc007161d01960038b1680c7001c5794055800e2b72022c007160100de0038ab0804f001c55c4025800e2b02011c007157d00760038b1a8037001c578400f9aa20c1c092400d868a001e00d821d001e008ca098311000e064c0e9809b07ce144c67c8730800f008c00e801b043a504c372844b089210f4160800f0622033c2a8836b01a60c8c2ab800d000e026c2758977048a1b2c5388a8f0fc615ba011c037003a154400780b100aa038473380232816009433a8491004e124c99c402580aa0384011940b004a134c6cc8585004f00dc00780b109220f22011c01b00aa003c1888023043a009a012c05501c2003c00d83110046087401280278326001c0e94025803a15446cd8055006e003c0588db7281611f4248933709564ce2011c01d0aa2298c53384d31515003600e8551001e0dac0fa809b07ce1b2c0118275152e)))) (q (q (ReplayFast.packedGroup 6 0x1f7c1e28d43082e223443d805504d200442b2830507564e4c07983ce80230f1407e838d07ea039cbc98cfd1a4e544c6bf400b854e065c0084007830e15540548007023206c40808187054e002c17b808f08e20014b858a2e811f033c730886b106a5e540b892ab2175002e00280a9001650c4162808f086244ba047c0550152023c0b8851d0a3e04fc16b400b808a1c6c1cb834300aa001415c82b7001209ec071800b02a60da40f981d51f7a0382071c0450e360e5c1a18055000a1f0c1a9814d01c3033c074808f02e2147428f895c819f02a4004871f2395001e080836b008a1c6c1888001025209ec067838700aa001c00280e10dee1f0c1a983bf029a1ffc58a819102560eb436581d302665854237906c81c30adc0808129019e0e1c003800500aa0004188809d0572011438d80090016054c3ff894d06d21b2c8cc81f3298208bc1df82291f7a074c070874d00ce01ec4b282d4801700141c381eb0b6207749f68226800f0ae415b80450e3600242b2830513521c5c1db80e30f06001c00540cf825209ec00081010572011438d80a900120e5c09685652cb2070409d83d3019e113c7bd413b86220ed40fc8231001504b60808129062208bc05a4129801204c403441258a3e0132091c0a91381044697c822d204101160408044820300241334061856e018408840ff81522b1207ec39101ca0adc572817e81bb0cec9c1805480c3071c3f280610d2d02f60548221212d02ce054842680bb0024b21805d05ce00647918258814726d4026408f815205c4888829926250116022808f09d20072047c4e7008b061c2a9804509de019a040c553030d016e18983ac809706b49028195260d002604080050cfe016c059808f0096098c77286cb04c2002407280a3039e4ddc38782228147098c13081b9037e06d402584030336020400280a305ee100410c812d0a9e2d5a051c04b08060204002800904c609840dc8199036a05cc02a408f84c2012c04780bd00b6028a05ec193010102ce2a8808081471484064408f8166028c02d86bd010200142a985450aaa023c3028def033a5adc3078a6b0e31023e025808e81670204002804b0cfe016c06440a381320204002867f0096002489740998a3a0132047c1cf0159020600481ab02ad016e15a80e48097039415d804b0002016c00a8009016a25fc0408a7723ad02060ad8caf00d1012e130804a80bf0ce409d80548097000402d8015001203940da81fd009602d409485552762475c7bd404b81ca0ad40048b691d8a017c9d887c702d205d4025405f81ca0ad45b4805b002a06fc0008009276203742a791d700d1016e130805b02ea036202dc26304c2002407281db037e06e412b82b500b607344bf804d01fe060c3dc800101520134334860b0d8d016e0ba8261009a016c002840107fe0ba4004960f28fe00049e3405b8002098c0728009276206ba026c33d00560152021c5590159007e0e58f5a8013002400a80a913ca010c05a896d0336007c13080e504a6013419b81cf015a016c2b0855f0869016e2ac8186809b100400286e300bd010e0ed8261001200540dc801f04c2002400a89e50086023c09e897f037e081c02687c30f721e3c4c881ef0eda1bcc1fd404d802a081c02687950a2630f4402855505561332026c8630f061ccc20c404384c2002405489e5063a02b429081ce803f098405489e51d8a100c5b4808f016602d4021804b02d2051c056400984c20024131808f0166010c05a813d13ca03640e581db037e06e40c1801f0f720154bd6833d2b8626d475e8100803f023c0598043027a004c0c240098152279420180c9033600241318ee50e4625b4036801f05ee0cac02689f70846014c309829d017a238c473861900b60b44b67405ba18e42d48b590b6809b00244f280a90806007c19582f704c625b4072819b06d61b6415381bf01923b943918cdd012e0494002804d025a048c1558080809b0b6405480a307fe43ec86390eb07321abc02d963d299620d42de884b10ce588c13b401f93ca02a4036826303360dac07286d9037e06d40ed80c91dca0024201805502be03f4b73801f009a27dc04c890f169102663f7855b02f60262026c055080605042938219121e10043f58b56803f066c1b5840300aa01340af400984c602a44f28ee5019201f40cd831706d64ddc0e7801f0012088a0cdc2611db102a60548193800a19fa00fd37713ca205c064896d003e03c20c2c2f700560bc40ec88988307081402a804d005505de2a98557030d03864e58c7118d2026c033817709fd0366510834100a9034e1988518815b00dc05680d309da2e5a069c037015a03d405280050cfe2e7c33b80d3166202d42cb913a81a7087c0568553173a03d40028b9f0cee00dc05280e5034a2dc413e83e32a7222444478b9310ee21540c984d705462e1c134869d01b24a9c69c85450406090c686942d069a2d82056c4ef006f038401b80e109ce1544056403789d600da02ac18301a6154402a80668297085420e8891120622fc40f8145291e557c109957300ae014c0358633088a20549e740d389de060c02a855101a5030e05a8fc0800b030c6748005016a0e7a002c0c3000a1fb4674822a818706143f680b10b6607b40de814b0dc605641b984cd0186173c0f1414b8fda02c42d981ed037a066c072814b04cd) (q (ReplayFast.packedGroup 6 0x2a4020805320250106253806300ca0394153845d08e6010480e90c52442014410082488083010411a901480cb00248e6900923a642cc23985eb005e473c06f946280c7018c2538009053217dc032806b00e243447ed90d908e6147401990d321ba3bc447188e90fea20fc72a95d121aa4e4c866407181ca129c14c85f700ca0a9c054845d00e23f94020925280e301942fb829900c60394153845d08e601c405e8011225200ccb2340718d4a17942d296491fcd01ae07282a70152002422e8ee500da01041d740658086018e2538031001205c414c8063219e00049284063806204ac05480d1019a0394153845d008100460548ee505ee37f404883070612048c290801080c3211c02cc8a1083d010e004801304cd00c6054800908ba0f1401d8267006200040218ec5012601c425383c5203e401418c8a3900aa426c194884302f9010e01d80a9006200042fa80e5054e002402c80612436497c9a2803300e23984021810280c3016401d80a9006200042fa800904ce0394153845d00c2018c91b85e509de3d32031c0e5054e117401d800904ce00c4000805900c21c4c05484a526d901861e280a900120d548ea807122c20c6451c805524de0304194884280b300ec018800100120a5c02c84a72399016614b803b015200c400080e5054e129c029c5f5243203e42f2404386325912018c0e5054e0f1401880a90012275c0d8810f1cc2117450b884108a61844863403b88ee08e2018c3c501ca0a9c054800908ba027414a829b03624754017805101be5f8479e8807021e21ac23c84770492063200dc01b006d002e00580e4803b001c072400b800e01649d8800a80370394003801b00ca018c3f48557003a5ecc1bf8891117e240c2a3801d00ee561caaf80472afd006e07280070aae13ac06284eb00360dfc25e8891120622fc3f380e5000e00c42a383db00f2169c06395872abe044c26a81c480630584086845d00361f9c2ab8547018a01e41bf81451fba084c29884bd00ae014c448803100e622fc4818807101655ccaaf88b111d61cec35685ed038a2544bab93cf097e167a012c02501ca010c0034025814a011c012402781520154198808f0231009604e80e5000e00ec012802708ba0a9c05480090cf2106c79e803480bb14849374027813a039400380a904ca11e4bc7402582c20394003800906d6099c324847900ba029c012837f004d0176072800706d60024133864903c2190c323809d01520b440508179225e5a64a1f40418d4a2102010c0a9001203ea005c00502ad001e010800b0082001c132801502ea0d02020c021016a0084009800900160084020806107e205d400080450e36099c02689b90312226c02e81fb017e05241b387bb288501760e582c7136a1ef4b2194430ac9010601081cb00160fc40ba80450e360e4402089b9002a27a44f780a28083002c1c8810080170084005800700260404005c021000205d400a80450e3606244dc826500aa002c054804d01b252fc03d849b2d8e0014200821f13c605540b6851b063e47fa010c0a90082099400a802100aa01ac76c80c900ba0c5c03e406b804201540208015008a1c6c0c489b904ca002c15b806b00f600ac041851f08da044203dc2b900120eac06b828480d70154054839b015e4e0c06c837d076a243c056402180820054022871b03120994054802108060e6c06e82b700f61884035800905c2590ca45828480f7061c002804104ca005401083410a3e02a420182b701ba0e6c022871b001601ac170813917c62a62035c0dd068207a448781fe8043011438d804103120994054800900423b6403586032e0a072409081fe80d703fc005405d8016147c07f4021808a1c6c020818904ca002c00482b71d360084195851f121e02cc02e806b03d607fc621809501a501ae022871b00120d840ff405d8082147c132800b0166011438d818900ba07fa010c0450e3601040c482b9056e00544dc8265009a31cc9c9828500420bd402e84cf00d10106020800b08e2002c020846b008e02a40b740618666027a020c04701522cda011c0a922fe451c14c90a2802302a49129238800f002c0038f75000e02a40008402801701a400492a700ce4ec4aa680b7008a1c6c00580a9002218c400a8265010a008c1e280d900c20e6a011c04500ce1f7c004841700d622444e58903000a039c39680230dee0d9c0204011802216b40c34011802204d2035c7df082e224448185df0e5901060338adf010d004600882f7008a1c6c00580670fbe001c1e282a704d20e441c380411a8601fc0868b7d19fa105c21f8adf05f6050c7478891111a17b40c0806b1cc221dc43d8847108a599c40c88eb10da03b4bac82cf297a046a020c00706620ccc1c38391008a1c6c00580670fbe0f141348005139601ec02083ff01560a8c42b885310b2240c4498fc516d633c468b86ff2cba1a8450040ab813a196410f85450702545414285dd008e4f1a020c00513960bdc1e283f10156151402040ab816e019a020c04500ce1f7c38d84171122223c44b88550172033c06d8037015601040cf40cf808a019c3ef81d709c62cac0a58bf48023001c15c82b700120404008800507f637f420083b304f20ec410f890704060d5c0db813700260742008c055008a350c03f82150022272c393807a8023011438d800b00ce) (ReplayFast.packedGroup 6 0x2c011800f096a00b2007c0030091002e05880550006003c00c800b166e0bf46228225096600fa00cc0550006007460d93cd05fa3112007c74301620154001845d001e049c00285550052466471085130a8a530422c836900321f0c1fe848d225d003e001800e806f000c01b8319074d00de001805c805b3f5c1838fde8047000cb1440218a3a005a00fc00302560c641808ff4802f005c18880550006004c4ae401784ca098401d8055000601ac3288e1f047a0c248ac802327d20bf2006c0090041000e023800d003e000c00a826500b100360068007800e0392006c00304ca007c00180152076005c0728003059a00341a4802d006e11dc2a88010805b0d2400f8003002a11741438005020a0c84097400d802e039400f8003002a0d040858649001a010c34e80ca802f000c00f80152076000c17082e501ca007c1ba8263002a0d0400b802d2836191c23b838b02e6035449a402d8aca0624002813910521094061401783521c3400b8ae28007039401682610006001c02a801f0072117460d82ff063200ec0224039803e0a1c002803918365e8417f40398076010201bc0f502c6026c61f8c5918de2cf40ae95272ccd000e0728003000f002c003400381ca007c016836b07220e1c1c98329000600bc07a8163013630fc62c8c6f167a05746d785a0800702c422e8007050e001409780bb000e0a1c12e82b703d2000c29c8537040616c40d1400383d20adc36081a30b62000c491402d803e099c004802d007600e2016c2f701ca007c01b810b065e012c81d8267001252c4129805725da03d4021802d00b5010e61f804302862cf202bcf2d0aae0d22025c037065e03941338253003e40ec1338f4f08ba07fc122845d001207fc0ac9303012e02ea01bc0e504ce00241298257026a0a9c00f80d90d7a012c0f386cb04ce002401b82f72962069c41a884b00ae1a9c0318913029e4ba201bcb3d167600dc2ab854702ba0d245a18b5d2c29018e17b94b101ea015c354405b8d4a4bba025c26704a609540258e1308ba152c173404b88ba0bdc02582670012036402d80d916761bc41438fcf045e0b7a02dc0091e9e015e3758c488097099c00481a7107a206409583ad01a226342c392d910b60a442e180ef261211745194045a2ba468c17e8ffa8083015400f87488073015402d818f0a360c6496c80d108de4baa00fc01f065600ea00fc01f002600e40d0839e803f00e400a8101003e010460d401f8072011400a809f03ca0cb420081b9037e007a022c039002a01040d0832d00aa0114025800b00e203d2025c039034200540208067065a015403880458c9e4c12020c039002a0cb402a8f4f0626183201cc039002602a402080450096007460d4045808a015402b826300c608dc034406380c6039202bc267001201040178208808300e402b8041037211740ad8df280af015c020c45d0081015e022810101ea015c5088f4f0c1a13d44554057a0e61a948384039807211740258056807300e400e8c1b00ad00e601c8057016201ca02bc03900da1174192805500ae002c130807705fa0994045406d80720074132806c80ef498418f915c80db00e41928055011600f402b826100ee0c7c036926080ef0c9402a82610116015c8ae803d00db0144119841080af3fec18f90748097002c60d40458616065461d4039806200e418580a90a36012c18f863702cd00e601c811700da2abc01c8117008a01b41044045800e011402b80f080db01b4039c46d006901b603690a7095e4692036c03514222a5427488aa807302a4080806d296201b40808039107a186416d8073268e41c497691a31bd205a408a8051123e4cc492e82c3267901ce036806700e31a9497791a5224a0544839406d80da11ac59b406d80da4d1489184b7267d01b6238803480d70c7c4dd405b861a016a032c66d22e5018e0988c73254d017602e83ac80c3018418c813280c302341d6405d860e491202cc03b01b1014e23c805280af1c6c0c4967e8083007410e80412726091a029c08103be0394003954d0439010e07a8c591e5a015c59e404188ba007407293b1019500ee01d84a3004d00ee2ac8027804e00c6005802f8aa2062a013c0810a3e009c188801d050e001433f839e804f007482f81751529009632286410e6e0154444810903e20fec0574021837e0d2200dc00b03150046aa68e668017004400580b5008e156400880050036002c07282a70152002422e802104ca17d40128107166e106c27788408043004400280e50012099c23b954d02ad004601d80e5054e02a4004845d0082010c00890c7246e475480f802f00a500460238043008202a4b1e800904ce00c407282a708ba17d4010805d004e016489f8011014a5d0a02ec0e5054e00c402080430042002413380a908ba41cc036805d213628e4802833104fe336c02a405d8666148402a8dfd2c51016605485f501ca0a9c0138e6100c2211c02c9124804f02a4004925f075e009c8b08a3924de0ccc02a8dfd0da1009e07280a900120ebc1538331004e09fc924830900b9018607282a700a7037c79e40218152034409580212235010e02080090062039415380a908ba00042fa804301a204ac989925900c23982020c00901ca0a9c05484a700c6019402080012026014c8e640658bea14742f94041894e018c03280e5054e))) (q (ReplayFast.packedGroup 5 0x63c00e80f504ce005c12181bf08e2316459e8c3f18de084452195912ac9003604080f7001a07fc13380530312007c011854105ce070c00c94748017003c00587790025004600880e4804b039417b8024804f0bdc01340038006047a011d02501c9008617b905e803f000c22f401985c2015200bc0032405004e0019200801f000c902400b8006481a004c03109450006003804f0002129c00184a524650006001800101f203d2001c017001e000c04f8009005d000e0078017013e002c0018013049e05d415d815b00bd004e00b800f013e005400480131c26082200bc00b001e000c06e81f50099002e0548013001600d2009c51d001e000c092400b8152002c0ba839f0a3e002e00582f7001e000c026809f002a005c009801f155e10c422e95e108de0064541401f801e000c026800b05ee005c0098015131a470a00cc2c3023a4da2009c00f0006013404f8009002e004c95f91a5042e4bba00bc4a7001e000c0268015013e0024009801701ea1a94104818b09de4bb42af855d02d5005e0078003009a027c00482408027003c0018098801f002c17b80b1001e005c776883b11d6004c00c8331066a04ac84d80032092424c11d88708033004c0058019066604ac00780b1200a000c82480170bfa0bdc03a8e308033004c0588047003e00d2009c26500160bdc00b8eed107623ac00780470162004c1988335155e000c2378edf25a609c49b940138016099400b82f700262abc0058333002e17f4007804701620bdc001846f1b263b7c9698e3103664db2009c00b04ca0bdc00b8aaf0016000c19f8013002e011c058846f166d005e0588047001e41cc019800b05ee099413085f5268a497c00b823e801f006418884a7001d007e0058003003d003e007800b008e0084132833320e21a9405880470256024c07a402180060064005801f80260cfa007c4a704ca011c003800f04c203ac92e8051008e000c95e80ed04c2497400582f7007a5ccc41a88670bee039407a82a70aee16fc16e8399026208742a8849c801f011c005826523460bdc01e9733106a21ac130800f22b9006600c8265008e02c459b4019800e03aa00bc83510d6003e1198e6080170154005800f0076000c015801500c9003e0058003001e00ec02f400f8076002c318826700aa000c00480f50056076c04486a502c9002e00b826104ca0154010800b0032003c188801e801f0154001800f06222c52007c05500460c4402a800f006d008e001846f0a42018200cc01300170084130826500aa002c00c803b003d006601d80550006018468f803708de003e00382fc801709941308017004200ec05880550006) (q (ReplayFast.packedGroup 2 0xc00a800d004e001c1af8011000a15440074005801a00840548187000a002c0374011809a001c32480250e8a1f4c0dd821c800700340038177004203d40548002801b0034000c0b104ca0002006c00d0aa2006c006400f88ee0042006c187000a020400e80f5001a063c0378013031220a4338800e8027) (ReplayFast.packedGroup 0 0x90002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37181 : (runProg 6 (evenMask 217) (s37181,get4 s37181 0) p37181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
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
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6657 := (m.poolC false [40, 45] [30] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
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
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h68 h82 h84 h86 h88 h96 h102 h104 h106 h108 h110 h120
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37181 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,(R (R Z6744 u68 68) u110 110),(R u1 Z3 1)⟩,⟨(R u79 Z755 79),Z4392,(R (R Z7234 u82 82) u110 110),(R u79 Z755 79)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5168,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2569 113),(R (R Z6015 u68 68) u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3594,(R Z6855 u68 68),(R u1 Z206 1)⟩,⟨(R Z1071 u86 86),(R Z4698 u120 120),Z7435,(R Z1071 u86 86)⟩,⟨Z1885,(R (R Z5409 u86 86) u120 120),Z1885,Z1885⟩,⟨(R (R Z2804 u86 86) u102 102),Z6167,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z447 65),Z3859,Z6972,(R u65 Z447 65)⟩,⟨Z1293,Z4866,(R Z7683 u110 110),Z1293⟩,⟨(R Z2104 u42 42),Z5615,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3030 63),Z6406,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z612 u68 68),Z4116,Z7106,(R Z612 u68 68)⟩,⟨(R Z1415 u20 20),Z5019,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R Z2345 u110 110),(R Z5780 u120 120),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3198,Z6595,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3437,(R (R Z6763 u68 68) u82 82),(R u65 Z28 65)⟩,⟨(R u79 Z789 79),Z4462,(R Z7262 u82 82),(R u79 Z789 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5314 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),Z6038,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z261,Z3639,Z6886,Z261⟩,⟨(R Z1099 u24 24),Z4732,(R Z7484 u110 110),(R Z1099 u24 24)⟩,⟨(R u38 Z1933 38),(R Z5470 u120 120),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u40 Z2865 40),(R Z6210 u82 82),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z488,Z3882,(R Z6997 u110 110),Z488⟩,⟨Z1311,Z4906,Z7720,Z1311⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5662 u96 96),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3082,Z6462,Z3082,Z3082⟩⟩,⟨⟨Z671,Z4174,(R Z7133 u110 110),Z671⟩,⟨Z1465,(R Z5074 u86 86),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5835 u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3227 u110 110),(R Z6657 u110 110),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,(R Z6808 u68 68),(R u1 Z45 1)⟩,⟨Z889,(R Z4546 u96 96),Z7298,Z889⟩,⟨Z1785,(R Z5346 u86 86),Z1785,Z1785⟩,⟨(R u84 Z2682 84),(R Z6088 u110 110),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u15 Z309 15),Z3722,(R Z6911 u82 82),(R u15 Z309 15)⟩,⟨Z1167,Z4766,Z7596,Z1167⟩,⟨Z2015,Z5531,Z2015,Z2015⟩,⟨(R u113 Z2953 113),Z6248,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z513 15),Z4011,Z7035,(R u15 Z513 15)⟩,⟨(R Z1340 u82 82),(R (R Z4949 u86 86) u120 120),(R Z7764 u110 110),(R Z1340 u82 82)⟩,⟨Z2235,(R Z5712 u96 96),Z2235,Z2235⟩,⟨(R u108 Z3111 108),(R Z6519 u110 110),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z702,(R (R Z4270 u86 86) u96 96),(R Z7169 u110 110),Z702⟩,⟨Z1497,Z5103,Z1497,Z1497⟩,⟨(R u49 Z2516 49),(R Z5870 u120 120),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3252 127),(R Z6698 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3540,(R (R Z6835 u68 68) u110 110),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4632,Z7361,(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1821,(R (R (R Z5370 u86 86) u96 96) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2739 113),Z6126,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3774,Z6935,(R u88 Z382 88)⟩,⟨Z1262,Z4828,Z7640,Z1262⟩,⟨(R u40 Z2039 40),(R Z5574 u120 120),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u106 Z3001 106),Z6292,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z565,Z4068,Z7066,Z565⟩,⟨Z1388,(R Z4988 u120 120),Z7815,Z1388⟩,⟨(R u108 Z2287 108),(R Z5748 u96 96),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3153 127),Z6558,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4312 u86 86),(R Z7194 u82 82),(R u15 Z731 15)⟩,⟨Z1514,Z5136,Z1514,Z1514⟩,⟨(R u113 Z2536 113),(R Z5968 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3270 63),(R Z6719 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3352,(R (R Z6748 u68 68) u82 82),(R u1 Z9 1)⟩,⟨(R u15 Z760 15),Z4408,(R Z7238 u82 82),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5180 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),(R Z6022 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3603,(R Z6862 u68 68),(R u65 Z221 65)⟩,⟨Z1081,Z4708,Z7443,Z1081⟩,⟨(R Z1919 u102 102),(R Z5414 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2811 63),(R Z6176 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z455,Z3863,(R Z6978 u110 110),Z455⟩,⟨Z1297,Z4881,Z7688,Z1297⟩,⟨(R u106 Z2110 106),Z5630,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3049 127),Z6416,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4128 u86 86),Z7110,(R u15 Z630 15)⟩,⟨Z1423,Z5034,Z1423,Z1423⟩,⟨Z2352,Z5784,Z2352,Z2352⟩,⟨Z3202,Z6600,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R Z6778 u68 68),(R u65 Z32 65)⟩,⟨Z811,(R Z4470 u96 96),(R Z7270 u82 82),Z811⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5327 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),Z6054,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z268,Z3647,Z6895,Z268⟩,⟨Z1141,Z4738,Z7568,Z1141⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z5503 u120 120),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R Z2881 u24 24),(R (R Z6220 u82 82) u110 110),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z496,Z3886,Z7006,Z496⟩,⟨Z1318,(R Z4910 u96 96),(R Z7729 u110 110),Z1318⟩,⟨Z2203,(R Z5669 u120 120),Z2203,Z2203⟩,⟨(R Z3094 u44 44),Z6482,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z682,Z4184,Z7137,Z682⟩,⟨Z1471,(R Z5078 u86 86),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5855,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3233 63),Z6662,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3506,(R Z6816 u68 68),(R (R Z87 u68 68) u82 82)⟩,⟨Z936,Z4568,Z7330,Z936⟩,⟨Z1796,(R Z5350 u86 86),Z1796,Z1796⟩,⟨(R u84 Z2693 84),Z6094,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u79 Z328 79),Z3747,(R Z6916 u82 82),(R u79 Z328 79)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4791 u86 86),(R Z7619 u110 110),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2025 u104 104),(R (R Z5539 u96 96) u120 120),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2961,Z6255,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z530 15),Z4028,(R Z7041 u82 82),(R u15 Z530 15)⟩,⟨Z1356,Z4966,Z7768,Z1356⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5716 u96 96),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3117 108),Z6534,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z709,(R Z4290 u86 86),(R Z7173 u82 82),Z709⟩,⟨Z1502,Z5111,Z1502,Z1502⟩,⟨(R u49 Z2524 49),Z5915,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3256 127),Z6703,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z150,Z3555,(R Z6839 u68 68),Z150⟩,⟨Z1023,(R Z4640 u120 120),Z7386,Z1023⟩,⟨Z1828,(R Z5377 u86 86),Z1828,Z1828⟩,⟨Z2750,Z6136,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z408 1),Z3800,Z6943,(R u1 Z408 1)⟩,⟨Z1268,Z4843,Z7644,Z1268⟩,⟨(R u40 (R u38 Z2043 38) 40),Z5582,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨Z3006,Z6316,Z3006,Z3006⟩⟩,⟨⟨Z579,(R Z4078 u96 96),Z7072,Z579⟩,⟨Z1393,Z5001,Z7840,Z1393⟩,⟨Z2300,Z5762,Z2300,Z2300⟩,⟨(R u127 Z3164 127),Z6566,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4330,(R Z7201 u82 82),(R u79 Z742 79)⟩,⟨Z1518,(R Z5143 u96 96),Z1518,Z1518⟩,⟨Z2541,(R Z5986 u68 68),Z2541,Z2541⟩,⟨(R u63 Z3274 63),(R Z6725 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R (R Z6753 u68 68) u82 82),(R u65 Z20 65)⟩,⟨(R u15 Z764 15),Z4420,(R Z7247 u82 82),(R u15 Z764 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5186,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2596 49),(R Z6027 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3616,(R (R Z6878 u68 68) u110 110),(R u65 Z232 65)⟩,⟨Z1085,Z4716,Z7451,Z1085⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5421,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u63 Z2824 63),(R Z6192 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z471,Z3873,Z6982,Z471⟩,⟨Z1301,Z4892,Z7694,Z1301⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5647 u120 120),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3057 127),Z6438,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4140,Z7117,(R u79 Z647 79)⟩,⟨(R u84 Z1434 84),Z5047,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u38 Z2362 38),Z5788,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3212,(R Z6615 u110 110),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,(R Z6784 u68 68),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4498,(R (R Z7287 u82 82) u110 110),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1712,(R Z5332 u86 86),Z1712,Z1712⟩,⟨Z2647,Z6064,Z2647,Z2647⟩⟩,⟨⟨(R Z295 u102 102),Z3697,Z6900,(R Z295 u102 102)⟩,⟨(R Z1153 u24 24),Z4747,Z7578,(R Z1153 u24 24)⟩,⟨(R u38 Z1941 38),(R Z5510 u96 96),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2927 49),(R Z6227 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u106 Z500 106),Z3970,(R Z7023 u110 110),(R u106 Z500 106)⟩,⟨Z1326,(R Z4918 u120 120),Z7738,Z1326⟩,⟨(R Z2214 u44 44),Z5694,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3099,Z6495,Z3099,Z3099⟩⟩,⟨⟨Z689,(R Z4258 u86 86),Z7144,Z689⟩,⟨Z1481,(R Z5086 u86 86),Z1481,Z1481⟩,⟨(R u108 Z2499 108),Z5859,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u63 Z3241 63),Z6671,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3525,(R Z6820 u68 68),(R u1 Z91 1)⟩,⟨(R Z941 u20 20),(R Z4577 u120 120),Z7343,(R Z941 u20 20)⟩,⟨Z1809,(R Z5359 u86 86),Z1809,Z1809⟩,⟨(R u49 Z2707 49),Z6099,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3760,Z6922,(R u79 Z340 79)⟩,⟨Z1238,(R Z4798 u86 86),(R Z7629 u110 110),Z1238⟩,⟨(R u40 (R u38 Z2031 38) 40),Z5546,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R Z2986 u42 42),Z6270,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4038 u120 120),(R (R Z7049 u82 82) u110 110),(R u79 Z544 79)⟩,⟨Z1370,Z4975,(R Z7791 u110 110),Z1370⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5738 u96 96),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u63 Z3126 63),Z6539,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z719 u110 110),(R Z4298 u86 86),(R (R Z7184 u82 82) u110 110),(R Z719 u110 110)⟩,⟨Z1506,Z5117,Z1506,Z1506⟩,⟨(R u113 Z2528 113),(R Z5954 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3261 127),Z6710,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3561,(R Z6845 u68 68),(R Z162 u20 20)⟩,⟨Z1044,Z4678,Z7412,Z1044⟩,⟨(R u40 Z1837 40),(R Z5381 u86 86),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u38 Z2767 38),(R Z6154 u110 110),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u1 Z420 1),Z3830,Z6960,(R u1 Z420 1)⟩,⟨Z1285,(R Z4855 u96 96),Z7651,Z1285⟩,⟨(R u40 Z2047 40),(R Z5598 u96 96),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u106 Z3010 106),(R Z6334 u110 110),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z590 u44 44),Z4098,Z7081,(R Z590 u44 44)⟩,⟨Z1398,(R (R Z5009 u96 96) u120 120),(R Z7851 u110 110),Z1398⟩,⟨Z2314,Z5766,Z2314,Z2314⟩,⟨Z3177,Z6578,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z746 79),Z4356,(R Z7218 u82 82),(R u79 Z746 79)⟩,⟨Z1532,(R Z5147 u96 96),Z1532,Z1532⟩,⟨(R u49 Z2545 49),(R Z5995 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z6731 u68 68) u82 82),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3418,(R (R Z6758 u68 68) u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z768 15),Z4440,(R Z7254 u82 82),(R u15 Z768 15)⟩,⟨Z1629,(R Z5190 u120 120),Z1629,Z1629⟩,⟨(R u49 Z2609 49),Z6032,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3620,(R Z6882 u68 68),(R u65 Z239 65)⟩,⟨Z1095,(R Z4724 u120 120),Z7459,Z1095⟩,⟨(R u38 Z1929 38),(R Z5454 u96 96),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2849 127),(R Z6199 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z483 u42 42),Z3878,Z6989,(R Z483 u42 42)⟩,⟨Z1305,Z4899,Z7703,Z1305⟩,⟨(R u106 Z2171 106),(R Z5657 u96 96),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3068,Z6450,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z658 79),Z4152,Z7125,(R u79 Z658 79)⟩,⟨Z1447,Z5052,Z1447,Z1447⟩,⟨(R Z2371 u42 42),(R Z5829 u120 120),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3221,Z6622,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,(R Z6791 u68 68),(R u1 Z41 1)⟩,⟨(R Z885 u20 20),(R Z4524 u96 96),(R Z7291 u82 82),(R Z885 u20 20)⟩,⟨(R u106 Z1758 106),(R Z5339 u86 86),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2664,Z6079,Z2664,Z2664⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3706,(R Z6905 u82 82),(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 Z1159 88),(R Z4757 u96 96),Z7587,(R u88 Z1159 88)⟩,⟨Z1977,Z5519,Z1977,Z1977⟩,⟨(R u113 Z2943 113),Z6236,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u106 Z504 106),Z3992,(R Z7031 u110 110),(R u106 Z504 106)⟩,⟨(R Z1335 u82 82),(R Z4940 u86 86),Z7746,(R Z1335 u82 82)⟩,⟨(R u108 Z2224 108),(R Z5705 u120 120),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3107 108),Z6504,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z693,(R Z4263 u86 86),(R Z7159 u110 110),Z693⟩,⟨Z1493,Z5094,Z1493,Z1493⟩,⟨(R u49 Z2511 49),Z5864,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3248 127),(R Z6692 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z113,Z3531,(R Z6828 u68 68),Z113⟩,⟨(R u84 Z951 84),Z4584,Z7351,(R u84 Z951 84)⟩,⟨Z1815,(R (R Z5363 u86 86) u96 96),Z1815,Z1815⟩,⟨(R u113 Z2731 113),Z6108,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3765,Z6929,(R u79 Z346 79)⟩,⟨Z1257,Z4818,Z7633,Z1257⟩,⟨(R u40 Z2035 40),Z5550,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R Z2991 u42 42),Z6282,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z555 79),Z4052,Z7055,(R u79 Z555 79)⟩,⟨Z1381,Z4981,Z7796,Z1381⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z5744 u96 96) u120 120),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u63 Z3139 63),Z6548,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z723 u110 110),(R Z4306 u86 86),(R Z7190 u82 82),(R Z723 u110 110)⟩,⟨Z1510,Z5128,Z1510,Z1510⟩,⟨(R u113 Z2532 113),(R Z5959 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),(R (R Z6714 u68 68) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3585,(R Z6850 u68 68),(R Z167 u20 20)⟩,⟨Z1063,Z4688,(R Z7430 u110 110),Z1063⟩,⟨(R u108 Z1858 108),(R Z5404 u86 86),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6162,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3848,Z6968,(R u65 Z434 65)⟩,⟨Z1289,Z4862,Z7665,Z1289⟩,⟨(R u40 Z2055 40),(R Z5606 u96 96),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u63 Z3019 63),Z6344,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z603,Z4108,Z7098,Z603⟩,⟨Z1406,Z5015,Z1406,Z1406⟩,⟨Z2339,(R Z5776 u120 120),Z2339,Z2339⟩,⟨Z3194,(R Z6588 u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z750 79),Z4368,(R Z7226 u82 82),(R u79 Z750 79)⟩,⟨(R (R Z1547 u86 86) u96 96),Z5153,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2549 49),(R Z6006 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3320,(R Z6737 u68 68),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3328,(R Z6745 u68 68),(R u1 Z4 1)⟩,⟨(R u79 Z757 79),Z4400,(R Z7235 u82 82),(R u79 Z757 79)⟩,⟨Z1553,(R Z5169 u120 120),Z1553,Z1553⟩,⟨(R u113 Z2570 113),(R (R Z6016 u68 68) u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3595,(R (R Z6859 u68 68) u110 110),(R u1 Z207 1)⟩,⟨(R Z1072 u86 86),(R Z4700 u120 120),(R Z7440 u110 110),(R Z1072 u86 86)⟩,⟨Z1911,(R Z5411 u86 86),Z1911,Z1911⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R Z6170 u82 82),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z449 65),Z3860,Z6973,(R u65 Z449 65)⟩,⟨Z1294,Z4867,(R Z7684 u110 110),Z1294⟩,⟨(R Z2105 u42 42),Z5616,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3035 63),Z6410,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z618,Z4118,Z7107,Z618⟩,⟨(R Z1416 u20 20),Z5020,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2347,Z5781,Z2347,Z2347⟩,⟨Z3199,Z6596,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3451,(R Z6769 u68 68),(R u65 Z29 65)⟩,⟨(R u79 Z791 79),Z4464,(R Z7263 u82 82),(R u79 Z791 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5315 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),Z6040,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3641,Z6888,(R u38 Z262 38)⟩,⟨(R Z1100 u24 24),Z4733,Z7486,(R Z1100 u24 24)⟩,⟨(R u38 Z1934 38),Z5471,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2870,(R Z6212 u82 82),Z2870,Z2870⟩⟩,⟨⟨Z491,Z3883,Z6998,Z491⟩,⟨Z1314,Z4907,Z7721,Z1314⟩,⟨(R u106 Z2182 106),Z5664,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3086,Z6470,Z3086,Z3086⟩⟩,⟨⟨Z676,Z4176,Z7134,Z676⟩,⟨Z1468,(R Z5075 u86 86),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5836 u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3228 u110 110),(R Z6658 u110 110),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,(R Z6809 u68 68),(R u65 Z66 65)⟩,⟨Z917,(R Z4548 u96 96),Z7305,Z917⟩,⟨Z1786,(R Z5347 u86 86),Z1786,Z1786⟩,⟨(R u84 Z2683 84),Z6090,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u15 Z314 15),Z3724,(R (R Z6913 u82 82) u110 110),(R u15 Z314 15)⟩,⟨Z1168,(R Z4786 u86 86),Z7602,Z1168⟩,⟨Z2016,(R Z5532 u96 96),Z2016,Z2016⟩,⟨(R u113 Z2955 113),Z6250,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4012,Z7036,(R u15 Z518 15)⟩,⟨Z1341,(R Z4950 u86 86),(R Z7765 u110 110),Z1341⟩,⟨Z2241,(R Z5713 u96 96),Z2241,Z2241⟩,⟨(R u108 Z3113 108),(R Z6520 u110 110),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z703,(R (R Z4271 u86 86) u96 96),Z7170,Z703⟩,⟨Z1499,(R Z5104 u96 96),Z1499,Z1499⟩,⟨(R u49 Z2517 49),Z5871,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3253 127),(R Z6699 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3542,(R Z6836 u68 68),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4634,Z7368,(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1822,(R (R Z5371 u86 86) u96 96),Z1822,Z1822⟩,⟨(R u113 Z2743 113),Z6130,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3793,Z6936,(R u88 Z393 88)⟩,⟨Z1264,Z4834,Z7641,Z1264⟩,⟨(R u40 Z2040 40),Z5577,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u106 Z3003 106),Z6298,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z567,Z4070,Z7067,Z567⟩,⟨Z1389,Z4989,(R Z7837 u110 110),Z1389⟩,⟨(R u108 Z2288 108),(R Z5749 u96 96),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u127 Z3154 127),Z6559,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4316,(R (R Z7198 u82 82) u110 110),(R u15 Z732 15)⟩,⟨Z1515,Z5137,Z1515,Z1515⟩,⟨(R u113 Z2537 113),(R Z5970 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3271 63),(R Z6720 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3355,(R (R Z6749 u68 68) u82 82),(R u1 Z12 1)⟩,⟨(R u15 Z761 15),(R Z4410 u120 120),(R (R Z7244 u82 82) u110 110),(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5183,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2593 u82 82),(R Z6023 u68 68),(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u65 Z225 65),Z3613,(R (R Z6870 u68 68) u110 110),(R u65 Z225 65)⟩,⟨Z1082,(R Z4710 u120 120),Z7444,Z1082⟩,⟨(R Z1920 u102 102),(R (R Z5415 u86 86) u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2814 63),(R Z6182 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z459,Z3864,Z6979,Z459⟩,⟨Z1298,Z4889,Z7689,Z1298⟩,⟨(R u106 Z2115 106),Z5638,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3050 127),Z6426,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4132,(R Z7114 u110 110),(R u15 Z634 15)⟩,⟨Z1424,Z5042,Z1424,Z1424⟩,⟨(R u38 Z2356 38),Z5785,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3203,Z6606,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R Z6781 u68 68),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4476,(R (R Z7279 u82 82) u110 110),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5328 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),Z6058,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z275,Z3649,(R Z6897 u110 110),Z275⟩,⟨Z1142,(R Z4740 u96 96),Z7575,Z1142⟩,⟨(R u40 (R u38 Z1938 38) 40),Z5504,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨Z2912,(R Z6222 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z497,Z3903,Z7007,Z497⟩,⟨Z1320,Z4911,Z7730,Z1320⟩,⟨(R Z2210 u44 44),Z5670,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3095 u44 44),Z6486,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z683,Z4186,(R Z7141 u110 110),Z683⟩,⟨Z1478,(R Z5082 u86 86),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5856,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3235 63),Z6667,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z88,Z3517,(R Z6817 u68 68),Z88⟩,⟨(R Z938 u20 20),Z4572,Z7331,(R Z938 u20 20)⟩,⟨Z1797,(R Z5351 u86 86),Z1797,Z1797⟩,⟨(R Z2694 u120 120),Z6095,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u79 Z331 79),Z3756,Z6917,(R u79 Z331 79)⟩,⟨(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120),(R Z4795 u86 86),Z7621,(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120)⟩,⟨(R Z2027 u104 104),(R Z5540 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2965,Z6256,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),Z4032,(R Z7042 u82 82),(R u15 Z531 15)⟩,⟨Z1364,(R Z4968 u96 96),Z7773,Z1364⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5728 u96 96),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3119,Z6535,Z3119,Z3119⟩⟩,⟨⟨Z711,(R Z4292 u86 86),(R Z7177 u82 82),Z711⟩,⟨Z1503,(R Z5112 u120 120),Z1503,Z1503⟩,⟨(R u113 Z2525 113),Z5918,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),Z6704,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z152,Z3557,(R Z6840 u68 68),Z152⟩,⟨Z1025,Z4644,(R Z7393 u110 110),Z1025⟩,⟨(R u40 Z1830 40),(R Z5378 u86 86),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2753,Z6138,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z411 1),Z3823,Z6944,(R u1 Z411 1)⟩,⟨Z1274,(R Z4849 u96 96),(R Z7648 u110 110),Z1274⟩,⟨(R u40 (R u38 Z2044 38) 40),Z5583,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u106 Z3007 106),Z6320,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z582,(R Z4080 u96 96),Z7073,Z582⟩,⟨Z1394,(R Z5002 u96 96),Z7842,Z1394⟩,⟨Z2301,Z5763,Z2301,Z2301⟩,⟨(R u127 Z3165 127),Z6567,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4332,(R Z7215 u82 82),(R u79 Z743 79)⟩,⟨Z1519,(R Z5144 u96 96),Z1519,Z1519⟩,⟨(R u49 Z2542 49),(R Z5990 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3291 127),(R (R Z6727 u68 68) u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R (R Z6754 u68 68) u82 82),(R u65 Z21 65)⟩,⟨(R u15 Z765 15),(R Z4426 u96 96),(R Z7248 u82 82),(R u15 Z765 15)⟩,⟨Z1625,(R Z5187 u120 120),Z1625,Z1625⟩,⟨(R u49 Z2597 49),(R Z6028 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3617,(R (R Z6879 u68 68) u110 110),(R u65 Z233 65)⟩,⟨Z1086,Z4718,Z7455,Z1086⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5438,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u63 Z2826 63),(R Z6194 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z473,Z3874,Z6984,Z473⟩,⟨Z1302,Z4893,Z7695,Z1302⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5648,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3061 127),Z6442,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4142,Z7118,(R u79 Z648 79)⟩,⟨(R u84 Z1435 84),(R Z5048 u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u38 Z2363 38),Z5824,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3214,(R Z6616 u110 110),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3467,(R Z6785 u68 68),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4502 u120 120),(R (R Z7288 u82 82) u110 110),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1736 u42 42),(R Z5334 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2652,Z6068,Z2652,Z2652⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3699,(R Z6901 u82 82),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1154 u24 24),(R Z4748 u120 120),(R Z7584 u110 110),(R Z1154 u24 24)⟩,⟨(R u38 Z1942 38),Z5511,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2929 49),(R Z6228 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u106 Z501 106),Z3976,Z7024,(R u106 Z501 106)⟩,⟨Z1327,Z4919,Z7739,Z1327⟩,⟨(R u108 Z2217 108),(R Z5702 u120 120),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3100 108),Z6496,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z690,(R Z4259 u86 86),(R Z7148 u110 110),Z690⟩,⟨Z1482,(R Z5087 u86 86),Z1482,Z1482⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z5860 u120 120),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u63 Z3242 63),Z6672,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3527,(R (R Z6825 u68 68) u110 110),(R u1 Z92 1)⟩,⟨(R u84 Z948 84),(R Z4578 u120 120),Z7344,(R u84 Z948 84)⟩,⟨Z1812,(R (R Z5360 u86 86) u120 120),Z1812,Z1812⟩,⟨(R u49 Z2713 49),Z6100,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3762,Z6923,(R u79 Z341 79)⟩,⟨Z1241,Z4813,Z7630,Z1241⟩,⟨(R u40 (R u38 Z2032 38) 40),Z5547,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨Z2987,Z6272,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z545 79),(R Z4040 u120 120),(R Z7050 u82 82),(R u79 Z545 79)⟩,⟨Z1371,(R Z4976 u120 120),(R Z7792 u110 110),Z1371⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5739 u96 96),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3127 63),Z6540,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z720 u110 110),(R Z4300 u86 86),(R Z7185 u82 82),(R Z720 u110 110)⟩,⟨Z1507,Z5123,Z1507,Z1507⟩,⟨(R u113 Z2529 113),(R Z5955 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3263 127),Z6711,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3566,(R Z6846 u68 68),(R Z164 u20 20)⟩,⟨Z1046,Z4680,Z7422,Z1046⟩,⟨(R u108 Z1846 108),(R Z5393 u86 86),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2768,(R Z6155 u110 110),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z421 1),Z3832,Z6961,(R u1 Z421 1)⟩,⟨Z1286,(R (R Z4856 u96 96) u120 120),Z7657,Z1286⟩,⟨(R u40 Z2048 40),(R Z5600 u96 96),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u106 Z3011 106),(R Z6336 u110 110),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z594,Z4100,Z7095,Z594⟩,⟨Z1400,(R Z5010 u96 96),Z7852,Z1400⟩,⟨Z2318,Z5767,Z2318,Z2318⟩,⟨Z3183,Z6580,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z747 79),(R Z4358 u120 120),(R (R Z7223 u82 82) u110 110),(R u79 Z747 79)⟩,⟨Z1533,Z5149,Z1533,Z1533⟩,⟨(R u49 Z2546 49),(R Z5996 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3317,(R Z6733 u68 68),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3420,(R (R (R Z6760 u68 68) u82 82) u110 110),(R u65 Z25 65)⟩,⟨(R u79 Z785 79),Z4452,(R Z7255 u82 82),(R u79 Z785 79)⟩,⟨(R Z1630 u24 24),(R Z5191 u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2610 49),(R Z6034 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z244,Z3632,(R Z6883 u68 68),Z244⟩,⟨Z1096,(R Z4726 u120 120),Z7460,Z1096⟩,⟨(R u38 Z1930 38),(R Z5460 u96 96),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2850 127),(R Z6200 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z484 u42 42),Z3879,Z6990,(R Z484 u42 42)⟩,⟨Z1306,(R Z4901 u120 120),(R Z7708 u110 110),Z1306⟩,⟨(R u106 Z2172 106),(R Z5659 u96 96),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3071,Z6454,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z659 79),Z4160,Z7126,(R u79 Z659 79)⟩,⟨Z1452,Z5053,Z1452,Z1452⟩,⟨Z2401,(R Z5832 u120 120),Z2401,Z2401⟩,⟨(R Z3224 u110 110),Z6623,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3493,(R Z6792 u68 68),(R u1 Z42 1)⟩,⟨(R Z886 u20 20),(R Z4538 u96 96),(R Z7292 u82 82),(R Z886 u20 20)⟩,⟨(R Z1761 u102 102),(R Z5340 u86 86),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2670 u20 20),(R Z6085 u110 110),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z300,Z3716,(R Z6906 u82 82),Z300⟩,⟨(R u88 Z1161 88),Z4758,Z7588,(R u88 Z1161 88)⟩,⟨(R u40 Z1978 40),(R Z5521 u96 96),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2946 113),Z6242,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u106 Z505 106),Z3996,(R Z7032 u110 110),(R u106 Z505 106)⟩,⟨(R Z1336 u82 82),(R (R Z4941 u86 86) u96 96),(R Z7755 u110 110),(R Z1336 u82 82)⟩,⟨(R u108 Z2225 108),(R Z5706 u120 120),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3108,Z6510,Z3108,Z3108⟩⟩,⟨⟨Z694,(R Z4264 u86 86),Z7161,Z694⟩,⟨Z1494,Z5096,Z1494,Z1494⟩,⟨(R u49 Z2512 49),Z5865,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3249 127),(R Z6694 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3533,(R Z6829 u68 68),(R u65 Z126 65)⟩,⟨(R u84 Z952 84),Z4586,Z7354,(R u84 Z952 84)⟩,⟨Z1817,(R (R Z5365 u86 86) u96 96),Z1817,Z1817⟩,⟨(R u113 Z2732 113),Z6110,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z353,Z3767,Z6930,Z353⟩,⟨Z1259,Z4822,Z7634,Z1259⟩,⟨(R u40 Z2036 40),Z5562,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u106 Z2994 106),Z6286,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4058 u86 86),Z7057,(R u79 Z556 79)⟩,⟨Z1382,Z4983,(R Z7804 u110 110),Z1382⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5745 u96 96),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3140 63),(R Z6554 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4307 u86 86),(R Z7191 u82 82),(R u15 Z726 15)⟩,⟨Z1511,Z5132,Z1511,Z1511⟩,⟨(R u113 Z2533 113),(R Z5960 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3267 63),(R Z6715 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z194,Z3589,(R (R Z6852 u68 68) u110 110),Z194⟩,⟨Z1064,Z4692,Z7432,Z1064⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z5405 u86 86) u120 120),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6163,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3849,Z6969,(R u65 Z437 65)⟩,⟨Z1290,Z4863,(R Z7674 u110 110),Z1290⟩,⟨Z2083,Z5609,Z2083,Z2083⟩,⟨(R u63 Z3023 63),Z6346,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4110 u120 120),(R Z7103 u110 110),(R u108 Z604 108)⟩,⟨Z1407,Z5016,Z1407,Z1407⟩,⟨(R Z2342 u110 110),Z5777,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3195,Z6590,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z751 79),Z4374,(R Z7227 u82 82),(R u79 Z751 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5154 u120 120),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2550 49),(R Z6007 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3323,(R Z6738 u68 68),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3345,(R Z6746 u68 68),(R u1 Z5 1)⟩,⟨Z758,Z4404,(R Z7236 u82 82),Z758⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5178,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2572 113),(R Z6018 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3598,(R Z6860 u68 68),(R u1 Z211 1)⟩,⟨(R Z1074 u86 86),Z4704,Z7441,(R Z1074 u86 86)⟩,⟨Z1912,(R (R Z5412 u86 86) u120 120),Z1912,Z1912⟩,⟨Z2806,(R Z6172 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z450 65),Z3861,Z6974,(R u65 Z450 65)⟩,⟨Z1295,Z4879,Z7685,Z1295⟩,⟨(R Z2107 u42 42),Z5628,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3037 63),Z6411,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4120,Z7108,(R u15 Z621 15)⟩,⟨(R Z1418 u20 20),Z5032,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u38 Z2350 38),Z5782,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3200,Z6598,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3452,(R Z6773 u68 68),(R u65 Z30 65)⟩,⟨(R u79 Z793 79),Z4466,(R Z7264 u82 82),(R u79 Z793 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5316 u86 86) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),Z6042,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3642,Z6890,(R u38 Z263 38)⟩,⟨(R Z1102 u24 24),(R Z4735 u86 86),Z7488,(R Z1102 u24 24)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5472,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u40 Z2871 40),(R (R Z6218 u82 82) u110 110),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u106 Z492 106),Z3884,Z6999,(R u106 Z492 106)⟩,⟨Z1315,Z4908,(R Z7727 u110 110),Z1315⟩,⟨(R (R u106 Z2187 106) u110 110),Z5666,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3092 u44 44),(R Z6478 u110 110),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z677,(R Z4178 u120 120),Z7135,Z677⟩,⟨Z1469,(R Z5076 u86 86),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5853,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3229 u110 110),(R Z6659 u110 110),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3503,(R (R Z6814 u68 68) u110 110),(R u65 Z68 65)⟩,⟨Z934,(R Z4550 u96 96),Z7321,Z934⟩,⟨Z1788,(R Z5348 u86 86),Z1788,Z1788⟩,⟨(R u84 Z2688 84),Z6091,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u15 Z317 15),Z3735,(R Z6914 u82 82),(R u15 Z317 15)⟩,⟨Z1171,(R (R Z4788 u86 86) u96 96),Z7604,Z1171⟩,⟨Z2019,(R Z5537 u96 96),Z2019,Z2019⟩,⟨(R u113 Z2956 113),Z6252,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4018,(R Z7038 u82 82),(R u15 Z519 15)⟩,⟨Z1343,(R Z4951 u86 86),Z7766,Z1343⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z5714 u96 96) u120 120),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u108 Z3114 108),Z6522,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z705,(R Z4274 u86 86),Z7171,Z705⟩,⟨Z1500,Z5105,Z1500,Z1500⟩,⟨(R u49 Z2518 49),(R Z5872 u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3254 127),(R Z6700 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3543,(R Z6837 u68 68),(R Z139 u68 68)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4636,Z7375,(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u40 Z1824 40),(R (R Z5372 u86 86) u96 96),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2744 113),Z6131,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3794,Z6937,(R (R Z401 u68 68) u104 104)⟩,⟨Z1265,Z4836,Z7642,Z1265⟩,⟨(R u40 (R u38 Z2041 38) 40),Z5580,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨Z3004,Z6310,Z3004,Z3004⟩⟩,⟨⟨Z573,Z4072,Z7069,Z573⟩,⟨Z1390,(R Z4991 u96 96),(R Z7838 u110 110),Z1390⟩,⟨(R u108 Z2293 108),(R (R Z5750 u96 96) u120 120),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u127 Z3162 127),Z6562,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4320,(R Z7199 u82 82),(R u15 Z737 15)⟩,⟨Z1516,(R Z5138 u96 96),Z1516,Z1516⟩,⟨(R u113 Z2538 113),(R Z5978 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3272 63),(R Z6721 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R (R Z6751 u68 68) u82 82),(R u1 Z18 1)⟩,⟨(R u15 Z762 15),(R Z4412 u120 120),(R Z7245 u82 82),(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5184 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,(R Z6025 u68 68),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z226 65),Z3614,(R Z6871 u68 68),(R u65 Z226 65)⟩,⟨Z1083,(R Z4712 u120 120),(R Z7449 u110 110),Z1083⟩,⟨(R Z1922 u102 102),(R (R Z5416 u86 86) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2815 63),(R Z6186 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z462,Z3866,Z6980,Z462⟩,⟨Z1299,Z4890,Z7691,Z1299⟩,⟨(R u106 Z2116 106),(R Z5640 u120 120),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3051 127),(R Z6434 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4134,Z7115,(R u79 Z645 79)⟩,⟨(R u84 Z1428 84),Z5043,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u38 Z2357 38),(R Z5786 u120 120),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3208,Z6608,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z35,Z3463,(R Z6782 u68 68),Z35⟩,⟨(R u49 (R u1 Z827 1) 49),Z4494,(R Z7280 u82 82),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5329 u86 86) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),Z6062,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z284,Z3651,Z6898,Z284⟩,⟨(R Z1150 u24 24),Z4741,Z7576,(R Z1150 u24 24)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z5506 u120 120),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u49 Z2920 49),(R Z6225 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u106 Z498 106),(R Z3911 u86 86),(R Z7012 u110 110),(R u106 Z498 106)⟩,⟨Z1321,Z4916,Z7732,Z1321⟩,⟨(R Z2211 u44 44),Z5671,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3096 u44 44),Z6490,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z685,Z4188,Z7142,Z685⟩,⟨Z1479,(R Z5084 u86 86),Z1479,Z1479⟩,⟨Z2454,(R Z5857 u120 120),Z2454,Z2454⟩,⟨(R u63 Z3237 63),Z6668,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3521,(R Z6818 u68 68),(R u1 Z89 1)⟩,⟨(R Z939 u20 20),Z4574,Z7332,(R Z939 u20 20)⟩,⟨Z1798,(R (R Z5352 u86 86) u96 96),Z1798,Z1798⟩,⟨Z2700,Z6096,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z334 79),Z3758,Z6919,(R u79 Z334 79)⟩,⟨Z1235,(R (R Z4796 u86 86) u120 120),(R Z7627 u110 110),Z1235⟩,⟨(R Z2028 u104 104),(R Z5541 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2966,Z6260,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z539 79),Z4034,(R Z7043 u82 82),(R u79 Z539 79)⟩,⟨Z1366,Z4969,Z7784,Z1366⟩,⟨(R u108 Z2273 108),(R (R Z5729 u96 96) u120 120),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3124,Z6536,Z3124,Z3124⟩⟩,⟨⟨Z714,(R Z4294 u86 86),(R Z7178 u82 82),Z714⟩,⟨Z1504,Z5114,Z1504,Z1504⟩,⟨(R u113 Z2526 113),Z5943,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3259 127),Z6706,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z156,Z3559,(R Z6842 u68 68),Z156⟩,⟨Z1027,Z4648,Z7395,Z1027⟩,⟨(R u40 Z1831 40),(R (R Z5379 u86 86) u120 120),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u38 Z2761 38),Z6140,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u1 Z414 1),Z3826,Z6945,(R u1 Z414 1)⟩,⟨Z1282,(R Z4851 u96 96),Z7649,Z1282⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z5584 u120 120),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u106 Z3008 106),Z6326,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z587 u44 44),Z4084,(R Z7078 u110 110),(R Z587 u44 44)⟩,⟨Z1395,(R Z5004 u96 96),(R Z7849 u110 110),Z1395⟩,⟨Z2302,Z5764,Z2302,Z2302⟩,⟨(R u127 Z3166 127),Z6570,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4340,(R Z7216 u82 82),(R u79 Z744 79)⟩,⟨Z1520,(R (R Z5145 u96 96) u120 120),Z1520,Z1520⟩,⟨(R u49 Z2543 49),(R Z5991 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3293 127),(R Z6728 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,(R (R Z6755 u68 68) u82 82),(R u65 Z22 65)⟩,⟨(R u15 Z766 15),(R Z4428 u96 96),(R Z7249 u82 82),(R u15 Z766 15)⟩,⟨(R Z1627 u24 24),Z5188,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2598 49),Z6030,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3618,(R (R Z6880 u68 68) u110 110),(R u65 Z237 65)⟩,⟨Z1093,Z4720,(R Z7457 u110 110),Z1093⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5439,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u127 Z2846 127),(R Z6195 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z481 u42 42),Z3875,Z6986,(R Z481 u42 42)⟩,⟨Z1303,Z4894,Z7696,Z1303⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5650 u120 120),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3062 127),Z6444,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4144,Z7120,(R u79 Z656 79)⟩,⟨(R u84 Z1440 84),Z5050,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2364,(R Z5825 u120 120),Z2364,Z2364⟩,⟨Z3216,Z6618,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,(R (R Z6789 u68 68) u110 110),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4510,(R (R Z7289 u82 82) u110 110),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z1752 106),(R Z5336 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2655,Z6072,Z2655,Z2655⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3703,(R Z6902 u82 82),(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 Z1156 88),Z4749,Z7585,(R u88 Z1156 88)⟩,⟨(R u38 Z1943 38),Z5517,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2932 49),(R Z6230 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z502,Z3980,Z7025,Z502⟩,⟨Z1330,(R Z4938 u86 86),Z7740,Z1330⟩,⟨(R u108 Z2219 108),Z5703,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3101,Z6498,Z3101,Z3101⟩⟩,⟨⟨Z691,(R Z4260 u86 86),Z7150,Z691⟩,⟨Z1490,Z5089,Z1490,Z1490⟩,⟨(R u49 Z2509 49),(R Z5861 u120 120),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3244 63),(R Z6690 u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3528,(R Z6826 u68 68),(R u1 Z101 1)⟩,⟨(R u84 Z949 84),(R Z4579 u120 120),(R Z7349 u110 110),(R u84 Z949 84)⟩,⟨Z1813,(R Z5361 u86 86),Z1813,Z1813⟩,⟨(R u49 Z2719 49),(R Z6102 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3763,Z6924,(R u79 Z343 79)⟩,⟨Z1247,(R Z4815 u96 96),Z7631,Z1247⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z5548 u120 120),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R Z2989 u42 42),(R Z6278 u110 110),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z550 79),Z4044,(R Z7051 u82 82),(R u79 Z550 79)⟩,⟨Z1375,Z4977,Z7794,Z1375⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z5740 u96 96) u120 120),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3128 63),Z6546,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4302 u86 86) u120 120),(R Z7186 u82 82),(R Z721 u110 110)⟩,⟨Z1508,Z5125,Z1508,Z1508⟩,⟨(R u113 Z2530 113),(R Z5957 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3264,Z6712,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3572,(R Z6847 u68 68),(R Z165 u20 20)⟩,⟨Z1048,(R Z4682 u120 120),Z7423,Z1048⟩,⟨Z1847,(R (R Z5394 u86 86) u120 120),Z1847,Z1847⟩,⟨(R u38 Z2769 38),(R Z6156 u110 110),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u1 Z424 1),Z3842,Z6965,(R u1 Z424 1)⟩,⟨Z1287,(R Z4857 u96 96),Z7658,Z1287⟩,⟨(R u40 Z2049 40),(R Z5604 u96 96),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z3013,Z6338,Z3013,Z3013⟩⟩,⟨⟨(R u108 Z595 108),Z4104,Z7096,(R u108 Z595 108)⟩,⟨Z1401,(R Z5011 u96 96),Z1401,Z1401⟩,⟨Z2319,Z5774,Z2319,Z2319⟩,⟨Z3184,(R Z6586 u110 110),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z748 79),(R Z4360 u120 120),(R Z7224 u82 82),(R u79 Z748 79)⟩,⟨Z1536,Z5151,Z1536,Z1536⟩,⟨(R u49 Z2547 49),(R Z5998 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3318,(R Z6735 u68 68),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3432,(R (R Z6761 u68 68) u82 82),(R u65 Z26 65)⟩,⟨(R u79 Z786 79),Z4456,(R Z7256 u82 82),(R u79 Z786 79)⟩,⟨(R Z1631 u24 24),Z5192,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2621 113),(R Z6035 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z247,Z3633,(R Z6884 u82 82),Z247⟩,⟨(R Z1097 u24 24),(R Z4728 u120 120),Z7466,(R Z1097 u24 24)⟩,⟨(R u38 Z1931 38),(R Z5463 u96 96),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2852 127),(R Z6202 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z485 u42 42),Z3880,Z6991,(R Z485 u42 42)⟩,⟨Z1307,(R Z4902 u120 120),Z7710,Z1307⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z5660 u96 96) u120 120),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3073,Z6455,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z660 79),Z4168,Z7127,(R u79 Z660 79)⟩,⟨Z1456,(R Z5054 u120 120),Z1456,Z1456⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5833,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3225,Z6624,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,(R Z6806 u68 68),(R u1 Z43 1)⟩,⟨(R Z887 u20 20),(R (R Z4542 u96 96) u120 120),Z7296,(R Z887 u20 20)⟩,⟨Z1765,(R (R Z5341 u86 86) u96 96),Z1765,Z1765⟩,⟨(R Z2671 u20 20),(R Z6086 u110 110),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u15 Z302 15),Z3718,(R Z6907 u82 82),(R u15 Z302 15)⟩,⟨(R u88 Z1162 88),Z4762,Z7594,(R u88 Z1162 88)⟩,⟨(R u40 Z1983 40),Z5522,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2947 113),Z6244,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z506,Z4000,(R Z7033 u110 110),Z506⟩,⟨(R Z1338 u82 82),(R Z4942 u86 86),Z7756,(R Z1338 u82 82)⟩,⟨Z2229,(R Z5709 u96 96),Z2229,Z2229⟩,⟨(R u108 Z3109 108),Z6512,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z695,(R Z4266 u86 86),(R Z7167 u110 110),Z695⟩,⟨Z1495,Z5098,Z1495,Z1495⟩,⟨(R u49 Z2514 49),(R Z5866 u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3250 127),(R Z6695 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3536,(R Z6830 u68 68),(R u65 Z127 65)⟩,⟨Z961,Z4588,Z7359,Z961⟩,⟨Z1818,(R (R Z5367 u86 86) u96 96),Z1818,Z1818⟩,⟨(R u113 Z2733 113),Z6118,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u40 Z360 40),Z3771,Z6931,(R u40 Z360 40)⟩,⟨Z1260,(R Z4823 u120 120),Z7637,Z1260⟩,⟨(R u40 Z2037 40),(R Z5563 u120 120),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2995,Z6288,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z557 79),(R Z4059 u86 86),Z7058,(R u79 Z557 79)⟩,⟨Z1383,Z4985,(R Z7812 u110 110),Z1383⟩,⟨(R u108 Z2285 108),(R Z5746 u96 96),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u127 Z3151 127),(R Z6555 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4308 u86 86),(R Z7192 u82 82),(R u15 Z728 15)⟩,⟨Z1512,Z5134,Z1512,Z1512⟩,⟨(R u113 Z2534 113),(R (R Z5962 u68 68) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),(R Z6716 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3591,(R Z6853 u68 68),(R u1 Z200 1)⟩,⟨Z1065,Z4694,Z7433,Z1065⟩,⟨(R u38 Z1873 38),(R Z5407 u86 86),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6164,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3854,Z6970,(R u65 Z440 65)⟩,⟨Z1291,Z4864,Z7676,Z1291⟩,⟨Z2095,Z5613,Z2095,Z2095⟩,⟨(R u63 Z3024 63),Z6348,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4112 u120 120),Z7104,(R u108 Z607 108)⟩,⟨Z1410,Z5017,Z1410,Z1410⟩,⟨(R Z2343 u110 110),Z5778,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3196,Z6591,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z752 79),(R Z4380 u96 96),(R Z7228 u82 82),(R u79 Z752 79)⟩,⟨(R Z1549 u96 96),Z5155,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2551 49),(R (R Z6013 u68 68) u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3324,(R Z6739 u68 68),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3351,(R Z6747 u68 68),(R u1 Z6 1)⟩,⟨(R u15 Z759 15),Z4406,(R Z7237 u82 82),(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5179,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2573 113),(R Z6019 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3602,(R Z6861 u68 68),(R u1 Z213 1)⟩,⟨Z1075,Z4706,Z7442,Z1075⟩,⟨(R Z1918 u102 102),(R Z5413 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2808 63),(R Z6174 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3862,Z6976,(R u65 Z452 65)⟩,⟨Z1296,(R Z4880 u120 120),Z7687,Z1296⟩,⟨(R Z2108 u42 42),(R Z5629 u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3045 127),Z6414,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4126 u86 86),Z7109,(R u15 Z622 15)⟩,⟨(R u84 Z1422 84),(R Z5033 u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2351,(R Z5783 u120 120),Z2351,Z2351⟩,⟨Z3201,Z6599,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,(R Z6777 u68 68),(R u65 Z31 65)⟩,⟨(R Z810 u96 96),Z4468,(R (R Z7268 u82 82) u110 110),(R Z810 u96 96)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5324 u86 86) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z6050,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3644,Z6891,(R u38 Z267 38)⟩,⟨Z1129,Z4737,Z7567,Z1129⟩,⟨(R u40 (R u38 Z1936 38) 40),Z5495,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u40 Z2876 40),(R (R Z6219 u82 82) u110 110),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u106 Z495 106),Z3885,Z7000,(R u106 Z495 106)⟩,⟨Z1317,Z4909,(R Z7728 u110 110),Z1317⟩,⟨Z2189,Z5668,Z2189,Z2189⟩,⟨Z3093,(R Z6480 u110 110),Z3093,Z3093⟩⟩,⟨⟨Z679,(R Z4180 u120 120),Z7136,Z679⟩,⟨Z1470,(R (R Z5077 u86 86) u96 96),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5854 u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3232 63),(R Z6660 u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3505,(R Z6815 u68 68),(R u65 Z70 65)⟩,⟨Z935,Z4560,Z7322,Z935⟩,⟨Z1789,(R (R Z5349 u86 86) u120 120),Z1789,Z1789⟩,⟨(R u84 Z2689 84),Z6092,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u15 Z320 15),Z3739,(R Z6915 u82 82),(R u15 Z320 15)⟩,⟨Z1181,(R Z4789 u86 86),Z7611,Z1181⟩,⟨(R Z2024 u104 104),(R Z5538 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2958 113),Z6254,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4020,(R Z7040 u82 82),(R u15 Z524 15)⟩,⟨Z1355,Z4956,Z7767,Z1355⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5715 u96 96),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u108 Z3116 108),Z6530,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z708,(R Z4276 u86 86),Z7172,Z708⟩,⟨Z1501,Z5110,Z1501,Z1501⟩,⟨(R u49 Z2521 49),Z5890,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3255 127),Z6702,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z146,Z3553,(R Z6838 u68 68),Z146⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R Z4638 u120 120),(R Z7384 u110 110),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R u40 Z1825 40),(R Z5374 u86 86),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2745 113),Z6135,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z406,Z3799,(R Z6942 u110 110),Z406⟩,⟨Z1267,Z4839,Z7643,Z1267⟩,⟨(R u40 (R u38 Z2042 38) 40),(R Z5581 u120 120),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u106 Z3005 106),Z6314,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z576,Z4076,Z7070,Z576⟩,⟨Z1392,Z4992,(R Z7839 u110 110),Z1392⟩,⟨Z2295,(R (R Z5751 u96 96) u120 120),Z2295,Z2295⟩,⟨(R u127 Z3163 127),Z6563,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4324,(R Z7200 u82 82),(R u15 Z741 15)⟩,⟨Z1517,(R Z5142 u96 96),Z1517,Z1517⟩,⟨(R u113 Z2540 113),(R Z5982 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3273 63),(R Z6722 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R (R Z6752 u68 68) u82 82),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),Z4418,(R Z7246 u82 82),(R u15 Z763 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5185,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2595 49),(R Z6026 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3615,(R Z6872 u68 68),(R u65 Z227 65)⟩,⟨Z1084,Z4714,Z7450,Z1084⟩,⟨Z1923,(R Z5417 u86 86),Z1923,Z1923⟩,⟨(R u63 Z2820 63),(R Z6190 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z470,Z3868,Z6981,Z470⟩,⟨Z1300,(R Z4891 u120 120),(R Z7693 u110 110),Z1300⟩,⟨Z2135,Z5643,Z2135,Z2135⟩,⟨(R u127 Z3056 127),(R Z6436 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4136,Z7116,(R u79 Z646 79)⟩,⟨(R u84 Z1429 84),(R Z5044 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2358,(R Z5787 u120 120),Z2358,Z2358⟩,⟨Z3210,(R Z6614 u110 110),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3464,(R Z6783 u68 68),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4496,(R Z7281 u82 82),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5330 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2645,Z6063,Z2645,Z2645⟩⟩,⟨⟨(R Z294 u86 86),Z3694,Z6899,(R Z294 u86 86)⟩,⟨(R Z1151 u24 24),Z4745,Z7577,(R Z1151 u24 24)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z5509,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u49 Z2921 49),(R Z6226 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z499,Z3934,Z7014,Z499⟩,⟨Z1324,Z4917,Z7733,Z1324⟩,⟨(R Z2212 u44 44),Z5693,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3097 u44 44),Z6494,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z688,(R Z4255 u86 86),Z7143,Z688⟩,⟨Z1480,(R (R Z5085 u86 86) u120 120),Z1480,Z1480⟩,⟨(R Z2477 u44 44),Z5858,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3239 63),Z6670,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3524,(R Z6819 u68 68),(R u1 Z90 1)⟩,⟨(R Z940 u20 20),Z4576,Z7341,(R Z940 u20 20)⟩,⟨Z1808,(R Z5353 u86 86),Z1808,Z1808⟩,⟨(R u49 Z2706 49),Z6098,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3759,Z6921,(R u79 Z335 79)⟩,⟨Z1236,(R Z4797 u86 86),(R Z7628 u110 110),Z1236⟩,⟨Z2029,Z5543,Z2029,Z2029⟩,⟨Z2978,Z6264,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z543 79),Z4036,(R Z7044 u82 82),(R u79 Z543 79)⟩,⟨Z1369,Z4973,Z7785,Z1369⟩,⟨(R u108 Z2274 108),(R Z5730 u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3125 63),Z6538,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z718,(R Z4296 u86 86),(R Z7179 u82 82),Z718⟩,⟨Z1505,(R Z5116 u96 96),Z1505,Z1505⟩,⟨(R u113 Z2527 113),Z5947,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3260 127),Z6707,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z159,Z3560,(R (R Z6844 u68 68) u110 110),Z159⟩,⟨Z1038,Z4676,Z7397,Z1038⟩,⟨Z1834,(R Z5380 u86 86),Z1834,Z1834⟩,⟨Z2762,(R Z6153 u110 110),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z415 1),Z3829,Z6959,(R u1 Z415 1)⟩,⟨Z1283,(R Z4853 u96 96),Z7650,Z1283⟩,⟨(R u40 (R u38 Z2046 38) 40),Z5594,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z3009,Z6327,Z3009,Z3009⟩⟩,⟨⟨(R Z588 u44 44),Z4092,Z7080,(R Z588 u44 44)⟩,⟨Z1397,(R Z5008 u96 96),(R Z7850 u110 110),Z1397⟩,⟨Z2313,(R Z5765 u120 120),Z2313,Z2313⟩,⟨Z3175,Z6572,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z745 79),Z4354,(R Z7217 u82 82),(R u79 Z745 79)⟩,⟨Z1523,(R Z5146 u96 96),Z1523,Z1523⟩,⟨(R u49 Z2544 49),(R Z5994 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3296 127),(R Z6729 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R (R Z6756 u68 68) u82 82),(R u65 Z23 65)⟩,⟨(R u15 Z767 15),Z4432,(R (R Z7253 u82 82) u110 110),(R u15 Z767 15)⟩,⟨(R Z1628 u24 24),Z5189,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2607 49),Z6031,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3619,(R Z6881 u68 68),(R u65 Z238 65)⟩,⟨Z1094,(R Z4722 u120 120),Z7458,Z1094⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5449,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u127 Z2847 127),(R Z6198 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z482 u42 42),Z3876,(R Z6988 u110 110),(R Z482 u42 42)⟩,⟨Z1304,(R Z4898 u120 120),Z7702,Z1304⟩,⟨(R u106 Z2170 106),(R Z5653 u96 96),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3063 127),Z6446,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4146 u96 96),(R Z7124 u110 110),(R u79 Z657 79)⟩,⟨(R Z1443 u96 96),(R Z5051 u120 120),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u38 Z2368 38),Z5828,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3218,Z6620,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R Z6790 u68 68),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4512,(R Z7290 u82 82),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z1753 106),(R (R Z5337 u86 86) u120 120),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2658,Z6078,Z2658,Z2658⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3704,(R Z6904 u82 82),(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 Z1158 88),(R Z4752 u86 86),Z7586,(R u88 Z1158 88)⟩,⟨(R u38 Z1944 38),(R Z5518 u120 120),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2940 113),(R Z6232 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u106 Z503 106),(R Z3988 u86 86),Z7026,(R u106 Z503 106)⟩,⟨Z1333,(R Z4939 u86 86),(R Z7744 u110 110),Z1333⟩,⟨(R u108 Z2223 108),Z5704,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3105 108),Z6500,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z692,(R Z4262 u86 86),Z7151,Z692⟩,⟨Z1491,Z5092,Z1491,Z1491⟩,⟨(R u49 Z2510 49),(R Z5863 u120 120),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3247 63),(R Z6691 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3530,(R Z6827 u68 68),(R u1 Z104 1)⟩,⟨(R u84 Z950 84),(R Z4580 u120 120),Z7350,(R u84 Z950 84)⟩,⟨Z1814,(R Z5362 u86 86),Z1814,Z1814⟩,⟨(R u113 Z2727 113),Z6106,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3764,(R Z6928 u110 110),(R u79 Z344 79)⟩,⟨Z1256,Z4816,Z7632,Z1256⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5549,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R Z2990 u42 42),(R Z6280 u110 110),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z551 79),Z4048,(R Z7052 u82 82),(R u79 Z551 79)⟩,⟨Z1377,(R Z4980 u96 96),Z7795,Z1377⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5743 u96 96),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u63 Z3137 63),Z6547,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4304 u86 86) u120 120),(R Z7189 u82 82),(R Z722 u110 110)⟩,⟨Z1509,(R Z5127 u96 96),Z1509,Z1509⟩,⟨(R u113 Z2531 113),(R Z5958 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),(R Z6713 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3575,(R Z6848 u68 68),(R Z166 u20 20)⟩,⟨Z1049,(R Z4684 u120 120),Z7424,Z1049⟩,⟨(R u108 Z1852 108),(R Z5395 u86 86),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u38 Z2773 38),Z6158,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u1 Z426 1),Z3847,(R Z6967 u110 110),(R u1 Z426 1)⟩,⟨Z1288,Z4860,(R Z7663 u110 110),Z1288⟩,⟨(R u40 Z2050 40),(R (R Z5605 u96 96) u120 120),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3018,Z6342,Z3018,Z3018⟩⟩,⟨⟨(R u108 Z601 108),Z4106,Z7097,(R u108 Z601 108)⟩,⟨Z1404,Z5013,Z1404,Z1404⟩,⟨Z2338,Z5775,Z2338,Z2338⟩,⟨Z3189,(R Z6587 u110 110),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z749 79),Z4364,(R Z7225 u82 82),(R u79 Z749 79)⟩,⟨Z1545,Z5152,Z1545,Z1545⟩,⟨(R u49 Z2548 49),(R Z6000 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3319,(R Z6736 u68 68),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,(R (R Z6762 u68 68) u82 82),(R u65 Z27 65)⟩,⟨(R u79 Z788 79),(R Z4460 u120 120),(R (R Z7261 u82 82) u110 110),(R u79 Z788 79)⟩,⟨Z1659,(R Z5313 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2622 113),(R Z6036 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3637,Z6885,(R u38 Z256 38)⟩,⟨(R Z1098 u24 24),Z4730,(R Z7483 u110 110),(R Z1098 u24 24)⟩,⟨(R u38 Z1932 38),Z5469,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2855 u120 120),(R Z6204 u82 82),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z486,Z3881,Z6993,Z486⟩,⟨Z1308,(R Z4905 u86 86),(R Z7719 u110 110),Z1308⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5661 u96 96),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3080,Z6460,Z3080,Z3080⟩⟩,⟨⟨Z669,Z4172,Z7128,Z669⟩,⟨Z1464,(R Z5055 u120 120),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5834,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3226 u110 110),Z6628,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,(R Z6807 u68 68),(R u1 Z44 1)⟩,⟨(R Z888 u20 20),(R (R Z4544 u96 96) u120 120),Z7297,(R Z888 u20 20)⟩,⟨Z1770,(R Z5342 u86 86),Z1770,Z1770⟩,⟨(R Z2673 u20 20),(R Z6087 u110 110),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u15 Z308 15),Z3719,(R Z6908 u82 82),(R u15 Z308 15)⟩,⟨(R u88 Z1165 88),Z4764,Z7595,(R u88 Z1165 88)⟩,⟨(R u40 Z1984 40),(R Z5529 u120 120),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u113 Z2952 113),Z6246,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z512,Z4004,Z7034,Z512⟩,⟨(R Z1339 u82 82),(R Z4948 u86 86),(R Z7763 u110 110),(R Z1339 u82 82)⟩,⟨Z2230,(R Z5711 u96 96),Z2230,Z2230⟩,⟨Z3110,(R Z6518 u110 110),Z3110,Z3110⟩⟩,⟨⟨Z697,(R Z4267 u86 86),(R Z7168 u110 110),Z697⟩,⟨Z1496,Z5102,Z1496,Z1496⟩,⟨(R u49 Z2515 49),(R Z5869 u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3251 127),(R Z6696 u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3538,(R Z6833 u68 68),(R u65 Z128 65)⟩,⟨Z969,Z4628,Z7360,Z969⟩,⟨(R u40 Z1819 40),(R (R Z5369 u86 86) u96 96),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2738 113),Z6122,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u40 Z366 40),Z3773,Z6934,(R u40 Z366 40)⟩,⟨Z1261,(R Z4827 u96 96),(R Z7639 u110 110),Z1261⟩,⟨(R u40 Z2038 40),Z5565,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u106 Z2997 106),Z6290,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z562,(R Z4060 u86 86),(R Z7064 u110 110),Z562⟩,⟨Z1387,Z4987,(R Z7813 u110 110),Z1387⟩,⟨(R u108 Z2286 108),(R (R Z5747 u96 96) u120 120),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u127 Z3152 127),(R Z6556 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4310 u86 86),(R Z7193 u82 82),(R u15 Z730 15)⟩,⟨Z1513,(R Z5135 u120 120),Z1513,Z1513⟩,⟨(R u113 Z2535 113),(R Z5966 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),(R Z6718 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3593,(R Z6854 u68 68),(R u1 Z201 1)⟩,⟨(R Z1070 u86 86),Z4696,Z7434,(R Z1070 u86 86)⟩,⟨(R u38 Z1879 38),(R Z5408 u86 86),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6166,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z3858,Z6971,(R u65 Z446 65)⟩,⟨Z1292,(R Z4865 u120 120),(R Z7682 u110 110),Z1292⟩,⟨Z2096,(R Z5614 u120 120),Z2096,Z2096⟩,⟨(R u63 Z3025 63),Z6402,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u108 Z610 108),Z4114,Z7105,(R u108 Z610 108)⟩,⟨Z1413,(R Z5018 u120 120),Z1413,Z1413⟩,⟨(R Z2344 u110 110),Z5779,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3197,Z6594,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z754 79),Z4384,(R Z7229 u82 82),(R u79 Z754 79)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5156,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2568 113),(R (R Z6014 u68 68) u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3325,(R Z6740 u68 68),Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37181 ok37181)
