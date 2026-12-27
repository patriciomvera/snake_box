import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s29633 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212047613968) (lf 990910671452045372) (lf 57349)) (node (lf 1333122668064718856) (lf 1080962874132037656) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1071978770998050958) (lf 9298240000213807661152) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16309182643) (lf 1098959680723779604) (lf 16309182643) (lf 16309182643))) (node (node (lf 900799099506311300) (lf 837765199141748782) (lf 990907373722501202) (lf 900799099506311300)) (node (lf 33538661834773) (lf 963872580610506780) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332287332425) (lf 107764958167108) (lf 53332287332425) (lf 53332287332425)) (node (lf 139105067180253) (lf 801731996492808228) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14161191059) (lf 1080969474624847936) (lf 14161191059) (lf 14161191059)) (node (lf 855786745484361882) (lf 7084387492795500675124) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778319) (lf 7969741112153366380552) (lf 778319) (lf 778319)) (node (lf 3408153) (lf 1062970465587003428) (lf 3408153) (lf 3408153))) (node (node (lf 270351) (lf 7600869285471334072336) (lf 270351) (lf 270351)) (node (lf 127008023060679) (lf 8265006138411358617658) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584161893) (lf 8707529812508821061644) (lf 7584161893) (lf 7584161893)) (node (lf 3457359) (lf 1098971775352242218) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1204363) (lf 10938974232) (lf 120959433146436) (lf 1204363)) (node (lf 15839084684) (lf 963875879145439256) (lf 15839084684) (lf 15839084684)) (node (lf 1089990970954113218) (lf 74773770788872) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023543) (lf 8707664924895688933396) (lf 2023543) (lf 2023543))) (node (node (lf 13624369291) (lf 864790088797028387) (lf 13624369291) (lf 13624369291)) (node (lf 101716973740181) (lf 113255335444508) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357961242) (lf 16375513183) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 909407) (lf 11945787428) (lf 909407) (lf 909407))) (node (node (lf 10000416900) (lf 123156241842260) (lf 10000416900) (lf 10000416900)) (node (lf 11658900736126696767540) (lf 9298023803242437673012) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1153045214564941984) (lf 828737105206640648) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195173) (lf 7453286337776762372134) (lf 3195173) (lf 3195173))) (node (node (lf 1237135) (lf 864770298930003984) (lf 1237135) (lf 1237135)) (node (lf 48933166948361) (lf 8855337980866691924032) (lf 48933166948361) (lf 48933166948361)) (node (lf 13429788193594314408036) (lf 7969741114352389636108) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359067) (lf 11946229810) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630814725) (lf 123156241842200) (lf 1098986069003403332) (lf 4630814725)) (node (lf 1581231) (lf 138546787287064) (lf 1581231) (lf 1581231)) (node (lf 64327672078421) (lf 12818284580) (lf 64327672078421) (lf 64327672078421)) (node (lf 17248985273) (lf 107762072190996) (lf 17248985273) (lf 17248985273))) (node (node (lf 3154239495) (lf 878304194132918326) (lf 3154239495) (lf 3154239495)) (node (lf 101717107859607) (lf 8043591159733843034158) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 666607514057605128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067553) (lf 6979813412) (lf 8658067553) (lf 8658067553))) (node (node (lf 48929945329673) (lf 783705503086870544) (lf 48929945329673) (lf 48929945329673)) (node (lf 11806492703664705568800) (lf 1135006070466052148) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925315) (lf 9002902895471056437256) (lf 1925315) (lf 1925315)) (node (lf 3227955) (lf 1098969576328626214) (lf 3227955) (lf 3227955))) (node (node (lf 15100813457) (lf 9298140877041540218896) (lf 15100813457) (lf 15100813457)) (node (lf 6107521035) (lf 9298140903429819285568) (lf 6107521035) (lf 6107521035)) (node (lf 7449731119) (lf 882782499758440460) (lf 7449731119) (lf 7449731119)) (node (lf 3539303) (lf 111063023042616) (lf 3539303) (lf 3539303)))) (node (node (node (lf 13355835527) (lf 109964249595932) (lf 14093713490) (lf 13355835527)) (node (lf 102816619602099) (lf 900818886352863260) (lf 102816619602099) (lf 102816619602099)) (node (lf 119311441748167) (lf 91266445205542) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980598971) (lf 9932963860) (lf 16980598971) (lf 16980598971))) (node (node (lf 1224996691971784712) (lf 927843788759089210) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35737953542169) (lf 9298059828740921819182) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321693) (lf 909801896485879816) (lf 6510321693) (lf 6510321693)) (node (lf 3219847) (lf 1062960569982205988) (lf 3219847) (lf 3219847))) (node (node (lf 14698111115) (lf 900799095143366672) (lf 14698111115) (lf 14698111115)) (node (lf 125907571875973) (lf 8855301946572114755638) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778560549) (lf 9002983960264349253640) (lf 6778560549) (lf 6778560549)) (node (lf 3506497) (lf 8117540261217354580006) (lf 3506497) (lf 3506497))) (node (node (lf 127005875298439) (lf 819750793317302296) (lf 127005875298439) (lf 127005875298439)) (node (lf 7315628101) (lf 963883575726997582) (lf 7315628101) (lf 7315628101)) (node (lf 1657395039200706664) (lf 972854492306014220) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3252619) (lf 972885277557686332) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155655) (lf 878300893047848976) (lf 1098999263142838332) (lf 155655)) (node (lf 10994520702000933650442) (lf 900819985864507416) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 50033618231379) (lf 860285394489851912) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936101522781798452) (lf 7748380189865518874644) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 109960827576452) (lf 900827139535339566) (lf 1062968266563846232) (lf 109960827576452)) (node (lf 64324987412501) (lf 900825483422728220) (lf 64324987412501) (lf 64324987412501)) (node (lf 12691792317210438565960) (lf 13556768842) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 139104664527069) (lf 909818389160312868) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14161240211) (lf 927851487487967304) (lf 14161240211) (lf 14161240211)) (node (lf 9224227823600260169882) (lf 7896044232040197341236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 9002758780282980319240) (lf 1827023) (lf 1827023)) (node (lf 3375389) (lf 1099008059235991588) (lf 3375389) (lf 3375389))) (node (node (lf 188431) (lf 8264952072126085890064) (lf 188431) (lf 188431)) (node (lf 7896134315035445444742) (lf 8855337977568157040698) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7181262891) (lf 828739301008506892) (lf 7181262891) (lf 7181262891)) (node (lf 3195219) (lf 9002839868166017318962) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1597587) (lf 98966985670680) (lf 7969939303522319876164) (lf 1597587)) (node (lf 11142328850567594852390) (lf 1135012667535654936) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8929206034056095482002) (lf 1004410478438940684) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023655) (lf 101165002326036) (lf 2023655) (lf 2023655))) (node (node (lf 1140957195) (lf 900818892459933748) (lf 1140957195) (lf 1140957195)) (node (lf 101167217918100) (lf 131948912214044) (lf 101167217918100) (lf 101167217918100)) (node (lf 138003542139091) (lf 129755190755432) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105583) (lf 1098976173398310948) (lf 2105583) (lf 2105583))) (node (node (lf 12080816260) (lf 138551552344148) (lf 12080816260) (lf 12080816260)) (node (lf 516155) (lf 8043681235024925491252) (lf 516155) (lf 516155)) (node (lf 942187) (lf 990866690986704904) (lf 942187) (lf 942187)) (node (lf 3326245) (lf 9002812839971183280166) (lf 3326245) (lf 3326245))) (node (node (lf 1318945) (lf 8855301925681393827856) (lf 1318945) (lf 1318945)) (node (lf 119310502125765) (lf 8265069192104676802624) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104396091621) (lf 97865930522636) (lf 139104396091621) (lf 139104396091621)) (node (lf 3539291) (lf 9002983983354093436978) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10000375941) (lf 138551552344088) (lf 134153707094086) (lf 10000375941)) (node (lf 1581201) (lf 1135030259721961496) (lf 1581201) (lf 1581201)) (node (lf 64327403610133) (lf 1564708) (lf 64327403610133) (lf 64327403610133)) (node (lf 140753999134904) (lf 882786897804951572) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 13892722831) (lf 107214598209590) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925158) (lf 819750795330633774) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057755) (lf 81372987424776) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657838145) (lf 13153894436) (lf 8657838145) (lf 8657838145))) (node (node (lf 84628054144109948558278664) (lf 864770297587499024) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1597507) (lf 8265123228703135580212) (lf 1597507) (lf 1597507)) (node (lf 1597603) (lf 118756383326216) (lf 1597603) (lf 1597603)) (node (lf 3424567) (lf 8707745999584586399782) (lf 3424567) (lf 3424567))) (node (node (lf 303139) (lf 100059182235672) (lf 303139) (lf 303139)) (node (lf 129206509461643) (lf 9298086864632337252424) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943823) (lf 111060070252556) (lf 16040943823) (lf 16040943823)) (node (lf 3260781) (lf 12348883000) (lf 3260781) (lf 3260781)))) (node (node (node (lf 7305658333200028598407) (lf 119857706909724) (lf 14496366680) (lf 7305658333200028598407)) (node (lf 133603213598867) (lf 981883680853491740) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061571270) (lf 882810542271004722) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846250171) (lf 8117513229723985657876) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731940489) (lf 1135009371618508858) (lf 9731940489) (lf 9731940489)) (node (lf 12416639157) (lf 981880382318870574) (lf 12416639157) (lf 12416639157)) (node (lf 68725718556701) (lf 990866690986508296) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293453) (lf 852004) (lf 3293453) (lf 3293453))) (node (node (lf 33537050976269) (lf 1134986279256293392) (lf 33537050976269) (lf 33537050976269)) (node (lf 1026930679425286276) (lf 9298059833138968330294) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134156258156740) (lf 1062924286098735112) (lf 134156258156740) (lf 134156258156740)) (node (lf 3195205) (lf 990883184466690086) (lf 3195205) (lf 3195205))) (node (node (lf 1035927981061849222) (lf 1008901980485435416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1495254456089526340) (lf 1008923970718318676) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 1990771) (lf 1062926485121990668) (lf 1990771) (lf 1990771)) (node (lf 3391869) (lf 13288128572) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138821) (lf 864780748316999696) (lf 7969885260326791331908) (lf 1138821)) (node (lf 12550791339) (lf 864793387331960856) (lf 12550791339) (lf 12550791339)) (node (lf 63228026183699) (lf 891817738707189768) (lf 63228026183699) (lf 63228026183699)) (node (lf 13724936101521842143284) (lf 8707610881700160389140) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 5033517067) (lf 1008901984982138926) (lf 1099008059235991656) (lf 5033517067)) (node (lf 31339638464533) (lf 1008911876090232860) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272279) (lf 14496292952) (lf 15101272279) (lf 15101272279)) (node (lf 1139548161054703836) (lf 990883183660941348) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 29139004497941) (lf 1008916280780783688) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064504349) (lf 9297996781644673400884) (lf 33539064504349) (lf 33539064504349)) (node (lf 106390194929471084095537184) (lf 7969795155348894924808) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3490077) (lf 7453250308979743342630) (lf 3490077) (lf 3490077))) (node (node (lf 1319067) (lf 819734302656217104) (lf 1319067) (lf 1319067)) (node (lf 1646665) (lf 1080966172667183162) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 76972793561100) (lf 16040943819) (lf 16040943819)) (node (lf 3391829) (lf 990889780730888242) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409359877) (lf 105564055535640) (lf 8117540277710028996676) (lf 1409359877)) (node (lf 11745452175) (lf 1080973869248479256) (lf 11745452175) (lf 11745452175)) (node (lf 48933972369429) (lf 1062972117002059788) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880247) (lf 882786895388966932) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887580933094851559428) (lf 981891933230809140) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1499191) (lf 1135026961187029020) (lf 1499191) (lf 1499191)) (node (lf 138003542139035) (lf 6789032397843495747592) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056383) (lf 972878680487821348) (lf 2056383) (lf 2056383))) (node (node (lf 5838921751) (lf 1135024764781297750) (lf 5838921751) (lf 5838921751)) (node (lf 1564859) (lf 927840484922605620) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 107761266884616) (lf 1990885) (lf 1990885)) (node (lf 3260715) (lf 7969822193439333613606) (lf 3260715) (lf 3260715))) (node (node (lf 6509830173) (lf 9298059812248247402512) (lf 6509830173) (lf 6509830173)) (node (lf 118760746303684) (lf 1008911876090396736) (lf 118760746303684) (lf 118760746303684)) (node (lf 1135039063399416036) (lf 9395732492) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3440993) (lf 990893079265771576) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1105927) (lf 98966985670684) (lf 120959835799626) (lf 1105927)) (node (lf 131954281660560) (lf 900815587817930780) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327135043605) (lf 118760074313764) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753864687800) (lf 111060607123476) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 13892706439) (lf 1008913531129298998) (lf 13892706439) (lf 13892706439)) (node (lf 1515577) (lf 7379562416274619760686) (lf 1515577) (lf 1515577)) (node (lf 51133398294557) (lf 666607518621007880) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050817) (lf 107759119400996) (lf 17249050817) (lf 17249050817))) (node (node (lf 84628054252200188107194376) (lf 963849490866044944) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 680003) (lf 9298239976024551850036) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 134149546344456) (lf 7852597349) (lf 7852597349)) (node (lf 3244349) (lf 8707773021182350671910) (lf 3244349) (lf 3244349))) (node (node (lf 1400995) (lf 113254932381720) (lf 1400995) (lf 1400995)) (node (lf 1053962173196812426) (lf 1080973869248577608) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040714415) (lf 115458116829196) (lf 16040714415) (lf 16040714415)) (node (lf 3457393) (lf 8117513249515194957880) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1140924421) (lf 131952334995484) (lf 129757136912476) (lf 1140924421)) (node (lf 8929061900174174208146) (lf 837769590141796380) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798001593970114710) (lf 12348809272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366077) (lf 972858890352525332) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1204243) (lf 105558753935395) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 8855446057362144362542) (lf 1531963) (lf 1531963)) (node (lf 15034196186) (lf 6272640657369000624136) (lf 15034196186) (lf 15034196186)) (node (lf 3457297) (lf 990907372917112868) (lf 3457297) (lf 3457297))) (node (node (lf 85835946946058649289785356) (lf 783705505637187600) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98531217821735768226848834) (lf 1080963973643927606) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108203214782563847118569510) (lf 6567707499954620760076) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3162439) (lf 882798990016872490) (lf 3162439) (lf 3162439))) (node (node (lf 7046750245) (lf 837768490630152216) (lf 7046750245) (lf 7046750245)) (node (lf 12322920488879339946054) (lf 1080983764853276756) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577896691) (lf 81367887282196) (lf 16577896691) (lf 16577896691)) (node (lf 3539325) (lf 14496235580) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138823) (lf 1008895936393117712) (lf 909834883848290372) (lf 1138823)) (node (lf 8633913991695749628042) (lf 1135009369000722456) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020455122562727954) (lf 945830694914506760) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980549861) (lf 97866467393556) (lf 16980549861) (lf 16980549861))) (node (node (lf 13624254603) (lf 1135002774548742190) (lf 13624254603) (lf 13624254603)) (node (lf 64325524299813) (lf 109956800512028) (lf 64325524299813) (lf 64325524299813)) (node (lf 1794139) (lf 1564776) (lf 1794139) (lf 1794139)) (node (lf 1056879) (lf 11408850980) (lf 1056879) (lf 1056879))) (node (node (lf 83417800140907063963435012) (lf 1080977173353726030) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723839311925) (lf 7896071253637961613364) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890961569) (lf 7305739390291907379208) (lf 123709890961569) (lf 123709890961569)) (node (lf 3473695) (lf 8707628905994274553894) (lf 3473695) (lf 3473695))) (node (node (lf 1269911) (lf 8855274904083629555728) (lf 1269911) (lf 1269911)) (node (lf 57730333745223) (lf 9298239979323086733370) (lf 57730333745223) (lf 57730333745223)) (node (lf 15772246187) (lf 747674507984289804) (lf 15772246187) (lf 15772246187)) (node (lf 3424599) (lf 7969876243231931924530) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483134469) (lf 13086916632) (lf 990899677141106756) (lf 2483134469)) (node (lf 16040452239) (lf 117653516222488) (lf 16040452239) (lf 16040452239)) (node (lf 64327135158341) (lf 105014769303588) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896665) (lf 990873288056471572) (lf 16577896665) (lf 16577896665))) (node (node (lf 1140973575) (lf 1080971125033140276) (lf 1140973575) (lf 1140973575)) (node (lf 93696104730989123407757334) (lf 7084360467899201519662) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 7969624018563054534664) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958079) (lf 107756703416356) (lf 1958079) (lf 1958079))) (node (node (lf 14429642887) (lf 1080987068958376032) (lf 14429642887) (lf 14429642887)) (node (lf 11806208975238779568160) (lf 963869282075836468) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990887) (lf 8707745983091911983112) (lf 1990887) (lf 1990887)) (node (lf 3457327) (lf 972868784883204134) (lf 3457327) (lf 3457327))) (node (node (lf 4362346513) (lf 1008885487811330064) (lf 4362346513) (lf 4362346513)) (node (lf 118760746303624) (lf 8855401031261475225664) (lf 118760746303624) (lf 118760746303624)) (node (lf 7584211023) (lf 107761535320076) (lf 7584211023) (lf 7584211023)) (node (lf 3539297) (lf 7748515317645549535288) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10134560903) (lf 102265520603164) (lf 8707836091368343273546) (lf 10134560903)) (node (lf 63225878470707) (lf 1135002771930857500) (lf 63225878470707) (lf 63225878470707)) (node (lf 103367511432038939215151174) (lf 129755190755364) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8255135803) (lf 8707773011286746021908) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035172900632860393480) (lf 1135014320695902262) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4362543159) (lf 8043645202929371578414) (lf 4362543159) (lf 4362543159)) (node (lf 6510321749) (lf 801715503818375176) (lf 6510321749) (lf 6510321749)) (node (lf 17248952545) (lf 108858631045156) (lf 17248952545) (lf 17248952545))) (node (node (lf 6107389979) (lf 1134986279256260624) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 8264979114614571089974) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 9002956938666584981512) (lf 7315693637) (lf 7315693637)) (node (lf 3375425) (lf 129753513033766) (lf 3375425) (lf 3375425))) (node (node (lf 3691372583) (lf 123151744991256) (lf 3691372583) (lf 3691372583)) (node (lf 5033730061) (lf 8855419050058031251528) (lf 5033730061) (lf 5033730061)) (node (lf 13577380161132323242088) (lf 129751768203276) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3178869) (lf 990893080071340088) (lf 3178869) (lf 3178869)))) (node (node (node (lf 4899151881) (lf 810743601377476654) (lf 134156257230956) (lf 4899151881)) (node (lf 31339638579237) (lf 1135007169977434140) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106603545) (lf 12818645052) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792889672658288700) (lf 1062930883168501780) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570453523) (lf 981891934036115520) (lf 5570453523) (lf 5570453523)) (node (lf 102816351084699) (lf 7084369478396991160372) (lf 102816351084699) (lf 102816351084699)) (node (lf 16913268957) (lf 7231871349203642138632) (lf 16913268957) (lf 16913268957)) (node (lf 3277077) (lf 118754235842596) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663780156267462668) (lf 6715425569931664982032) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98531217821735768159698950) (lf 7379562422871689527354) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 81373255860236) (lf 16577781927) (lf 16577781927)) (node (lf 3162443) (lf 882798992432857130) (lf 3162443) (lf 3162443))) (node (node (lf 3825508361) (lf 98961684070424) (lf 3825508361) (lf 3825508361)) (node (lf 113813078204559) (lf 1135039055815114836) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 972858889278357524) (lf 16577880275) (lf 16577880275)) (node (lf 123156241842243) (lf 16375513148) (lf 123156241842243) (lf 123156241842243)))))) (node (node (node (node (node (lf 90117) (lf 783715955024183312) (lf 118754235842620) (lf 90117)) (node (lf 1400875) (lf 1135006070465789976) (lf 1400875) (lf 1400875)) (node (lf 1071978770998018190) (lf 860268901815189512) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9224480056519836713138) (lf 6567788569145960087572) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 900799099506311300) (lf 878304193596047406) (lf 9003002015344788996178) (lf 900799099506311300)) (node (lf 64325524299827) (lf 1008908577555300380) (lf 64325524299827) (lf 64325524299827)) (node (lf 53332287332377) (lf 1062972120760156228) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304224719085) (lf 828753594659684388) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12013723795) (lf 1080971125838446656) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998078634) (lf 7379535397975390371892) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843423) (lf 8117315064743311228936) (lf 1843423) (lf 1843423)) (node (lf 3424537) (lf 1098999263142838308) (lf 3424537) (lf 3424537))) (node (node (lf 778273) (lf 810727103401459728) (lf 778273) (lf 778273)) (node (lf 118210990497927) (lf 8855301948771138011194) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584161865) (lf 9002677717688710758412) (lf 7584161865) (lf 7584161865)) (node (lf 3490127) (lf 828760191998033970) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1335435) (lf 13086457880) (lf 13154189380) (lf 1335435)) (node (lf 1433647) (lf 981890277923356696) (lf 1433647) (lf 1433647)) (node (lf 981902380672499858) (lf 1062954524547579912) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986798647) (lf 9002812830075578630164) (lf 7986798647) (lf 7986798647))) (node (node (lf 13624500363) (lf 864790095440904244) (lf 13624500363) (lf 13624500363)) (node (lf 134702591025331) (lf 117653516222492) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608357357895706) (lf 115461539561554) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138689183988937637950) (lf 972875381952888868) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12080816274) (lf 123158389325908) (lf 12080816274) (lf 12080816274)) (node (lf 11658900734477227950108) (lf 7600959377255090946100) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1153045214564909216) (lf 882780298319200264) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227941) (lf 97867675353126) (lf 3227941) (lf 3227941))) (node (node (lf 1564823) (lf 7896071233846752313360) (lf 1564823) (lf 1564823)) (node (lf 57729259970569) (lf 9298059838636526469184) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091627) (lf 8117315066942334484492) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391835) (lf 134152364916786) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9463472261) (lf 123158389325848) (lf 111063962566726) (lf 9463472261)) (node (lf 1433745) (lf 1008923970718318616) (lf 1433745) (lf 1433745)) (node (lf 51133264076821) (lf 107764957872164) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443449529) (lf 7748515297854340235284) (lf 16443449529) (lf 16443449529))) (node (node (lf 5301985295) (lf 864791194952532022) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669479) (lf 8264952088618760306734) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 6124985639985762959368) (lf 1810525) (lf 1810525)) (node (lf 8658067521) (lf 134148203708452) (lf 8658067521) (lf 8658067521))) (node (node (lf 48932092846101) (lf 810727101253746704) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953526433) (lf 8043744285419708792884) (lf 12953526433) (lf 12953526433)) (node (lf 1925283) (lf 111059801817096) (lf 1925283) (lf 1925283)) (node (lf 3277107) (lf 107763280150566) (lf 3277107) (lf 3277107))) (node (node (lf 15101075617) (lf 9298239956233342550032) (lf 15101075617) (lf 15101075617)) (node (lf 50033081278475) (lf 8855446067257749012544) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194347) (lf 8707745985290935238668) (lf 16175194347) (lf 16175194347)) (node (lf 3211625) (lf 115461069619256) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11208417415) (lf 10939432988) (lf 129756465823826) (lf 11208417415)) (node (lf 102816485367955) (lf 927840484519739420) (lf 102816485367955) (lf 102816485367955)) (node (lf 119311441748119) (lf 11409285162) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315739) (lf 129752305074196) (lf 16846315739) (lf 16846315739))) (node (node (lf 1224996691971768328) (lf 102265520816186) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 3825639449) (lf 927837186387722286) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057693) (lf 9127100424) (lf 68725987057693) (lf 68725987057693)) (node (lf 3285391) (lf 14093533220) (lf 3285391) (lf 3285391))) (node (node (lf 14698373275) (lf 79170474573840) (lf 14698373275) (lf 14698373275)) (node (lf 125357748953282) (lf 900819986669961270) (lf 125357748953282) (lf 125357748953282)) (node (lf 16443613413) (lf 990866691792273416) (lf 16443613413) (lf 16443613413)) (node (lf 3522881) (lf 972868785957175334) (lf 3522881) (lf 3522881))) (node (node (lf 819750800901554310) (lf 864786790262095896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6241689613) (lf 981897974504915022) (lf 6241689613) (lf 6241689613)) (node (lf 16175194349) (lf 8707836057283482812428) (lf 16175194349) (lf 16175194349)) (node (lf 3449251) (lf 990899676335603772) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 819744752043212816) (lf 129749620686908) (lf 155659)) (node (lf 10994736881380318601250) (lf 100061195714584) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 63228026200147) (lf 860288693024784392) (lf 63228026200147) (lf 63228026200147)) (node (lf 13724936101522781667380) (lf 7969741118750436147220) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1138699) (lf 95668451049518) (lf 1098997064119681112) (lf 1138699)) (node (lf 33538930286629) (lf 105558753935388) (lf 33538930286629) (lf 33538930286629)) (node (lf 103971162662587912732344344) (lf 14966931530) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1153060609606975724) (lf 11140382756) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14161436819) (lf 109964249694280) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026805) (lf 8043618184630142189620) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 93467615510536) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 6567806593440074252326) (lf 3391773) (lf 3391773))) (node (node (lf 778263) (lf 8855247882485865283600) (lf 778263) (lf 778263)) (node (lf 8486430125394151096454) (lf 9298059835337991585850) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040960235) (lf 76969840771084) (lf 16040960235) (lf 16040960235)) (node (lf 3277139) (lf 882803388063383602) (lf 3277139) (lf 3277139)))) (node (node (node (lf 7158066364012550996100) (lf 107214463729688) (lf 8117513256112264724548) (lf 7158066364012550996100)) (node (lf 11142328850567594852366) (lf 109956800512024) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133264076883) (lf 9396019212) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023639) (lf 7748461254658811691028) (lf 2023639) (lf 2023639))) (node (node (lf 1946263563) (lf 900827139937992756) (lf 1946263563) (lf 1946263563)) (node (lf 134152768102578) (lf 138546787287068) (lf 134152768102578) (lf 134152768102578)) (node (lf 121510733439131) (lf 5460866824533992112136) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105535) (lf 101159096746020) (lf 2105535) (lf 2105535))) (node (node (lf 1237015) (lf 981902379597906006) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 8265042163909842763828) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 74773770502152) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424553) (lf 828753594928267302) (lf 3424553) (lf 3424553))) (node (node (lf 2214830105) (lf 9298023783451228373008) (lf 2214830105) (lf 2214830105)) (node (lf 110514274869385) (lf 9298086860234290741312) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177957) (lf 101164465455116) (lf 16175177957) (lf 16175177957)) (node (lf 3318163) (lf 9003001997752602951730) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 95668450738204) (lf 972886378143219782) (lf 13221601413)) (node (lf 1974465) (lf 1135039055815114776) (lf 1974465) (lf 1974465)) (node (lf 64327672045637) (lf 778276) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153056760913395896) (lf 8707745989688981749780) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 11745222795) (lf 963877534855512118) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 8264961095818015064110) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555816989) (lf 7748299118475156291592) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105597) (lf 945863679390810148) (lf 2105597) (lf 2105597))) (node (node (lf 84628054252200188107210772) (lf 900799095143333904) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 565315) (lf 8855419039062914973748) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 120955406614536) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506487) (lf 9002893904764476096550) (lf 3506487) (lf 3506487))) (node (node (lf 352291) (lf 102258473926680) (lf 352291) (lf 352291)) (node (lf 1053962173398212802) (lf 963880277192114248) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943791) (lf 7969903243938975268876) (lf 16040943791) (lf 16040943791)) (node (lf 3285391) (lf 129754720993336) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 119859854393372) (lf 129756868477016) (lf 1122313)) (node (lf 6863008549520194945170) (lf 1008905279020367900) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8191327264458147414166) (lf 11946156082) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846119099) (lf 945837292588253204) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805715085) (lf 900827140743299136) (lf 10805715085) (lf 10805715085)) (node (lf 12953526455) (lf 1008901980485746734) (lf 12953526455) (lf 12953526455)) (node (lf 8389369885) (lf 74773770305544) (lf 8389369885) (lf 8389369885)) (node (lf 3375377) (lf 15838576676) (lf 3375377) (lf 3375377))) (node (node (lf 51129237020685) (lf 6641611572038928285712) (lf 51129237020685) (lf 51129237020685)) (node (lf 125357547602052) (lf 963870381587464246) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892455) (lf 1098953083654569992) (lf 1892455) (lf 1892455)) (node (lf 3260741) (lf 9003001991155533185062) (lf 3260741) (lf 3260741))) (node (node (lf 8486322024707295297670) (lf 1080959575597105176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495254456089526284) (lf 1080981565829988436) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 7852679251) (lf 1098955282677825548) (lf 7852679251) (lf 7852679251)) (node (lf 3416479) (lf 13556596796) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 878307490117713936) (lf 111063828348996) (lf 1204357)) (node (lf 15772016811) (lf 102260219002904) (lf 15772016811) (lf 15772016811)) (node (lf 102158438020456222141603906) (lf 909832137216704520) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980549875) (lf 9002758786880050085908) (lf 16980549875) (lf 16980549875))) (node (node (lf 9597722763) (lf 1008913530592428078) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864357) (lf 1080969471201902620) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564384969) (lf 14765514844) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609204256988) (lf 1062940778772611108) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 46731190542357) (lf 1080973874818842696) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570860085) (lf 7379562419573154644020) (lf 68723570860085) (lf 68723570860085)) (node (lf 12987084341976450695200) (lf 801715507442368520) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522845) (lf 93469628776486) (lf 3522845) (lf 3522845))) (node (node (lf 1319063) (lf 8855256889685120040976) (lf 1319063) (lf 1319063)) (node (lf 48933166964805) (lf 1135009369000935482) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943787) (lf 6272640659568023879692) (lf 16040943787) (lf 16040943787)) (node (lf 3424597) (lf 97863514685490) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483101701) (lf 107215269134360) (lf 972885278631592004) (lf 2483101701)) (node (lf 16040452267) (lf 1135017065582231576) (lf 16040452267) (lf 16040452267)) (node (lf 51132995625029) (lf 105013292859412) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781975) (lf 9932603412) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940491) (lf 1008905283517022260) (lf 9731940491) (lf 9731940491)) (node (lf 31339772796967) (lf 1080987063388209180) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855819) (lf 630578718649188360) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023663) (lf 990893079265738788) (lf 2023663) (lf 2023663))) (node (node (lf 12282159251) (lf 1008926176385433690) (lf 12282159251) (lf 12282159251)) (node (lf 1564855) (lf 7896134304032744914996) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 7748515291257270468616) (lf 1876163) (lf 1876163)) (node (lf 3309867) (lf 8117396146029278461990) (lf 3309867) (lf 3309867))) (node (node (lf 2214797329) (lf 927820693713305616) (lf 2214797329) (lf 2214797329)) (node (lf 972888033719779464) (lf 1080969471202066496) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1957999) (lf 972854491232043020) (lf 1957999) (lf 1957999)) (node (lf 3473761) (lf 101162049568824) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4764803079) (lf 107214463729692) (lf 13556842570) (lf 4764803079)) (node (lf 1466419) (lf 95663149137948) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400518164) (lf 120959097602084) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056315) (lf 7748542319452104507412) (lf 2056315) (lf 2056315))) (node (node (lf 13892968591) (lf 1080963977066709046) (lf 13892968591) (lf 13892968591)) (node (lf 35737953558581) (lf 7600923345159537033262) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369947) (lf 8707529810309797806088) (lf 8389369947) (lf 8389369947)) (node (lf 2105585) (lf 1062957271447273508) (lf 2105585) (lf 2105585))) (node (node (lf 1269787) (lf 981863889643962384) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 7084387493895012302902) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 7969939270536971042824) (lf 7047258181) (lf 7047258181)) (node (lf 3277117) (lf 118758396592166) (lf 3277117) (lf 3277117))) (node (node (lf 1466531) (lf 5637373976) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 1135017065582329928) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 118756651761676) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3482023) (lf 9002956965054864048184) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1677860873) (lf 131954482479132) (lf 134155183489116) (lf 1677860873)) (node (lf 8929061901273685835922) (lf 864791188308672540) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777753) (lf 105015709335608) (lf 1777753) (lf 1777753)) (node (lf 68727329235005) (lf 9002983966861419020308) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3422724115) (lf 107215269298240) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 9298167915131978907694) (lf 33539064487979) (lf 33539064487979)) (node (lf 138553499295962) (lf 6567788562548890320904) (lf 138553499295962) (lf 138553499295962)) (node (lf 3490065) (lf 115455700910116) (lf 3490065) (lf 3490065))) (node (node (lf 85837127537679366701088780) (lf 8264925050528321617936) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98530627489893313900199942) (lf 1135007169977679926) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 6789068428839538032652) (lf 16040911047) (lf 16040911047)) (node (lf 3211591) (lf 93465468174378) (lf 3211591) (lf 3211591))) (node (node (lf 3825524745) (lf 864790088797028376) (lf 3825524745) (lf 3825524745)) (node (lf 12322920488879339945998) (lf 1135026961187029076) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846332147) (lf 882786895388770324) (lf 16846332147) (lf 16846332147)) (node (lf 3359103) (lf 14764703804) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204359) (lf 1008913528579162128) (lf 8707773037675025088580) (lf 1204359)) (node (lf 1400973) (lf 900825483422728216) (lf 1400973) (lf 1400973)) (node (lf 102158438020456222074355730) (lf 972882532000006152) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980549813) (lf 7748434233061047418900) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476787339) (lf 819754099167117364) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299797) (lf 981894675969933340) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398278219) (lf 852063) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007735) (lf 1062942977795899428) (lf 1007735) (lf 1007735))) (node (node (lf 83418980840614172431630340) (lf 117660831105108) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 68723839311901) (lf 8043645206227906461748) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564942040) (lf 101164197019656) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490079) (lf 9002776811174164250662) (lf 3490079) (lf 3490079))) (node (node (lf 1269903) (lf 9297996761853464100880) (lf 1269903) (lf 1269903)) (node (lf 48933166964745) (lf 900825484228100160) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 7231871351402665394188) (lf 1941613) (lf 1941613)) (node (lf 3211609) (lf 882803390479368242) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4630618117) (lf 117658683621400) (lf 8707854102468317904964) (lf 4630618117)) (node (lf 96218744414351) (lf 119852807913496) (lf 96218744414351) (lf 96218744414351)) (node (lf 46734814781461) (lf 105015306240036) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577896633) (lf 81370840268820) (lf 16577896633) (lf 16577896633))) (node (node (lf 3154255887) (lf 1135006073083625524) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957927) (lf 7379508373079091216430) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 8117197971152999383048) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445859000902036996286) (lf 491556) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429905047) (lf 1135030262339436640) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601592) (lf 981883680853753908) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892547) (lf 9002893888271801679880) (lf 1892547) (lf 1892547)) (node (lf 3506479) (lf 990883183661121574) (lf 3506479) (lf 3506479))) (node (node (lf 6509830161) (lf 1080943082922999824) (lf 6509830161) (lf 6509830161)) (node (lf 118760746287240) (lf 9298122889031309770816) (lf 118760746287240) (lf 118760746287240)) (node (lf 7584210991) (lf 7748515293456293724172) (lf 7584210991) (lf 7584210991)) (node (lf 3162467) (lf 8117450199120411656248) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208302727) (lf 105564055535644) (lf 8707854105766852788298) (lf 11208302727)) (node (lf 92487031319406406334308386) (lf 819754091852234780) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 103366625961301253300994070) (lf 134153237332004) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980599027) (lf 115458653700116) (lf 16980599027) (lf 16980599027))) (node (node (lf 10035172900632860393480) (lf 864793393975787578) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558553) (lf 8265006131814288850990) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057749) (lf 74770817515528) (lf 68725987057749) (lf 68725987057749)) (node (lf 17248821441) (lf 13556596772) (lf 17248821441) (lf 17248821441))) (node (node (lf 12550627475) (lf 810727101253779472) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 7379562420672666271798) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 8117540244724680163336) (lf 7315693605) (lf 7315693605)) (node (lf 3408193) (lf 134151559610406) (lf 3408193) (lf 3408193))) (node (node (lf 100617059360903) (lf 131948911755288) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315628107) (lf 8855446071655795523656) (lf 7315628107) (lf 7315628107)) (node (lf 1657386792662171752) (lf 134149814779916) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3277173) (lf 909834881834975292) (lf 3277173) (lf 3277173)))) (node (node (node (lf 110510650499207) (lf 878300895061114926) (lf 8117540285406610391122) (lf 110510650499207)) (node (lf 31339638579221) (lf 864793387331960860) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348809) (lf 13154902084) (lf 53332287348809) (lf 53332287348809)) (node (lf 114852675792889672121417788) (lf 1098959680724336660) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10134659219) (lf 1008911880586788928) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109995) (lf 7379517383576880857140) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 7305658325498614562824) (lf 794719) (lf 794719)) (node (lf 3293461) (lf 1062968266563715108) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736230924) (lf 6862999522521609830416) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118211393167559) (lf 7600923351756606799930) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 7748299120674179547148) (lf 15503777959) (lf 15503777959)) (node (lf 3391821) (lf 118758665027626) (lf 3391821) (lf 3391821))) (node (node (lf 7046897701) (lf 963869282075574296) (lf 7046897701) (lf 7046897701)) (node (lf 131405532684431) (lf 8855446079352376918102) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880243) (lf 990873288056274964) (lf 16577880243) (lf 16577880243)) (node (lf 89619861536784) (lf 990907372917112892) (lf 89619861536784) (lf 89619861536784)))))) (node (node (node (node (node (lf 155653) (lf 878297594512916496) (lf 1098997064119550012) (lf 155653)) (node (lf 32438747488267) (lf 837769590141796376) (lf 32438747488267) (lf 32438747488267)) (node (lf 8781650092016033906830) (lf 105012487553032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 7231871355800711905300) (lf 2007157) (lf 2007157))) (node (node (lf 109960357789828) (lf 864786796906020910) (lf 1098993765584797778) (lf 109960357789828)) (node (lf 29140480991253) (lf 1080966172666970140) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972287513) (lf 13288333382) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304224719069) (lf 91263491948580) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161207443) (lf 1135012670153392192) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998078618) (lf 7600896326860307644468) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827035) (lf 747672311913824264) (lf 1827035) (lf 1827035)) (node (lf 3473689) (lf 129749620686884) (lf 3473689) (lf 3473689))) (node (node (lf 221207) (lf 7896017190651223769104) (lf 221207) (lf 221207)) (node (lf 127008023109831) (lf 9298023806540972556346) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960349040712) (lf 747674506507878412) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3539279) (lf 101167015591986) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1597579) (lf 95668450738200) (lf 129755526299716) (lf 1597579)) (node (lf 25841409253391) (lf 1008911876090232856) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089988771729391762) (lf 1098983321566609416) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986667575) (lf 828743699323617300) (lf 7986667575) (lf 7986667575))) (node (node (lf 7453250302387237781643) (lf 864790088998453300) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322573461) (lf 119852807913500) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825607806998102042) (lf 115455701016658) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105595) (lf 990889780730806308) (lf 2105595) (lf 2105595))) (node (node (lf 98966046916740) (lf 131954482479188) (lf 98966046916740) (lf 98966046916740)) (node (lf 11658900736126696718364) (lf 900818887158333492) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 876645) (lf 9127297032) (lf 876645) (lf 876645)) (node (lf 3260709) (lf 8117369124431514189862) (lf 3260709) (lf 3260709))) (node (node (lf 1564815) (lf 8043645186436697161744) (lf 1564815) (lf 1564815)) (node (lf 57730333745161) (lf 927847081992372288) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175177963) (lf 747674510937079820) (lf 16175177963) (lf 16175177963)) (node (lf 3440987) (lf 7969939293626715226162) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000343173) (lf 131954482479128) (lf 118760544075846) (lf 10000343173)) (node (lf 1974447) (lf 1080981565829988376) (lf 1974447) (lf 1974447)) (node (lf 64327403610181) (lf 108864469516324) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248755897) (lf 7969876226739257507860) (lf 17248755897) (lf 17248755897))) (node (node (lf 9731956875) (lf 878307492667850806) (lf 9731956875) (lf 9731956875)) (node (lf 100617327796375) (lf 8855247898978539700270) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555817045) (lf 666607515668217864) (lf 53332555817045) (lf 53332555817045)) (node (lf 8657969249) (lf 891820483057057828) (lf 8657969249) (lf 8657969249))) (node (node (lf 48932092846089) (lf 819734300642705424) (lf 48932092846089) (lf 48932092846089)) (node (lf 17248559289) (lf 8265105214304626065460) (lf 17248559289) (lf 17248559289)) (node (lf 1990851) (lf 7969903241739952013320) (lf 1990851) (lf 1990851)) (node (lf 3424565) (lf 7748515307749944885286) (lf 3424565) (lf 3424565))) (node (node (lf 123158188531856) (lf 95660598853656) (lf 123158188531856) (lf 123158188531856)) (node (lf 99740291233317385788735498) (lf 9298167925027583557696) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194343) (lf 9002893890470824935436) (lf 16175194343) (lf 16175194343)) (node (lf 3178861) (lf 118759604551736) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13355901063) (lf 13086916636) (lf 134154512400466) (lf 13355901063)) (node (lf 102816619585683) (lf 98961684070428) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441649815) (lf 105014769811498) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315707) (lf 134150351650836) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956877) (lf 1008908582051905594) (lf 9731956877) (lf 9731956877)) (node (lf 4362543129) (lf 8265069182209072152622) (lf 4362543129) (lf 4362543129)) (node (lf 8389369941) (lf 945830694041714696) (lf 8389369941) (lf 8389369941)) (node (lf 3293443) (lf 14496235556) (lf 3293443) (lf 3293443))) (node (node (lf 981886983751221386) (lf 1008885487810871312) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 109964384813188) (lf 7896107283534492270646) (lf 109964384813188) (lf 109964384813188)) (node (lf 15906676933) (lf 8707854069482969071624) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 8707836071577133973542) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981531652258) (lf 927837185984806936) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7315431437) (lf 1008919572671791182) (lf 7315431437) (lf 7315431437)) (node (lf 17248952557) (lf 990868890815528972) (lf 17248952557) (lf 17248952557)) (node (lf 3187075) (lf 107759119401020) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 878301992559493136) (lf 134148204068924) (lf 77978150488493595035746308)) (node (lf 10994736874783047434250) (lf 1008906378532012056) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 50033483997203) (lf 105012487749640) (lf 50033483997203) (lf 50033483997203)) (node (lf 13724904574675183108148) (lf 8117315071340380995604) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1812045835) (lf 963865988708352046) (lf 1062970465587101788) (lf 1812045835)) (node (lf 33538930286613) (lf 963875879145439260) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691792317210438565912) (lf 111063493050442) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1153060609606975708) (lf 945847186716147748) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 7748434236364146507923) (lf 963880284506996808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738222026781) (lf 8264979113515059462196) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450695256) (lf 765686710423339016) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3440925) (lf 765703200144965670) (lf 3440925) (lf 3440925))) (node (node (lf 778255) (lf 9297969740255699828752) (lf 778255) (lf 778255)) (node (lf 8486466154191170060422) (lf 981886979388637242) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846266603) (lf 882782497342259212) (lf 16846266603) (lf 16846266603)) (node (lf 3293523) (lf 11945869362) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1089541) (lf 107214597963800) (lf 945863680867319876) (lf 1089541)) (node (lf 11142328850567594819598) (lf 963880277192015896) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933972369477) (lf 14966423564) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023607) (lf 8117396136133673811988) (lf 2023607) (lf 2023607))) (node (node (lf 1140957189) (lf 107214463991860) (lf 1140957189) (lf 1140957189)) (node (lf 134152566751380) (lf 1008923970718318620) (lf 134152566751380) (lf 134152566751380)) (node (lf 138003542139083) (lf 630578717038575624) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056439) (lf 882806686598234148) (lf 2056439) (lf 2056439))) (node (node (lf 3691192343) (lf 1008923977362178134) (lf 3691192343) (lf 3691192343)) (node (lf 516143) (lf 8855337974269622157364) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 1098953083654209544) (lf 1892581) (lf 1892581)) (node (lf 3162411) (lf 7231952430489609371686) (lf 3162411) (lf 3162411))) (node (node (lf 2214830097) (lf 900799095949033488) (lf 2214830097) (lf 2214830097)) (node (lf 119310502125705) (lf 963875879145603136) (lf 119310502125705) (lf 119310502125705)) (node (lf 16980517101) (lf 7748461250260765179916) (lf 16980517101) (lf 16980517101)) (node (lf 3375457) (lf 1062947375842918450) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221666949) (lf 95662008287260) (lf 115462277578826) (lf 13221666949)) (node (lf 1974417) (lf 810743593928343580) (lf 1974417) (lf 1974417)) (node (lf 51132995510293) (lf 115461539381284) (lf 51132995510293) (lf 51132995510293)) (node (lf 135256306548920) (lf 9002893894868871446548) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 13892706443) (lf 981884785264377910) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651826838) (lf 837765193840148526) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869909) (lf 7969660047360073564168) (lf 6241869909) (lf 6241869909)) (node (lf 17249050865) (lf 972885277557686308) (lf 17249050865) (lf 17249050865))) (node (node (lf 84628054252196339615170568) (lf 927820693310210064) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 581699) (lf 8855446060660679245876) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 9127657480) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 111061815083046) (lf 3359035) (lf 3359035))) (node (node (lf 417827) (lf 105557411463192) (lf 417827) (lf 417827)) (node (lf 981897982089117834) (lf 981894675970031688) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911055) (lf 8117477196528920117260) (lf 16040911055) (lf 16040911055)) (node (lf 3375473) (lf 134152767569976) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1140924423) (lf 123156241842204) (lf 134154915053656) (lf 1140924423)) (node (lf 8929061901273753084066) (lf 1080962874132037660) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798002144061571222) (lf 105015306682418) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298289549712696230074) (lf 9002956945263654748180) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10805715081) (lf 927847081589604387) (lf 10805715081) (lf 10805715081)) (node (lf 12953526453) (lf 1080959575597416494) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218715) (lf 1062924286098178056) (lf 139103322218715) (lf 139103322218715)) (node (lf 3408145) (lf 16375513124) (lf 3408145) (lf 3408145))) (node (node (lf 51131384569877) (lf 6715398548333900709904) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630279) (lf 981884780365381686) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 666609713080860684) (lf 7047274567) (lf 7047274567)) (node (lf 3293509) (lf 1062940778773151782) (lf 3293509) (lf 3293509))) (node (node (lf 3825524773) (lf 1135002771930857496) (lf 3825524773) (lf 3825524773)) (node (lf 1495254456089477132) (lf 1135024762163740756) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 7852679219) (lf 747678904554389524) (lf 7852679219) (lf 7852679219)) (node (lf 3473789) (lf 972888576092618812) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1335429) (lf 900827137522073616) (lf 7969903274725300846660) (lf 1335429)) (node (lf 12550758539) (lf 963872580610506776) (lf 12550758539) (lf 12550758539)) (node (lf 102157552558725185994768402) (lf 9127583752) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662517) (lf 801722101559345172) (lf 16443662517) (lf 16443662517))) (node (node (lf 10403029131) (lf 1080959579020197934) (lf 10403029131) (lf 10403029131)) (node (lf 64325255864341) (lf 1135012667535654940) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101272265) (lf 14764728412) (lf 15101272265) (lf 15101272265)) (node (lf 1056891) (lf 1098969576328445988) (lf 1056891) (lf 1056891))) (node (node (lf 46732801155093) (lf 1135017070347386952) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723570860061) (lf 7600923348458071916596) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450662432) (lf 828737102253850632) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3359007) (lf 7748398214159633039398) (lf 3359007) (lf 3359007))) (node (node (lf 1319055) (lf 7084387473004291375120) (lf 1319055) (lf 1319055)) (node (lf 57729259987013) (lf 8265105217603160948794) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250187) (lf 6567788564747913576460) (lf 16846250187) (lf 16846250187)) (node (lf 3359063) (lf 1098976173398392882) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630585349) (lf 109964249595928) (lf 8707836088069808390212) (lf 4630585349)) (node (lf 11745419407) (lf 1008919572671741976) (lf 11745419407) (lf 11745419407)) (node (lf 64327672045651) (lf 9932890132) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781943) (lf 945837291111677972) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940485) (lf 1008913530995081268) (lf 9731940485) (lf 9731940485)) (node (lf 93694038668630720082395158) (lf 1135030259721961500) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003407855771) (lf 7231754255613330292744) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023615) (lf 1062950674377408548) (lf 2023615) (lf 2023615))) (node (node (lf 14429642899) (lf 1135026963804553306) (lf 14429642899) (lf 14429642899)) (node (lf 1564847) (lf 8043708256622689763380) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 7969876220142187741192) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 882796790993616934) (lf 3359023) (lf 3359023))) (node (node (lf 4362346521) (lf 963849490866536464) (lf 4362346521) (lf 4362346521)) (node (lf 110514207752328) (lf 1135012667535818816) (lf 110514207752328) (lf 110514207752328)) (node (lf 7584211051) (lf 76972793757708) (lf 7584211051) (lf 7584211051)) (node (lf 3490145) (lf 1098979471933276216) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4765048839) (lf 100066497314844) (lf 129755928952906) (lf 4765048839)) (node (lf 32439284441139) (lf 1008901980485435420) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 12818645028) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 7969903248337021779988) (lf 8389615707) (lf 8389615707))) (node (node (lf 7600842263877932630150) (lf 1080971125167358006) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825655861) (lf 864786791604420654) (lf 3825655861) (lf 3825655861)) (node (lf 6241869853) (lf 9002677715489687502856) (lf 6241869853) (lf 6241869853)) (node (lf 2105569) (lf 1098986069003108388) (lf 2105569) (lf 2105569))) (node (node (lf 3959660571) (lf 1008885487810838544) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 837769591886659638) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 8117513223126915891208) (lf 7047258149) (lf 7047258149)) (node (lf 3326269) (lf 120957419880486) (lf 3326269) (lf 3326269))) (node (node (lf 10773348927598900822020) (lf 117653515763736) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6241738821) (lf 8265105225299742343240) (lf 6241738821) (lf 6241738821)) (node (lf 1974385) (lf 120955675049996) (lf 1974385) (lf 1974385)) (node (lf 3506545) (lf 8117540271112959230008) (lf 3506545) (lf 3506545)))) (node (node (node (lf 40133852274697) (lf 138549404860444) (lf 15838576744) (lf 40133852274697)) (node (lf 1482805) (lf 900819985864507420) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 107764957872188) (lf 53332287348821) (lf 53332287348821)) (node (lf 68726792364093) (lf 990873288862040084) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5570207763) (lf 963877535526600768) (lf 5570207763) (lf 5570207763)) (node (lf 32439015923739) (lf 9298239972726016966702) (lf 32439015923739) (lf 32439015923739)) (node (lf 138553499295962) (lf 6789149491433807593480) (lf 138553499295962) (lf 138553499295962)) (node (lf 3522833) (lf 1098993765584617508) (lf 3522833) (lf 3522833))) (node (node (lf 85837127663781805736280084) (lf 8855220860888101011472) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217785703672605851654) (lf 8855401025763917086774) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 7231790286609372577804) (lf 16040911015) (lf 16040911015)) (node (lf 3260743) (lf 107763548586026) (lf 3260743) (lf 3260743))) (node (node (lf 7046897703) (lf 900818886352863256) (lf 7046897703) (lf 7046897703)) (node (lf 12322920488879339913230) (lf 1080987063388209236) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662547) (lf 9932406804) (lf 16443662547) (lf 16443662547)) (node (lf 3383707) (lf 852028) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335431) (lf 1080971122617221136) (lf 115461874925636) (lf 1335431)) (node (lf 1941675) (lf 927847081589604376) (lf 1941675) (lf 1941675)) (node (lf 133605361377491) (lf 990896930509520904) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443547829) (lf 7969795161945964691476) (lf 16443547829) (lf 16443547829))) (node (node (lf 13624270987) (lf 878301994975412276) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 1080973869248479260) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357961290) (lf 15838576735) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007727) (lf 828760191729549348) (lf 1007727) (lf 1007727))) (node (node (lf 83418980840616371454885892) (lf 119857706909780) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723570810909) (lf 8265006135112823734324) (lf 68723570810909) (lf 68723570810909)) (node (lf 1013431976714764448) (lf 7969822176946659196936) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522847) (lf 801731997163995174) (lf 3522847) (lf 3522847))) (node (node (lf 1564827) (lf 7379562399781945344016) (lf 1564827) (lf 1564827)) (node (lf 57729259986953) (lf 8043681241621995257920) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930661) (lf 7453232280287582666764) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277145) (lf 909824988243640370) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483200005) (lf 117660831105048) (lf 9003002007648207601732) (lf 2483200005)) (node (lf 131403384971431) (lf 123151745450008) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158293) (lf 105015708942372) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577667257) (lf 1098959680723976212) (lf 16577667257) (lf 16577667257))) (node (node (lf 5301739535) (lf 1135014320561684532) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957911) (lf 7600869301964008489006) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 630578721601978376) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 118753161871396) (lf 2105473) (lf 2105473))) (node (node (lf 963870385950048390) (lf 1135039058432458864) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 96718788228421268288241696) (lf 1008905279020630068) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892515) (lf 108860778528776) (lf 1892515) (lf 1892515)) (node (lf 3522863) (lf 91266444918822) (lf 3522863) (lf 3522863))) (node (node (lf 6510092321) (lf 1134986279256752144) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 8265123235300205346880) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 7969876222341210996748) (lf 7449960495) (lf 7449960495)) (node (lf 3195235) (lf 882806689014251576) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13355786375) (lf 107215269134364) (lf 118761349382226) (lf 13355786375)) (node (lf 92487031301390908245950482) (lf 837768490630152220) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215151126) (lf 12819152934) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599019) (lf 118757188632596) (lf 16980599019) (lf 16980599019))) (node (node (lf 1224988445433233416) (lf 878307492936286266) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3825655833) (lf 900815588623450158) (lf 3825655833) (lf 3825655833)) (node (lf 53332555767837) (lf 882780298319003656) (lf 53332555767837) (lf 53332555767837)) (node (lf 3162371) (lf 990902974870536228) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 837748699420655632) (lf 14698111123) (lf 14698111123)) (node (lf 5704851525) (lf 864791189650931766) (lf 5704851525) (lf 5704851525)) (node (lf 7852564549) (lf 972852293282758664) (lf 7852564549) (lf 7852564549)) (node (lf 3440961) (lf 7969939287029645459494) (lf 3440961) (lf 3440961))) (node (node (lf 127005875364007) (lf 138546786828312) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241738765) (lf 9298167929425630068808) (lf 6241738765) (lf 6241738765)) (node (lf 1657395039200723052) (lf 9002956940865608237068) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3309941) (lf 13153894460) (lf 3309941) (lf 3309941)))) (node (node (node (lf 110510650499205) (lf 819750800632234030) (lf 972892975212986450) (lf 110510650499205)) (node (lf 64325255864371) (lf 900822184887795740) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332287348761) (lf 13154115652) (lf 53332287348761) (lf 53332287348761)) (node (lf 139105067245805) (lf 9003074038853966594068) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10403094675) (lf 1008913531800387648) (lf 10403094675) (lf 10403094675)) (node (lf 138001260109979) (lf 819754093865517108) (lf 138001260109979) (lf 138001260109979)) (node (lf 778331) (lf 7453232278088559411208) (lf 778331) (lf 778331)) (node (lf 3326229) (lf 1098997064119549988) (lf 3326229) (lf 3326229))) (node (node (lf 270363) (lf 7084360451406527102992) (lf 270363) (lf 270363)) (node (lf 127007486189767) (lf 864793388674187322) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720617126) (lf 7969660049559096819724) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359055) (lf 11409358890) (lf 3359055) (lf 3359055))) (node (node (lf 7046733833) (lf 981883680853491736) (lf 7046733833) (lf 7046733833)) (node (lf 1071978770998051014) (lf 9298239994716249522262) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315731) (lf 81370840072212) (lf 16846315731) (lf 16846315731)) (node (lf 107212047581200) (lf 115455700910140) (lf 107212047581200) (lf 107212047581200)))))) (node (node (node (node (node (lf 286725) (lf 810737552788455440) (lf 120953259130940) (lf 286725)) (node (lf 58827831894059) (lf 864791188308672536) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 860280996443275272) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 91269397528596) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 109960827576454) (lf 878307492130979886) (lf 9003002018643323879512) (lf 109960827576454)) (node (lf 64324987412517) (lf 1135009369000722460) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287234073) (lf 108864469794886) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304224653533) (lf 882796790993436708) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12013756563) (lf 1135014321366990912) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998013082) (lf 837768492375031860) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827031) (lf 8707610875103090622472) (lf 1827031) (lf 1827031)) (node (lf 3490073) (lf 134148204068900) (lf 3490073) (lf 3490073))) (node (node (lf 221199) (lf 8043591143241168617488) (lf 221199) (lf 221199)) (node (lf 8486466157489772093634) (lf 900822185693216826) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742763) (lf 801717702841630732) (lf 7315742763) (lf 7315742763)) (node (lf 3162451) (lf 828760194950823986) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1335443) (lf 107214061027352) (lf 134153572876356) (lf 1335443)) (node (lf 61026049810471) (lf 1080969471201902616) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089990970752647314) (lf 105012755988492) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023667) (lf 7231952420594004721684) (lf 2023667) (lf 2023667))) (node (node (lf 1155085) (lf 878307492533633076) (lf 1155085) (lf 1155085)) (node (lf 134702591025301) (lf 123151745450012) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733439179) (lf 118760074444888) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105591) (lf 97863514603556) (lf 2105591) (lf 2105591))) (node (node (lf 98966046916740) (lf 138549404860500) (lf 98966046916740) (lf 98966046916740)) (node (lf 532543) (lf 7896107282434980642868) (lf 532543) (lf 532543)) (node (lf 942181) (lf 972852292208787464) (lf 942181) (lf 942181)) (node (lf 3309861) (lf 8707664934791293583398) (lf 3309861) (lf 3309861))) (node (node (lf 8191210140627507527822) (lf 8265006115321614434320) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12101532535098123517960) (lf 8043708263219759530048) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16980484331) (lf 9002758782482003574796) (lf 16980484331) (lf 16980484331)) (node (lf 3490139) (lf 9002956961756329164850) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221568645) (lf 138549404860440) (lf 13288407110) (lf 13221568645)) (node (lf 16174669969) (lf 1080987063388209176) (lf 16174669969) (lf 16174669969)) (node (lf 48933972254741) (lf 111063492804644) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753999134936) (lf 8117450179329202356244) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 9731956871) (lf 900827140072210486) (lf 9731956871) (lf 9731956871)) (node (lf 7010591510958326464662) (lf 9297969756748374245422) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321755) (lf 7231790284410349322248) (lf 6510321755) (lf 6510321755)) (node (lf 8657969217) (lf 909834881834975268) (lf 8657969217) (lf 8657969217))) (node (node (lf 84626873552489231146975240) (lf 837748699420622864) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1153027620231119008) (lf 8855401024664405458996) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990819) (lf 115457848393736) (lf 1990819) (lf 1990819)) (node (lf 3359031) (lf 882796793409601574) (lf 3359031) (lf 3359031))) (node (node (lf 1335331) (lf 98959536390168) (lf 1335331) (lf 1335331)) (node (lf 120410416439435) (lf 9298239982621621616704) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194319) (lf 108861046964236) (lf 16175194319) (lf 16175194319)) (node (lf 3244397) (lf 120958627840056) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13356032135) (lf 117660831105052) (lf 120960775323736) (lf 13356032135)) (node (lf 133603213631667) (lf 963869282075574300) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 860288695843356722) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 7969939277134040809492) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731956873) (lf 1080966176089964602) (lf 9731956873) (lf 9731956873)) (node (lf 106115288719541) (lf 963865983540953134) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820701) (lf 972852292208590856) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 14764703780) (lf 3244301) (lf 3244301))) (node (node (lf 33537051025421) (lf 1080943082922541072) (lf 33537051025421) (lf 33537051025421)) (node (lf 1026930679425286276) (lf 8855337975369133785142) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 9003001974662858768392) (lf 16443547845) (lf 16443547845)) (node (lf 3178821) (lf 9002983976757023670310) (lf 3178821) (lf 3178821))) (node (node (lf 1035923583015338118) (lf 95663149137944) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7315628045) (lf 1080977167783460942) (lf 7315628045) (lf 7315628045)) (node (lf 140753663541484) (lf 8707854071681992327180) (lf 140753663541484) (lf 140753663541484)) (node (lf 3219847) (lf 1098986069003108412) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 837759150552727568) (lf 108864805060676) (lf 1106053)) (node (lf 10994736881380117200906) (lf 1080963973643681816) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 50033618214931) (lf 882810539452432392) (lf 50033618214931) (lf 50033618214931)) (node (lf 112434676543674628493180980) (lf 747678908983590932) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 2885787659) (lf 981880387217866798) (lf 1098999263142936668) (lf 2885787659)) (node (lf 64325524332597) (lf 981890277923356700) (lf 64325524332597) (lf 64325524332597)) (node (lf 123709622509769) (lf 14093639762) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153060609606910172) (lf 972868784883023908) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1220629) (lf 981894683016511560) (lf 1220629) (lf 1220629)) (node (lf 68723839311931) (lf 8855274923874838855732) (lf 68723839311931) (lf 68723839311931)) (node (lf 12986944728738600517664) (lf 97865662087176) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3473693) (lf 7231889380094826070054) (lf 3473693) (lf 3473693))) (node (node (lf 86441664369572614215221262) (lf 7084369458605781860368) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 1008908577555513402) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 9395535884) (lf 15906726091) (lf 15906726091)) (node (lf 3342675) (lf 972875381952970802) (lf 3342675) (lf 3342675)))) (node (node (node (lf 872488965) (lf 107214866432024) (lf 9002956971651933814852) (lf 872488965)) (node (lf 11745452199) (lf 1008916274136809496) (lf 11745452199) (lf 11745452199)) (node (lf 64327403610195) (lf 105012756545548) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880279) (lf 9002839851673342902292) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946296333) (lf 963877534721294388) (lf 1946296333) (lf 1946296333)) (node (lf 134152768102548) (lf 1008926169741606940) (lf 134152768102548) (lf 134152768102548)) (node (lf 121510733373595) (lf 6124949611188743929864) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056431) (lf 12348489764) (lf 2056431) (lf 2056431))) (node (node (lf 5838675991) (lf 1080981571400237142) (lf 5838675991) (lf 5838675991)) (node (lf 1581247) (lf 9298059832039456702516) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 7305793433487435923464) (lf 1925349) (lf 1925349)) (node (lf 3244331) (lf 101166210285606) (lf 3244331) (lf 3244331))) (node (node (lf 4362346525) (lf 8855337954478412857360) (lf 4362346525) (lf 4362346525)) (node (lf 119310502109321) (lf 981890277923520576) (lf 119310502109321) (lf 119310502109321)) (node (lf 16980484325) (lf 7969822179145682452492) (lf 16980484325) (lf 16980484325)) (node (lf 3408225) (lf 12348522552) (lf 3408225) (lf 3408225)))) (node (node (node (lf 882786900221427845) (lf 107214061027356) (lf 118760812511306) (lf 882786900221427845)) (node (lf 16174817425) (lf 819750793317302300) (lf 16174817425) (lf 16174817425)) (node (lf 64327672045589) (lf 115455096930340) (lf 64327672045589) (lf 64327672045589)) (node (lf 140753998905528) (lf 108861583835156) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 11745222791) (lf 1008906383028650038) (lf 11745222791) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 8264979110216524578862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605909) (lf 8117233999950018412552) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050849) (lf 990899676335603748) (lf 17249050849) (lf 17249050849))) (node (node (lf 84628054252200188107210760) (lf 79170474541072) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 614467) (lf 9298167918430513791028) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 129751499767816) (lf 7315726437) (lf 7315726437)) (node (lf 3506491) (lf 7748542329347709157414) (lf 3506491) (lf 3506491))) (node (node (lf 1368227) (lf 109955994845208) (lf 1368227) (lf 1368227)) (node (lf 1053955576127045770) (lf 1008916274136907848) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911023) (lf 8707773006888699510796) (lf 16040911023) (lf 16040911023)) (node (lf 3408241) (lf 7969939296925250109496) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1677795335) (lf 123158389325852) (lf 14764802140) (lf 1677795335)) (node (lf 8929043885775664726162) (lf 1135006070465789980) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061472918) (lf 105015708975160) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 8117540251321749930004) (lf 2072701) (lf 2072701))) (node (node (lf 720655664502898824) (lf 927848738507571264) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 105565532897460) (lf 1135002771931168814) (lf 105565532897460) (lf 105565532897460)) (node (lf 138553499295962) (lf 1098953083654012936) (lf 138553499295962) (lf 138553499295962)) (node (lf 3440913) (lf 972892974139195428) (lf 3440913) (lf 3440913))) (node (node (lf 51131384569869) (lf 7379481334988652527632) (lf 51131384569869) (lf 51131384569869)) (node (lf 47834058006599) (lf 1008906378532257846) (lf 47834058006599) (lf 47834058006599)) (node (lf 6912794663) (lf 6124985642184786214924) (lf 6912794663) (lf 6912794663)) (node (lf 3342661) (lf 1098969576328986662) (lf 3342661) (lf 3342661))) (node (node (lf 2617548809) (lf 819754091852234776) (lf 2617548809) (lf 2617548809)) (node (lf 1695823) (lf 1008926169741606996) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 801722100888141844) (lf 7718199347) (lf 7718199347)) (node (lf 3506557) (lf 14093533244) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597573) (lf 963877532305375248) (lf 8117477227315245695044) (lf 1597573)) (node (lf 15772115115) (lf 1008908577555300376) (lf 15772115115) (lf 15772115115)) (node (lf 102158438002440724053245970) (lf 945860934235734024) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664576181) (lf 7231925398996240449556) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11476770955) (lf 1080971124630487086) (lf 11476770955) (lf 11476770955)) (node (lf 33538661720085) (lf 927851479636181020) (lf 33538661720085) (lf 33538661720085)) (node (lf 123159866687688) (lf 14967079004) (lf 123159866687688) (lf 123159866687688)) (node (lf 1056887) (lf 93462515236900) (lf 1056887) (lf 1056887))) (node (node (lf 46732801187861) (lf 1008919579315667022) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738221977629) (lf 864790090139303988) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345474265) (lf 7231952413996934955016) (lf 141302345474265) (lf 141302345474265)) (node (lf 3440927) (lf 8117333095634495160358) (lf 3440927) (lf 3440927))) (node (node (lf 1564833) (lf 837748701165731856) (lf 1564833) (lf 1564833)) (node (lf 40136939708425) (lf 9298167921729048674362) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250155) (lf 6789149493632830849036) (lf 16846250155) (lf 16846250155)) (node (lf 3408215) (lf 107764085456946) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409392645) (lf 113262784528408) (lf 9002983993249698086980) (lf 1409392645)) (node (lf 16040452263) (lf 1080977167783411736) (lf 16040452263) (lf 16040452263)) (node (lf 51132995624981) (lf 105013293416468) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 972858889278554132) (lf 16577650871) (lf 16577650871))) (node (node (lf 79174300680324) (lf 1080962877555081268) (lf 79174300680324) (lf 79174300680324)) (node (lf 93696104730989123407855638) (lf 1135039055815114780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407790235) (lf 76974940848136) (lf 138003407790235) (lf 138003407790235)) (node (lf 1958111) (lf 1098979471933243428) (lf 1958111) (lf 1958111))) (node (node (lf 12282159239) (lf 1080987066810892384) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 8855364995867386429492) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 8117450172732132589576) (lf 1925351) (lf 1925351)) (node (lf 3440943) (lf 11140562982) (lf 3440943) (lf 3440943))) (node (node (lf 6509830169) (lf 981863889644453904) (lf 6509830169) (lf 6509830169)) (node (lf 972888033719779464) (lf 8265105220901695832128) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584211047) (lf 7453367388276404027404) (lf 7584211047) (lf 7584211047)) (node (lf 3514795) (lf 107764488110136) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 107214597963804) (lf 8117540281008563880010) (lf 9597689991)) (node (lf 32439284424723) (lf 1080959575597105180) (lf 32439284424723) (lf 32439284424723)) (node (lf 48934106587207) (lf 6980100132) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615675) (lf 909808495569223700) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187857) (lf 1135007172595253302) (lf 1187857) (lf 1187857)) (node (lf 31339772813337) (lf 7896071250339426730030) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605853) (lf 765686706262540296) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105537) (lf 13288128548) (lf 2105537) (lf 2105537))) (node (node (lf 6107144219) (lf 1080943082922508304) (lf 6107144219) (lf 6107144219)) (node (lf 1663171) (lf 7896044233139708969014) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 945830695518486536) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 11140923430) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 119852807454744) (lf 1368103) (lf 1368103)) (node (lf 7315480645) (lf 8855401035659521736776) (lf 7315480645) (lf 7315480645)) (node (lf 70926084186217) (lf 9396092940) (lf 70926084186217) (lf 70926084186217)) (node (lf 3539313) (lf 972878681561825336) (lf 3539313) (lf 3539313)))) (node (node (node (lf 4899086345) (lf 138551552344092) (lf 16375513192) (lf 4899086345)) (node (lf 33538930286643) (lf 100061195714588) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106603593) (lf 778300) (lf 48934106603593) (lf 48934106603593)) (node (lf 114852675792889672658419804) (lf 9003001981259928535060) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5570256915) (lf 981890282822516800) (lf 5570256915) (lf 5570256915)) (node (lf 94905178124558541550665754) (lf 6863008549512073887796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16913244378) (lf 747672308961034248) (lf 16913244378) (lf 16913244378)) (node (lf 3178773) (lf 990910671452045348) (lf 3178773) (lf 3178773))) (node (node (lf 85837127663781805736280076) (lf 9297942718657935556624) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821732469624815622) (lf 9298239977124063477814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 7453151215494289850380) (lf 16577781959) (lf 16577781959)) (node (lf 3490121) (lf 7969876238833885413418) (lf 3490121) (lf 3490121))) (node (node (lf 7046750217) (lf 927840484519739416) (lf 7046750217) (lf 7046750217)) (node (lf 131405532717255) (lf 1135030259721961556) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 945837291111481364) (lf 16443662515) (lf 16443662515)) (node (lf 109964249595939) (lf 15838576700) (lf 109964249595939) (lf 109964249595939))))) (node (node (node (node (lf 1597575) (lf 1134996725959720976) (lf 118760409858116) (lf 1597575)) (node (lf 1941645) (lf 105558753935384) (lf 1941645) (lf 1941645)) (node (lf 120410953375891) (lf 105012488110088) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135041812513980596) (lf 801722104512135188) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11476885643) (lf 837768497676632116) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025198314593337364) (lf 1135017065582231580) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104575551798932480008470554) (lf 15839518828) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 974959) (lf 97860561813540) (lf 974959) (lf 974959))) (node (node (lf 98966046916740) (lf 119859854393428) (lf 98966046916740) (lf 98966046916740)) (node (lf 11658630518499585720348) (lf 8855301945472603127860) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 9445746397716005191840) (lf 8117396129536604045320) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178789) (lf 7231925408891845099558) (lf 3178789) (lf 3178789))) (node (node (lf 1826971) (lf 7600923328666862616592) (lf 1826971) (lf 1826971)) (node (lf 57730333745221) (lf 8265042170506912530496) (lf 57730333745221) (lf 57730333745221)) (node (lf 8389533805) (lf 91268860657676) (lf 8389533805) (lf 8389533805)) (node (lf 3293529) (lf 118759201898546) (lf 3293529) (lf 3293529)))) (node (node (node (lf 4630683653) (lf 119859854393368) (lf 1062957271447568452) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 131948912214040) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133264076869) (lf 101161445556260) (lf 51133264076869) (lf 51133264076869)) (node (lf 17248985305) (lf 7453367392674450538516) (lf 17248985305) (lf 17248985305))) (node (node (lf 3154239499) (lf 837769597188259894) (lf 3154239499) (lf 3154239499)) (node (lf 135802102669491) (lf 810743596075876398) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 8707493781512778776584) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067569) (lf 120952453562404) (lf 8658067569) (lf 8658067569))) (node (node (lf 31337759285257) (lf 79166716444688) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664705601568) (lf 1080962874132299828) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990891) (lf 7969885227341442498568) (lf 1990891) (lf 1990891)) (node (lf 3162419) (lf 1062940778772791334) (lf 3162419) (lf 3162419))) (node (node (lf 12953329809) (lf 8855401004873196158992) (lf 12953329809) (lf 12953329809)) (node (lf 6107553867) (lf 8855419045659984740416) (lf 6107553867) (lf 6107553867)) (node (lf 7449927727) (lf 8117450174931155845132) (lf 7449927727) (lf 7449927727)) (node (lf 3309923) (lf 9002893914660080746552) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208351879) (lf 109962102112284) (lf 120960372670546) (lf 11208351879)) (node (lf 92487031319405306755432466) (lf 864790088797028380) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103367511432038939215052822) (lf 11140849702) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599003) (lf 120956211920916) (lf 16980599003) (lf 16980599003))) (node (node (lf 1224996691971784716) (lf 900827140340645946) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 4362543157) (lf 8855337970971087274030) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 891787497707962376) (lf 8389402717) (lf 8389402717)) (node (lf 3187075) (lf 111057654333476) (lf 3187075) (lf 3187075))) (node (node (lf 12550627467) (lf 864770297587531792) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115941660810297348) (lf 8265006136212335362102) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 8707836055084459556872) (lf 7852564517) (lf 7852564517)) (node (lf 3473729) (lf 9002956955159259398182) (lf 3473729) (lf 3473729))) (node (node (lf 127005338427527) (lf 810743593928343576) (lf 127005338427527) (lf 127005338427527)) (node (lf 7315480589) (lf 9298239987019668127816) (lf 7315480589) (lf 7315480589)) (node (lf 1657395039200723048) (lf 8117540246923703418892) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3342709) (lf 945863679390810172) (lf 3342709) (lf 3342709)))) (node (node (node (lf 79174032212100) (lf 878301994572759086) (lf 9002984000946279481426) (lf 79174032212100)) (node (lf 33538661834789) (lf 102260219002908) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106505241) (lf 14966882372) (lf 48934106505241) (lf 48934106505241)) (node (lf 139105067245789) (lf 765703198936973348) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12013707411) (lf 1080969471201902627) (lf 12013707411) (lf 12013707411)) (node (lf 138001260044443) (lf 8264961099116549947444) (lf 138001260044443) (lf 138001260044443)) (node (lf 778327) (lf 91268592222216) (lf 778327) (lf 778327)) (node (lf 3375385) (lf 120953259130916) (lf 3375385) (lf 3375385))) (node (node (lf 270359) (lf 7379508356586416799760) (lf 270359) (lf 270359)) (node (lf 113812943986823) (lf 7896071256936496496698) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584161895) (lf 666609717644263436) (lf 7584161895) (lf 7584161895)) (node (lf 3408207) (lf 1062942977796407338) (lf 3408207) (lf 3408207))) (node (node (lf 7046897673) (lf 1008905279020367896) (lf 7046897673) (lf 7046897673)) (node (lf 999912930287337614) (lf 9298167939321234718810) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315699) (lf 1062930883167944724) (lf 16846315699) (lf 16846315699)) (node (lf 89619861569552) (lf 1098993765584617532) (lf 89619861569552) (lf 89619861569552)))))))
set_option maxRecDepth 524288 in
private def p29633 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12f225dc505097512fe28284be8a3b140c28e451b8a06146a290c5030a4145b61aa91908a9315248b650bf8a0e42fa86fc1d321bd433619990cca347013485451a18296467e3d887038fc61c0a8ced09d076d079e2bd81e6a2df136c8b7519b807e0d7a395c7e30e551d263f18748a16342c412e519984220c027a2c60d06be1db43ee4e139e8a384a8cbc6fb0fb946562bc864886d715941b551938b4616a42a5412382c2048a8c8c0670af60e3a8c7c1d30cc2196c13940cb819e032c015435f86960d7a8c6c53b003e44328c5c4fb0d9214427c4c15f1f1146262e185e6a30f461c2178449088a390a8c3d187087a10e472251879cce1144814442586b210927a2d1871c1211447a25187887a10e47025185835e0c348c1c15502e9460621e902aa2ff114421e902ca2fb058406281a68e271d94389516f837a45ba8bdc6610605145627d851486d3011c1b445c59c163ce40b48da08b8717142e1854aa2f313ec0d884dd0a2132ce659917902da05bc6555179999e05a465d4cb3998a32cc0b58d28a2ef016c8bac04500fd45ce7269037086240ba8b8ce77207a10ec84146fd869600fc08d86fd06bd109630084249ebf1b342d6868a9c27384c7af843b1e953ffe71e8fff08763f9a212c10b084945be27d86c90a2243b419f516d8a76007c0f4430586620c128b5c101084d45a600b801f00fd459e8af9160a2cb01140909163803601fa8b0c05b03d1457e2bc85750d7509760e6825ca2bb10c421d8d34a2b70d640808424a2b319841825157a2ae35542188d5aa2af110c21b8d52868f1b441a3504b86b21092808c0450109379e05d822c860f0cc41834dcd866219841834dc38b9e172c2a54dbf8396023c10745238db2148a6d7cdaf20660e748084daf87460e5c8254d739b5e05140a08d729b5f36bc09f8d7c9b6f36dc6e18dbf07ae379a6e1cdb71b9a0f546e14dcf8746154c1af4dcd87b636de6e78dcd07c236da8aac6ad0d4a193a8a9c6bf0cf140ee1ee83d92075454619885f30bee0c0a8a7c1cb0122083a3b6c7ab0ed91be607a803d053a10f486086f902351bee3d586fa8dfb1dbc3ab86fc9acf35546b384391a6d32fe1f083e3197d453629b85390cd942762bd909ca297045c0ba51498d621abc35681dd059e068411f41df8d621abc0ef823e8803140c0648400a28f0cbc36d81c3068d451636d8520a2871b4434751418b760cb405d822aa27f1b0c19e513d89f61b14289513b8aae00cc86a51398ab6161c0e5808f03aa083489bc72d0e3d44d62f6844901e6046c12e91338e7e1bda898d1110d961aea895c6db225544be0a08449023544b6048820c8e7f1f9439f512b8a06070c2915129819203ba893c54b0c2616c215bc32b056d439e19390e6a24b0d5403080d3071d079e0e78067046e079a891c2bb2139448623a847d1481447e80f83e120cd447604c83cca2371d6439ac7f50e6944660cb81a501dd445e27d851302e644563d791138fd61c2a3e6c7cd0ef9444632e865b0a95443e2c885d2a21b073c0f3510b81320f3a84ec1cf213943fe6ec902521fe404a6ecd10b07b20f5c6ec510ba0aa0f946e451099a62441e6a783d71a8544161978346a207061c06f510182ae128a87fc3df07ae36e287ec5bb0bbd43ee2dd81d9045942be28480d3215d43e604c83d0a1ef34c487acd4f07ca32da879d0f3204a0f8c6ec50f387c20f9c6dc50f19baa41c41f29020a1df13ec0de90e70a2643b63b087b58f6e1ed2875c32b05b2439a874c6d70cb6184c34550e7837a0d02872c65902b20bda871c3310cd2170c35d50e18a0a0cc433586ba86cf01341b350df8c02042c13750dd8ade01541bb50db813e14f429d85370432056c01546518cc21aea326c6510d4e193286cc7950fea1bfa86bc6df0ecd07560e4803903a943560e490d3853207523e3c7e10f8d434614c90cf8ce2183a866c63702760b2a865c1c903a9432600c80110105431e012801106d143162a2853106d5430e21e80f5023943062af829d03a942fe31b813b08d942f608e86f98e4a1f2c37c412980960d9a091c65f0979022609480130245021e044800f010d42ee2818522a16f0d5c85b50b9a166047a85bc59901460f3a85ac669060542ce07e80fb034d42c639f87e50fb142be2e884008d2714242e8840486cb0d4c1b246918d221a9434950ad8a1210023e6c7f50f991de63f287788ee30d4c1b546df8dbe1dc2003c007000a0a0c85650a986a642a2396c7e50e591e2e00380030b0e0832371c6e30f151f0e2b683748dc31b843e150ad85e617b412f47438dc61d0a3b9c6e10ee542ae1a98368a153159c1b5474181fe049a397c7410fc21cba853c1b709f601cc28990a581c6428e3d986f18fa61bc2850c135027200aa84fc137026600aa84ec06703d10cfe193833ea137026c11882189d6f0f846a54e9d872a0e8c1cf8d3e84cf073c29c826703d509f674e827d1d6d3ed684d8fb504ee0a2c7504fb59f1a09e475d427d84fa3b0c13c8f949f131aac3528215060d3a7674e828f04ee0a2c754427d84fa0a4c74f4eb79f6a3a7675b828305323a7275bceb704fe3e227daceab1f060a1c7da509b9f0a3abc13f8faea133012c1b550978092049a84ac42d087e39a2017d095212e00bc0198d6ca12f42546608039195542560188037007a32b2849c1bd0679) (ReplayFast.packedGroup 6 0x54292ac6a70d5a1a3a929d23d229d49461df924f8b820fca2fdc5fb0d7508ae2e0822aa49b1d843da8514a497165c10c52498cd20c1a923c65f09da1a3a922c71f2195490e05d85bb225d47c618d91f0a48302ec06f523f89c61b04289523d8f661efc37887ad0e6a02ec2dd90fd0fb607dc07052158636485291dc35d202548e62b390aaa46f1b0c91ac33f246719ec918c7bd0eb548be03a80e0a45b06f48e7522ba37e1772914c515244f467c0a7522580960d92900c6c72401488e38186eea3ef061c90245078a0e47da910c7290edd487e8518514a43b1cd437546598cb20efc251521ba37a053a90cd09f0599485e06183f4a42b06bc27191cea42719ac26052118b56152a907c0b5016600aa906c4f9097d482e098845ea39716e48e55209817a0fd41ce85dea40f012405b5205867e474c06f52038b7648068ed87d70bb947862cf86bf09d6055c32a83bf0cf6478425151ff8cf647f638987f0a3f705dc8d4d1a901bd47e602d910ca2e745cc2895103a20605da8fbc6370d7547d62b28362a3e704bc0a751f18d860cfa8f7c5b907e547b621e901ca3d715ec1c651e9833603ba8f3c15709ae479632a84a2a3c707f46a751e18eee1fba8efc1630cd612fa8eec37b07fd1786359846e8bb7178434c85daa3b706bc8ecc6c7067d475e33d91d58d3a17728e9c6f30ec14746364833ea39f1b2419f91cda1da144a8e5c0bd07e547263df85dea22b05dc88a8512a38f197c25f51c58b720dbc1fa47d78ec61f5a8e1c1c10a4147068898700a37f46d428a51bd8e0e1d82821c3bf06de410a8ddc1570caa46e620484a0a36f144c8dac7b50fa946ce3be86eaa363092404351af8b0643f28d6c5c1045946ae070912d0bbd46a6378870ea3331954250517d87b23b228b9c67b22cf1ef43d75145a29e44fe85180e0a26b015c02c81a68e37003438d50a5a14a453a897c0df0bba44b637a87d6a24f171c2014f458aba3d1288bc5c70bcd44061bd846ea1e719543e150f1817a0382877c6c109c61442875c7bf0bb94356085860104e14346007801b024d4306381814ea127158c893503b839e459a6f3c1cd2269373e0d891168feb461c8b947f3806244ba3f5c55f21a10c9e19390ee8fd343cc87847e7866246623f2c50522f91f8e1ef903a8fc300d46e747db865a379a3e9c50322891f46193913e8df3072437c47cb8b1244b23e1c4fd22011f061a687c28f6f00f486047ab8abe43523d3c6c921d50d06193834084570cb4115420b8396082a107c1cb041d08360e5820c878b0d3c1e2451389f6144a1b8c34d06e10dde1a6837685730cac15c422d865a08b215ac32b056908a619682288413072c104425f839a097a12dc1cd04b51d961939092867b0c9c19e433b864e0cea19cc3270671105e1a8841686e70d341b94375869a0dd21bcc34d06f1104e1a8841288370d4420d441586a2105224fc4fd093d128e27e84a287e714041f9449d89fa127238bc7650e2d1d8e3b287628e7b1d9439e46f58eca1bd20c7c7b7031d1c463db87108f071edc3c147778f6e1e9a379c7b70de51d5e3db87768e0f1edc38347558eae1d52394c7570e5100363d5800c8f3f1eac3cf46e98f561ba23c6c7ab0f191efe3e987d08f031f4c3c047398fa61ce23c9c7e30f251d163f187448f331f8c3cc47bd8fd61fa23d1c7eb0f451e463f587908ef71fac3bd46a38fea1a8a372c7f50dc91e863fa87a08f2b1fd43ca477d8fea1df23a6c7f50e991d1e3fa87468f771f2c3ed479d8f961e723a9c7cb0ea51d463f087508dcf1f84373479b8fce1e6a38ec7e50e391b763f286dc8f0f1f943c346a38fe61a8a2b8c7c10ae114ae3de852a8e3b1eec295471b8f7e14aa0c7c71b031d1c6638c818e8e2f1c740c747158e2e063a372c715031d0036372800c8dbb1b74006470b836213ec28987af0fd61c2c0aa81750fd2195c33c87ad0fea1d3414482f6a1a707242ab90d2a34f01343b842f786520bda252c4fd0949128627e84a088b313fc22c445d89fe117222dc4ff08b5117e27f845e87e314041f843f58a020fd220cc3510831144627d85108a1b13ec286450f89f6143a84ac44721290dae1a9836a82471414091518b837a462a8bdc33122f50da61a983688a47140c2914347865e0d1a8b0c1cf22c142661a99098a2b30cc48ac516b86b245aa891c57b2245453e0dd913ca1cf1b2487341df8b12453a067c0cf03bd44761ab911ca1f30d5c87c51a58ab60752872c32921c9442e1ab910aa1bb0d3486e50c5809643121b3c35306cd04a61a98128a16b0cc485a423f866a08fa202c509080946461ab90988973141425c436386a60d8a1e9c35707a50f361ab83cc87970d5c1e543ff8a120ffa1fec50907f9100e284840285930ccc16442cd86660b32167c333059d10861ac842086130cc4184430386620c0a180c331060107a60e781e883cb073c0f241eb839e07aa84dc1d1213509ae0e9826a84df074c137442986b210a2211c3590845078e0e781e2871b0d541c644718a0e11c2237c50708dd11b6283846c858f0ccc16342cb86660b2a139c1d304e509b60e9826c84e3074c138421983a208621c7c355071d0e2e1aa838a870f0d541c3438986aa0e221e7c357079d0f461ab83d0884f0d6421344698a0e11a2235c50708d5147e281851e8983141426044bd8a0a)) (q (ReplayFast.packedGroup 6 0x15b41a587c10ece1b7c1ba837707de11541e7904b188e31342c4932c8f830d2c3f087c118b60a9c3218c33088e31423e0c451024230ca35acc55187a07fc99f41a3834a068c60e8c4325da4ca46228c55072a1ad49758c530c8630146198c51076e05044fa46b5834a068c60e932925d631146218c55072a30f41da930083474bb43e081a3034a307499486b5190e07f499493428d6b1ad41ca839718e91ad662c86b518ea07ec97592f118151ad607981fd03f231cc4f886fd088e1ad24f8c1410d6b190c65341a3834a307499487c118b231a40358af7072e07f461b81a30c8631cc4f8821d18c9068e0d186b508de0edc6538b2708ae497465149f193e231e257bd32903fa321a4f8c33106660cbc1798b0115ee0b6c4f84c69a65231d4634934298eb4bac60f4c698f823164994833106660cd41ca81fb2216078c0f292eb1816006429b864304320edc60382f316051f0664081fd0f81307613a8c1d1952310c634827f18e932a613a92ed267a09d460e8c3b268230f46298c3305023102629c563265231149758c0500a600d462a83950ada068c35a864308de3144654868918a610fc1af87670dbe0ddc22b925d18994d0613b8c40a67b09d462c827f221532a619983351952187a885d2eb18f207f46064c59983a31b40fe92eb1811308e1988333066a442c0f141a586620ccc19a81a51932308c62c910b803609cc654c53903c93166199833503c5308e19983351876078c02d81fd181130761988333066a305e136826b0a7214ae00d81ea834b14ac6408ca9034a0f9461741a5834a0f5c6464097812e08620d2d3290d720694199833503ca14dc201910a982714dc2b5910b07de0dd2295cc590a561f069758c0e8a5714ac9758c228a570f5c609933d0a56161c9a0452b87ae304c29585ef0f81304e9758c128f830ccc19a81e303ca4bac00c8537182e0f4425383e1183914ae1eb834b268a0734295877300a34ca4199833503c607949758051003214dc6088c13079e0e541f787c0a68b4ca419983350ad615b40f5805b18214d0e9758c10a6834bac603533fa5d6301262cc1cd26520cc4199833503fa078c0f28c43188a316402880190a6e14e42b5834b0746086461c858707ae311c1e783ef0f821dcc29585ef189a0ccc19a83e107ca314c61384a70132109c1e8801b0a6e07aa99ec331066a4cee2cc80a304314cae62e8333066a4cac29681e4a673161c38e5337801e42aa99ac0130ee14cce29b83cea6574cac62e47f3a32e1fca98cc55105124c62998c417265f1b8c3ba53198bda4c62996c5ef0e394cae19983350ee2003c0f1532986660cd42bd806703d54c9e0409325803202da991c555008210b41cf922121950dc62b68370a643129c87c531f80ba0e325c9c30d06362e4a98ec5672637011c3b853198892183298bc56721311aae35586b50c914c5621e860ca627042c3008272a623163c2d847398e4a1eec304400380060014107872f04bd1c6639c8718a61f17dc1364b11861a2c42986c2f32617161c6df46e78dce1c8a52eca5f14ba0c3c53753098ace0da2983c5ef01f2105a982c04502020492981c567075e0da2980c333065e4bfe57d89f505b62c4a97ec60d25f71eec39252f984ba1cfc3ec860ca5ef18343ef92f58e52432a979c2d9162d4bc619992ef865e0bba976c6ab06661ad419782ef0c914bae199833525d3016c0f146a38652195c35152e7a5ce2c4c1878b02a5cf0c4c18c8b78a5cb1b1c902c1b924094b8e5308b2f062a2c0a2fdc5ff0bf54b8632b867aa5bf38a47e6829d1d5d4b7605781ad02ed4b6e2b38128a5b307042915297a52e0eda927c0c3249d4b5e06280c700554b568e98340a5a7055432b82f68fa7070c3e952d18d82132428952cf898e0efc82852cd838242ea965c1bb24cd4b260dd8514a58f189409882b8a3ff13ac8ff52c58ac20d7a8ffc31523fd4b0e26b84d117ed48a609d8470a0b706dc9145059836e053a80bcdb70fc6405c1f2905a8213042408281a69bc741646f183d920694b068cf8146a57f137c27084d915554af60da83190d860b8419e52bb80ea497a95cc5d101a6100a95bc04d024947460de91d0a1d713ac2cf86bf036248fc8759172a4cb06b435f80af24c94ad635f81bb09b6494a881c1ad0de61c4488152b1815e06b495852b3835a1b1426e9252a56348fc851d0a301bd4abe10883068e2b1c54956c703028d4a9e953815d04d54aae03a814ea54f437c953826ca55304440d581748e0f1c1c3a55291a52205d2953c5ff09791e063c087b2a54b095487252a384aa0bda950c0ff04d54a7e09d846ea2e71b048b9529d86b20d5c25d529b8c0e045c73b52998e2e1e1294bc06b01c14a568d980e0a52712fc0cd90aca5231c443a7528f83ae1f6a8ffc1550cae47fc0bb528d8e061c52875c7b30d3a43aa385c4e30e154a2e02e9010a5130114092528780960daa942d0051c6e11447f05283808e0d92940c7030eba0d0293fc5ad0bcd49f684e83b8a4f71cd41145279808a42e293bc203060d49d66a68ce303e233fa939c11302e549c63d187aea4df06cc936c07301c149ae19f817724d31c443b05267817a037a910d22106bd49962cf9242a4c70ef4857526180d60ed292fc12d029d49762fa915aa4b71e8c3bf51ab8b0601dc8d55259a446038292bc515233e) (ReplayFast.packedGroup 6 0xcb487d523f862a4b4a8f8c1af23e11f860d8923e86970d2c3f047cb83961f2a3b2c6c90ec9449e064912691d34e2c9c688e9061a21d29c6c30f063621629c5c8db120a0c5442d5389811e161c10653878742111c1af53858aba0e841af5383894e0f42808c05d075a404294fc637253d4e061088deaa6ff01941c4537d80c2069a9bdd37b17a6120c519537b8902121c5205379a6f2387413f8df8a6f30a5c1408ea2a6ef112c2288e749a5f34bc9bb9371073a408a9bbd36f1a6134be9bb936f1a5d4dde9b8900ea6eb0ba40f25373872a3b5a824d049072a41da306c60d050a0a747d1460d8c1a39929b8c3a3072e411a9b7cd4d072a34f2606c05103e230329b6c5fb04e14dae28480c9034d4da60da814a907b073c1aa857b222120ee41d883d0a954d9e0d781b9036a24fa9b2d36526ce2c5c0888a1ea6cf045c08989f2a6cb273452f811515154d8e6738d1104fe349a9b0c30b061a29aa533c30b061a299a14fc255053d48262dc80bd0ec21d7c37987830f7e4824070535f8b92152a9aec0bb2146453a193c6c9064d0fd605e85b907e91b6e0e186db0a3d4d6e05084af07a14cd63658646a337108c2989334992f0e548cd45038a06325a9acc2a304dd4d5607982850df947a602d91e8a6333e0455352f380864d5289bd2f315f942c607985ed21624c623dbc1c90f6e44dc3e54c5b8036316a339c29b0ce54d5e186811c93e303d421889f0a6ab016c9a750c3857609bc00d8c728ce705b433990c2a6a70a849a8c0ff212d4d3e074807ea69b0aec13650a58376429299cc1cb0a9e4ce29a5c2bb03c54d2613a80888ed316143b45347808a458c0925345859a09ba9a1c5f7054a30ba9a0c1bd0d920d04876918a88231b74208871ca5334a641f9528da51a052299fc0bd0376487c070533d808a4cde02d8084a65b03fc13846e1a36a17720eac55503a916163708584a65717dc07f82a504e1140e281850509e1465e02a856f06e9430e2f5919721854ca609781b708fa1b04993d1a10a214c062b291a6a5fb028c2cc83d2a5f317dc13852f18a0a14241e683cb002214bc3b852ed8236465e8cb860ea4d717dc30f422b818608aa92ec1b123ee144a91ac48b0f361da2918c0f50bd61c6a8e4d1c9068148a6362914f23ef46d42ef51c9a3921d7a8f5d2310cf147a61d88084a2670aec177512f8202108a885c5050a12433e2c783caa17b01741c4509189d602bc0d686bf063647dc9354f81955613245524deb8cd6058c1834d8786360c545084ca98d86195491a4ca780ce47aa651c6d30c9d19463668650991b44cc12f4c87832247a237bc6d52385099e15d826704dd106608e84190f0e1bda63ac6d30c8e31a635985e698cb197c25c4c5b8a7207a262cc29702d242f48654c538b1e0f3a3c6c1c90f6d03de2cc83d08157012c023804d0ace15941b080ab01ee10f46a880f7087a3bb407b843d03fa14b48488f071bd635ac62d800f03de3dbc8868223045e44e47c040f78f1a3982046c35101ee023436e478d8f1a332220bc62b092d02ae62c80ab082e1e360fe8df48c1b0a1c70c441799a6330466a8cab0bd6105c8d287250f761fac662441785323312055c54d005a003c63280ab18a6338a055c54d0a5a31a463a81fd0bd603d42a6852d06a23a840e682890c1a1bec3c690c3082e014c055800c8c1b1f743064c758a5a07f40ff81f718ea3ad46398e9298eb07dc0ff854d190231d429681e91d09320614d8c0502d21f7437d90c298eb3a1415d8eaa882f105c22a838d1dad31a663481fd03fe07dc6c48d8518e70aec0f44c6d8cc21a2a634cc6905120a746c34c698bd603d40fb81fd1b0a361c0f482b125f131966a881fd1dd9317615d826e98b3398462c907698b70a5c8064c598a9a3ba4629c5eb03920a7497e87b68df3050437c4c518142028c1834c4d8c6e48a23a8c387071e01741dd4323a1960c8c3a88722988f08540af8300986f03e413f825f186e432a622c03d05e603cc10787310e5a1d0c38f825f0a4e432a621c4a722d530e62b08041219530de39f871e986706bc9354c2f8d1230962b1861e983f07c46174c1d8016097a3e4c7bb0f91306e2538c09084d304618a8b7c981f1b7437b46098fb21822606c1ed18e5302e02193269813004c01080b6980f17dc151826c980b10f42f590ce9807167c897460d8bd6183257bc04301d202024f8c1430235000e17980028d6b0794296933703c50dde19a832f223209420d2c5f52095068e29f821880a34cac02881a30aaa154c62141a39902158462a4051a65631740d28c1d06ee01449759329190e320460f839700a60104199833503c6079461180190a6e15ac6368331066a086463290cb18f21c7c179872d0dbe077c1ba8c8d07de0f3a028cc5d26560ddc0d181a5183a014435a47c18a6e16c235ac1fb03fa4bac605405198ba4cac028932906620ccc19a92eb03c6079461180190a6e086435a81fd184a30446048c070c860a9c1ca8c1b076e300c606844705e62e1a35acc5d25d64cac35a4051a5d6014435ac1fd181d0146020834b03920cc4199833503fa078c0f292eb18464d1400c8537181208642f68c0721961c7c36f871d0b1201421bbc1a318864ca46228c5506660cd435a92eb180a078c0f28c23001e006400d85370a7230ec1988335043230e40e68053072a))) (q (q (ReplayFast.packedGroup 6 0x34947fa83a31fb9443e1fb910ea8a7074ca294f45807e11447a254518c025142a39c03d198d507ea39941ea91f1abc354868e8f031e04927548d82aa30caa0fd42f283d522e0848422a91306f40da8a2ea90f06d40d789ce9cd339a421c8e46a84b289ca128a928c2f1abc3598616a90b1b1c1a054838d8e1772a40c35d17e951fe9dc91b5a36a176a1d3cb9f17622f0c1ae83a70bb5493692690e6a8fb03fc090522b8d8a48aa939c1ab24e551ee35486b328f3186c324547783260684077547586aa0d4c1d95473a85e06d40d789d8a8e351c4187831b150551c65cb830d15692b4e32b815515a619eaa37c273055944563bd87ae9f830f647e0501b89be144a80bd467135536de0dd91148fc736dc80b87e307ce0f8c80d5115815e138488a546d877e3722a35c9ab063a25f2a34d0d51899519e4ae895f062a2652a32c59f25c1518e188831315292b9605e80bb15c9518602180b6a8bf13ac26a84e717e52576187831b12b9517614b8e64a8b706d40d5895e9f07162c2d84a8f89922a3a712ce251f060a147555459837a1452a2bc5af0a9551563de8676a8a71adc01551cd8d924732a28c10b084d5026130940906094ea69d490ba86f301541bc544fa89e0c6418d895aa89f25a418b898ca89b0644290544b8d5e1aa43455449a1aa42faa23c015004602da992c00f264951161898a7ca7a750049e9413f9a9204fc7e2544386222de235bc6b90d6e040c9d85441842a02929fac35527e950fe5488b81062a2f127d1cfa304fe3bb2a1ecebb1f1a0a1c7fc543b82020482a1ccdb31fda0f647f05437825a0ad2a1ac30f14f950ce2b9838e9c970f6472551738b3e45caa18c5f704dd4fd61ab93f5170703241ff4b0f961e2c7c5c18311152550be0de81b1036e2732691d42f073e0e94691542f9fca0e846954d27a0063f841d18d26a85b164c10c542b9a92407c1d19068827f04fc72e54298ae60e1aa13c1c10a3d5076296941ca84b044c5d95423978e2a4c18a8b82a843398c1eb8e4096cb04bc0968b64a1434f948504a8786160c5c18c8a86a83f28940d58a90a83b14bc2e9541b96a20c6c5365419949a0c6c5634b0fa83229b41868b0ea8330c5c1858a84a7eb14ec9fa5417862e0c6455b54158b220f3aa09c8eb2823218418b88aaa81f003c00880d4a81b01841c5540b93b2045c4ff540983320b2aa03c13b23420b3aa02c0210241500e0968b5ca7db044c27486c109064fb29edc48309ba4f6aa00c111022a29da30bc6170c051d463a883b0a7fb4ff496353ff83b24b1a9fec70720b14c9e3609326a7f7107430153f98a7214fc2e953a3825a4ef23e8c113036a0c6c27487d10eba1d843818711274504de16582c9026e443256bc4e915ad4fde089835d1c814fd62a085d2a2970554188914aa7e712549665327836e120c08a84db264d4fc61308304a7df073c0e982c8a7db06ac28887b10f5e1c0c88993a3a746052a948d23f062a0554948535f8b9a4d7a9f5c4dd0226143c8cf8148a7d31ae435b90b302414f9e0248120a7cb0d641aa8468a343074c1ac86010a9545e624181b7022646848bc4ed99db20e5c76853e3828237b2850d0a108dd4f8603993e0a39b06f418b91cca78f0764709525b88de4f1c2345045a0d2407c1ca904482b305648fed25b0cb1410e0db812d27b52b5e33c8ad3a3fa05d2568cad315a22b5c8218ad89cfb181c73e53e18d82416a9efc11302a147068e08146a7bb008400d80d4a7b7468428753d982760b3a9ebd3d927ae29b29ecc11102262cfa9ebc11515514f2e35486b327954f561758648a7a7296c0898afc8c1b18347768df505123a829e8c6c520b54f0e36293c2a79f1b0426d8510a79b102422e53c5a78a3ba29e5c4950c8d4f2686c814e9dbb138c18d8edca78f04d42135049a092409a9e2d3731d914f0e096905aa783066416753bf897e12e40ae904aa39b13848e68764a77b46f49b453bb8d8a14529dcc6c50a193a7627684be9b5f36bc74e4ec587460e7476253b799c63b241d18ee8a76b11f45f553b3a16604f29cbc6c9272d4ec608381a6a75f032404a809926d64e7c1ff43798ade0de29d6c16302b6109a9d5c13b05991d5e00d8080874f0e9c3ab87d4a753064c23753a7835e4e9618d87d082ff42246f083e5206505ee3d1875a82f304440a3415182f205f40bd414d82a205fc0a653a3830a05d2385c6c10e153c0603181e89dc343541674ec79d8e3b8476983d51e014e86033910c96eb04bc0968b749d3b357474e8d349a8335046b583951a754e7e032846507194e7672493771cf54e6e008801901094e66321856880b3016c02c82cea72f121c82d539587be0fca9c9c03119b94e461c38d2ea71f468428a436f8c4a0dbc22f538d822a052a76ed18b21da1d92763cedd1d9e0f6c7634edd87ae0f8476e4fad85e63eb29c5c23d0ba5303e607811ca70b040c137537180ba0e2a9b7c5310a5a0aec639801b04e530de2f78c36988b0a046225257836e495a339c4370ce5301614d8c0498b300e462c4c818aae320295dc1b32575480e3639202a53713a494d470b86261c2a81dd2eb2075379e1448de6a6bb11149c252d3a6e24dba961c1bb26b9325e2a98c96a1630a24858465186621942928c4cb25851966061925082b3056432c5241837249028e7c1bb239d46ee26891baa1f7) (ReplayFast.packedGroup 6 0x1b1ca8040f7814603daa98c0672a613b6631586489d8b1b642e38521032a100a06dc18901b5337e66f8ec51db154ce4fa807312fd54c62bd838a99bf33ac66e839519bd54be03c8077128554b6319846eaa5717ec13652f78abe4bdaa94c073139d17e62fe85f90d7518be31786bb0bfa11c2a93c4351d9517ce21c8ef08be317cc2f886baaa4b198418451ad818646b2a91c1d90fb5436608984790296436422e552182ea444c3ad8338aa3f1b1c926c1bd2499547631486270a95546e0dc82db25024aea8dec2e52379515e2d39456a3271b4c8c986270c261922a8cc5b90bb9544e0dc9512aa2f0dec88081a1080554560dc80732a274b5407051bd80e641648de90e6a37f46fc87e52ab83664aaaa88d1bd2909543e34b8340aa1b197c32d86ad09264cd430c925b07024442964c6c52591542e1bd92b8aa130b448a3402380460f42a83c61326695416315846eaa071b5424a851aaa0316ec05d91aaa9ff0e1ca1494fd8aee1aeaa7cd2e729f14216219844b210901860308388a9f706e419f54f997460c2c5c5520983721b1c904833ea9db170492794ed045953de2fa84209cf739ec82054f5809a0d92a79c6af0d4a179a770c13b253e42fc9d08ee0a9e3186c34854ef8456493ca76c7830e7553ae36a90baa4bb1b1492e54df86aa537aa38c2e505b2283255bc30f156d50fea38943ea9d308f4a2954e78d8a1b045e354e588a24882a71c5830bb54e1e0189386980b155c6024c81806e3202a67c215299d3db62c98f6c8ab315842ac545b8366516a74ec65f1d39485e2e09216a6bb00d49ae53f38daa4fca9d5c63727554e862bd93a088230d4420852998a024a62798cfd71d6207c479854e1a9c207ec0fa8e8ea9c33be40f68f62a9bf15cc2a554dd9f923cbc0f88eaea8f73f2c6d583e51f6d0e9e1d3947aa0af40c46ef83d920ad530e1f18daa874f09341d3538b8026006c04243a78d5e1aa41d3938a8e5750b4110420184021cac3ae54898b220f2aa40c1f11bad501ea0390bea7d34fa4807839920454fa61cf8393208d4f1e00a801d01094ed60f88e7a9e733b947a981f120d12d866e9904f07b2407a1d3c3a70d665252568c37b253d29d63fa9187088e10b47364a51a76a2fd235bd0031e7207c475e43a78c3609242c594c30d6e4e6c1d386af0d521a3427683d10382536c12194530b3619bc13a82e909222d849fc90bd0842294482480e727d24f142af94b918721c943dd8611298e384a528c6af0d521a3427694c316c24fe421090bd0382514c16885b301ce4fa452893c7291229d456853c795be2f449e38b6696c3173498f8b82945f375c1ec9052874f530c35b82e929b6090c23982d10b66530c035859b0d5e1aa434684c3049228bca0f945316c252e4a4085830fae0e9aa6bcf3729ae3aeaa6dc04706d54fa602293e8a9b34bec30854d783e23fd2a6ac56506d1534e0a794d1a37a0ce2a62c57307ee4dc2a29c05b295d37261ea8dc8a7eb13542708bee9b7710f46dd46b7892a1ada7edcacd15aa0c345294e7ba10a10ec73d4f719ee23f6c3db8e308d6f186ca6180ed01ce0eb403e807b0d5e1aa4121868d27ea5314a2986b707fe0f1c27846b78d5e0874a61824327ea01f4076807b01ce5314a2994cf0d6e4fe41748272a99f057c18354c788721144a6394cd83e239aaa65ce0503e245fc82054aba98e52ac70054c7887211446fb500da01a384ca63843908a238d2a63d4c7294940368068f4103e23b0aa64cf351d72531e0f88fe4a98b4fa41564f4ba08207c47a54e059be638140f88e48a9733b24a4ecf4303e2408aa44c1af0fad44a60e091289ca7044c1df84091ca51b8636286e12771340e68194b903fa07bc7b44a2f945e5274a628b9f29121f5aa62c1b7236d530ea61947a96c3507c5b054c385d2090ca60d4b524e952fe06190faa96b15d40f253b5a76a28fca12c47514894ed624193b4a7b72d7c16e8a24a0870764a1b4b61a68248ac5b08a27284a410a8dbc6c5236e17723ebc7d729094e2e30d868a9edb15d49c54f058362044c9ed4efb9abe3d940f78efa9a0f341c7b68f0503de35a2683d4b519da07c468354b583fa52d2693cf2b03ee3eca691cd231a4d52f63eb91d8a94701e40a747d78fae520a6d2c0152945048e0918c529ab3112c2198d589a07340c67481f11ac532f66c881ef1b4932be65781f1197952ee6c881f71b0952e677f81f71d21488661c856100824882a5bcedf03ee3a22a5ace9303ee3c12717ce271c5e10e4715547d855e51f415554b3855e0aec15645598ab2154c78254b18aaa156c2b0903ea95f15d488654ad9dd60f5c76d4fd38aea08dc8864fbf9f7e114421d8fd29f7f3efc21e8fb899ab52b46638ccb08723352a56d4ad08a210ec6ac54ad9a7610f469954ab88763bd2a54c0492875529e7688e8703ee3372307c5eb0c1d34aea538d2b19b607c467b54a7a94e3b040fb8e84a94f07bc0fe8f3ca94b3b2c6f9843d1da928be51783271435528e01381d3294304841564bd597aa11e45174a7597364f1c5ad4a51953229449e38a74a91b0c34a46549f9a9207f4772549d97420c9c5ed5497a93607ce0f9949719c507ce0f981f91d15526e7e48f2f03ee346aa4cc5c921f22e0a93ad49324e9525e0f68cfea92b186c99a5493a92607dc0fe8e8aa9273ba40f78f56a923)) (q (ReplayFast.packedGroup 6 0x1bd256bc1170c0e2b5a7fecffd200e10cc7f251ef88d623d274ec813004a005c1ab8e9d10ba02dc47c80af28d9421e315849127c91bd620288ef120616e440980bd06a60d548b486f5120e1afcb1791ab076a23aa3c2c31525c11bd648188130dea23e4843962c8deb204c8438903080a23bc05e83bf23de1e1437a80e12c5f06cc419562d86ae0d6432f885d0972130c27688fd2c5702bc85244058ba20d541ab80d30809421e4098073106541ee840843b1ce940c683d90310872421ab14c35306b241ec818843b1cdd35564118391003e0d4c00b8801010201d46aa96291a6e10ec6675629886e10cc6634d5586a60d646658d55089a34ca90ec5c707f908ae965921d0455589e23e96270c56246ab10c35506b204b40979620ac4f11cc23e93e512351a4e0698692ac4b0984ad056238d961a32b10c8c9189a246a751c2991d45587e23e91bcac3b17f4210561b8b3e46da588c31b14b92a1e52e8a8716213aa67e68eed05163fe2700c65f084d37be6f782991c4537be7548e01050637ba754c28105363aa2259c6bb0966550ab0cc6870d021aeab0bc4b102c9585630e864ca883057ca20506da03e41b42288e5cac270c3c9705611898e138426c8aa4ac1f1b2c24b864eac1b15dc315931eac1712a433656098b16163435d5407870218dca0356078bea187aa11d3d713b6045c500504f95522ecc5fa8edd17f11ede8368e5d209e3b943db8f7aa7933fcc5cccfdd07c636c255bc6cb0c9d15a630e8568950b508c55b8a8506362e6255bc30d156d482e312812f2792482ab02d3d9021642fa777cecd1dde10ec6fc4bfb89062feab01c1352b0157ce2fa8426a9631acc354864e9da70334af94559a9621564769854f1da156f630986190a954a1636b95bc9c7b4a14b018e31088a38f2b01c44708923f9ab00cde71f412e1618e8b84abff04d42364c6d8da231b2afec5770c560e3aafdd5af1bad57e66fe82811d4d031606480c5079d57d6afa904eabef088c9d055f587b2374a50fd5c5143d30761798c1d041d57ce1e490acabe31a24ac855efa7e601fa055c36501560d8aaf6c1b10996144aaf5cebb03f23492af4c4e1236d579e36a8491259946fe2c186c5090e46fa9ecc63727b157962539450abc7165425683d0aa8717e42134775aa861dd2af0c5670c3d577e2fa8f95894e109a70ac28705320a7470a4e239c460a1414b8f949c4738f413f8e22abbb40242288fe2a3a7474c06e55db861a476aaecc155062a05daa34d4692199575e297853f0c3d575616d925eaba705a452e4a7b82da297652e8a8728c629ea986c4d9169d4696986827f0e5a1c7c8d253af8bf609ca601c6bf18053166273914a8d7314c42d84419846a44320c0c1c10132100435486b90b9a4ebc96640e381ea316414b85270831037606e818101c51c5e195812d0e2d57460cc83048f23144422987910f5d5736361815709ae30ca972c0bd25c94a5605e929507e95716ae695c4ab9f125489555cdab9e28f40e186d713a609244a781ad0482279c8a382eb1416570403b95ccab9f09244a789d3035a573c89e86c5048248f44f355cf89c2274aae6ca2b092a42eaae5d26307d55726239912aab8f19848a154658d7e5192ae2c24b147d570e29685390c3d46d68da914e8f9b1f3432c55c183b202ec2dd87db243a038212dc5ed05e6096aadfc2ed0c361932adec2eb2b7718b432751f7890e14527dfc5bb0d8a47dc9644e2f9f7e38baadcc5cd263d41e683c8ddaab6f514462655b5875e4a0aad9c14d250306d4940425d81f209728bed17d1db541e681383e520f156bead79022ab63163c1e853b3a766069a7e0cdab1f823eda75ac3e51d6956be1f29074ab5b0f9477546e78072432c37380b0ab57150c29a85b0ab53150429985b0ab4f03dc87f55a58b1e0882ad1d29f27424eaa9d8c33302664ec4ad0c62d0595554e0da81b912a93e9e00c95529c373e9c71184391c353e9e228843b1f4d567e2b29310ab3b012c05b50eda59243b4a4247978d2e1a54204845d09421e8c3cb559b85da4412accc3350b9e1aeaac4c1612b1155260219548ab2f0ea4ac5559582222cf2ac9c21b1bd556462b185b0ab0b0decac2558f85ce451aac6c1630cd60c12880c62b0926440298dc3b126360ee2ac5c56706c5545e35486a72a2d56260ae802aab0f18ac234558588d611a40d086b3080548ce919833cab0749a419e40238046152aac0c62b08d955fe36a92ccaafb0654a75544d8cbe1302909c16324253a7636784ed289a3a72331c6630cce152aabdc65f0d1955e60648402aaef02841e855758d660fdc2385573802a009c090540580225012ab8c461094e4e0c29f8420aadf08bc9d0556d84864e82ab5c04b013202daab4c6d50a35559e2c6858f097155962f186baaac700e43d543c58a0213f404885890789558636792ccaabf1b3c28d555d8da6179aaadc6d32ab318ac323540d803604821fcc3f92819555e1d58364aaab0a840445553802201faaa8c04918120482aa7c4fd09fe17ac2094c0b81d2302aaa6d38b0241552e02e8af6aa930264015554781d202daaa2c79d0ee90dc628084ff06e1550e3ce848aaa8313f427f80f5082954fe36c9116aa7b014c1b9425d8bde0972a9dc6710aae1682a76c0c329d954e6309861926bd54de199862d0d7548462d29210aa6b) (q (ReplayFast.packedGroup 6 0x5c0908d549ebf19847af50038d9e14827fdcfe308723fea7d2c6ad0d193d8e81c8dc107ba406274ed61322ce462a747c30d067d39ce0c886a50a41399e0da94849ca70d4c1ac901d08a24192722ce650872390271bc3591cb5378e0db938e9107090c413432986520cb44414dcb835606cc4004dbd810a34ba6a2c12f26d134fe0dd913e9a2347ac8f84d0184c20aa2202c0bd01761012617c35706b252ea588c31523052a1e12485d894eb06441834929910e009248fd4550f5d241e127881a91fb0b549ff48f9886240aa47ac5b9297923162158e42915b0c6cae6472f8bde1cba202c917080a224a443c8ad118a22b444388f5106a11dc41c48f588f211fc485488788e6221a1d9c35306aa4b641d948ad915a11cc97048ad915a24b448d84730a8a14cc2a0853b107612144868887a7e6221a456c91b0a8a14cc2a0853b115923ce18d92a924d24af2477c1b311d701ccae048c5918a248cb138838918b11d423c8842915b120c41d48a7815e4b0a443c35306aa0ece8b483b282eb06bc0ab81748cf3195436186789067067c35d449b86a60d6424d9629086e1134814449b86a60d5c1ac8e451caa399c737849b086620ca432c62d05911cbe07c82f304be1cbc0ef441b89fe13f420d4025804a0e441a4801f002e0212419c35706b2247c632929d097224a40c886a50a3e2192012c0251dca23140148017024e20cc4568ff105320a5c7394025918a15141a98357004a229c6178886804b0d2401280172a8d237e5888a86910f378c44388df2029229e82b88a7202a0f746de48c5918a09d4772922111d600a400b812091d70d6482e843b1cb9221e1eb888691bf0f7c6de48c586a6407a453c3d507c6372a443c3e51b950d261a983551b5e0d222a4c26105920b1c35695d086930d242a487f79a921fdc7b181ef1df11fde0fe81f71d1d0d26443834905d23f140fc8ee487870934489434986a60d2469a8ecd06a607f48194349a8ea22ac2a2802906921fdc1378ebd07864de23fbd475069222ac3fb947505c620d23fbceb11d7a504417585d8869351d41a488ab0fee229c13f81fd20051fdea3a83490fee07f40fc81ef1fae0aec7b148a78786229a3fbc5450052005c13787f7024a229e1ac8fa51c3a10ec48547f7915609fc14283c31c6d103e2649328878700a400b8126869351d4455854500520d2413793628693339c4628d1d0ac2229ca3a88ab26c651d41aa8359189a24341ab8d451aa634fc3fb854500520d2415d82711a020bc402a88df081e10241af87670dbe1b741e19196918b0d646a9947511561514014835504f234441378271189a0bc448688df0812242a453c0350082339a443c35306ae34d46a283d707b2357c10f8cb890bb06d4172948490670d4c1ac9187206e204e739843b20fd1fb6356868a8bb31fb42ec86e586aa0d5c5c145d9914e23f427d85d9120e1bd4443832d11de030c47588f918ca204c42e84c302a606c4479850f0f5a1b9446288f5025e20ca479c5d9120e204c0cc88f3114e23f41aa835908e611d48f748eb914e23bc47e86f5110e131c1df86590efe1df43d187ad10ba1f0c34a95ec914f1fb42ec89070052005c1aa835706b21b3cb2088f9114e23ac966848f11e62e0c419812111ea23bc729885c914f1764483964111f21fb41aa835707222e0c47788f3077e48ea3f6c6f504a21fb48e2481386ae0d64a2647ed90261fb447e81bb2376130c37a8887114e23e432c83bf0efe1df43d187ad0a261a543e1885c914f176448381bb09860d5c1ac92130cbe217447980af114e4b2a46ec47314e9229e46e85d9120e1bb4889914b114e186c7af47ed8bb2241c3f68e9d11dd46ee2ec890718ca23e43f691bb11de3a7447e51e18376037a8e2c7ed11dd46ee1ab87ed259e23ba879c1bb2147428c28945d98bb22172462c35506b23134462812d1065240e27181b10d8211d48dd92710a21176648185d9102623cc0148353002e4fcc475883302424fda2ecc35906ae19bc2ec95a90fda23bc879921311ba1bd444380c309d606b4057962c920719bc2ec95a906aa0d5c90e91fc8bb30d542ec91e123fa47148938902a3fb23f40d886c109d61bd4443835706b223bc28987ad0f5e1df488987bd0cb2493c47c921311ba57641ef8784a3c3176447e81b10d8213ac337802506a6005c1ab8359102602dc3f1851309ea1ebc909911328da23728e2c6f5110e0d541ab91c48bb31bd4443835506ae0d642ec831511ba484c87988ef0fda240c8e2d2651706204a879c8f909d61bd444383bf23fa43ca2ecc02506a6005c1ab85d9120643fc12680b68fdb0d541ab921c8bb31bd4443835506ae499440985d9170623ba2ecc6f5110e4994409859f0b761afc275835306ae0d6406191e111f2484c46e94650fde1fb43c187bf242e17649f988eb238a0e541cc88f5092240d237ac2430de948ee1a98357247623aab20c4ed18c958fe37887b30a2558f623e905aa97720fc909882e91bf0d5c1ac88df2426243a65ed4bb03fa32f2b1dc35506b204b409788d1189a24b2b1cc191220958de68186751a5558d61eb90508deb090437a563385da451a632c35706b23192b18c5b9245558be0398cb290cb219427484e31245219643284db10dd35564328d5510c158b68d4946d815e57629f2c49325c318ac9f246f5848a) (ReplayFast.packedGroup 6 0x190c722434986de221c1a484c303e60d548cf93b886df221c012824f0692091c1d984950932130c0f9884327721ebc889836e86ab221c012824f048e0ecc040835306aa498482c43b3892e09d40f985d50a8a00a429980172c82049441a890b122a187cad481150b3e39f2123c24f110e009413a8029002e0d641238495121a243c4858125106a04542048e5a848f093c13a8029002e091c4968933124604944218115081238da123c24f110e009413a80810a8a00a4299854106a614ec00b835506b2125c09283b500d6091c41c883b107e102471b8fc30c86394a1abc1e924e90d2612783570691093e443802503e602041aa8359189a124c84388c71216244441a812d0d8a093a1abc35906ae3194909854504ea14cc30f80170052049c138860c8693221c01282750a8a00a429985410a76005c1d98495024a0d24496891b107624ac26281151cbd0d2600b802904ea221c0128125092a0d4c1aa8349124620e49308246869307cc040888707861024499883f0d8a0d221e1c35306b2407482f844d1cb50ece1ac890d121e242c20484cd20bd0dbe41c8c2f104606c462c4349825e093e08a8de2848f07cc3628081110e416c92b81152c4107ce1a483c303e60204443836f0a924f9412386f50bb20ecc127880d102e20143fe813103b24ff21d9c907092a0eca123d3e506aa20ac893824727e61b94468889303b211c2372c081110e06f4873875d0e061d2437288cb23e620b2372c0810a8a14cc2a0853b0dca20ec9ff88268dcb0204443925e8a930dbc1a483c303e6152441786e488e30204443835506b2245c8d687370e061d24963892d0c5611c4421812b036a053a372c08106aa231c40a9127048e242444480c30b82076411687370e6a1d243ac92c70f4e243484389108a9317642a4824f102915262ec86f5003e14ec0f48353002e0d54127880d010620140ec8cfb1a0a0e5467c436f8a92244c1a4881d03e623541e18081110e211409688530bb2215c0da8939029e421c37286ff125e24643ca836e90a70d24124881c8a930d2440e81f311aa0f0c040888727ca4fcc49788451272189409890590dfe1c0c3a3875d0a920ae21a4c0d722d20d222a4c1d9112e1e9c37a434990a6035c00f81f3002e020c1a48549118d0d2600b801f01ae020c1e181f30a7607a4040887f12260d2467a81d9048a22221a4c887002e007c06b80830692190c00b801f01ae020c014835306b2242c0908cd490ff005c00f80d70106152243bc081110e21ca1e1c06b10a60f0a435c4d9064d0f0e43383c300d61522433c86b10fe20d2424c6d30c8d07ce0f9801705d20bac2ec835506b231340408887003e212404283490c86219c0da8883125e22e4489812f00f2053c43b94d09107005c00f808506a60d544418d2f1155220e12685d9036a0204443835306aa220c3ae870310d6053c0a6812f121a337c14e8d40910717640da80810672504c03c887786a60d5466f82991a81219e00b801f109202141a983551a5e20d2424c84906a60d5443383b490e71b249264867849a45a2424c1f305d61764174835506b231344438845125e22e409780250102221c24a8925127204549de90e683e70d541ac8c4d010224a40f98867108a24bc0978849092a249449c86c922f221ca424c8450102007c1a9801706aa244c04280791092345a433c24d22d220ac43b886700f221fe03b87fc90ef20d4433886b80f201cc40a48678102346a42bc081272d212668c83951a4107ce0f985d881030d540408391002e007c04283531a5d20de1c8882f803e0d4c00b83551b791f362dd87cd290515261a983551a5d02062a48081106a20ae1a9835522d20ed22a4c0810a9220b416c8a868a9302042a493f310691526543862d01020b4444386e5108620dc16f82471056463419485491072212442b882e906f02044438843106e211436481bd0b724eec3d687b30e6a1efc2ef81f5235a220a42bc30f22dd06fe36b81bf2209214e1a983550769144676c84970c99020604082490a2102068b4888701020d22194c6cb28f1020616880810652144617285d886530cdc0f9c6d70dea14420d4c1932209020617286f503520ca40408493110e372c16e88c111962034464887f10ae13fc097807301760554089928c8103214c8c6801f002e02040f9485385ca1bd2427c6af0d1920062f5843925ed06a617281a88a2344140c9918d093506a616886f50bb21b5c0d4910503260b748c688c9093718b416642b38d8214420d4c2d120ae176436b86f506b20d5c9098029003e0d4c29d801702420acc8a39105203e13cc0c981a90226391c83d962503d607d470641a9910e00a400b812120ae0d641ab92130bb2451c279849b0dae44140df81a90dea21dc427886b10de355440093cf09261ec43d688670f321cd4204812f08ba1a7c31287db10ae075c2a442b385a2415c2ec835906ae484c1aa82b3189a0b8c45e8853116222bc481914711690ace2a282d120ae14cc30f8029002e048437a801f06a614ec1ac826f03d6384c44e82d70566214c70d81131c2d22762a2802905a2415c299861f002e04841a9835911b2215c44e8607063a3ffa82bc5d90dae1bd4443854500521984882819103260c1c182821d004a463434586390c364d1280fd01f098a1374435501f90de13444994d558052))))) (q (q (q (ReplayFast.packedGroup 6 0x216c42888690d860b6419d87610eb61ddc3de884306aa19ec8f2860507ae0ab48d38f349087133c431483781c620dc27484d7123920de0e78f3b01c613da3a2c2490e891fee0e981cf03a20c0c18086ad27811d1608f81d3039e1d1441b824b0ff6207c49e81bb0d8a48f4964884700e611f4ae0893127b2235a3fdc7f504961fec417881d116e0c7443847fb8e8a20dc3fa884309be047c2dd87fb036e586a421c11f0d82073c0dd923d229e1f842618841014e58dc9214841823e02ec2dd81d10442166c2ee87d50de649bc41047fd8b36029c11047458ffa207c29a854303a20054125893d0b62088405387f50ee21d1403988468e8b249c08f80bb0a8e074c01381cf002a0374375873521f6235c9ec958f20961d140928cd48ffb200c125811f103a210405d87fd105222dc0d985bb0d7e46acae788a88ffb074c01380150ff92106403831d0ffd20fe29a854303a216c441cd4470441208e0e981d1104520de49d8837107220ee40e88b290730c744364837903200740e78015107220dc03f8cf6906f206441c801d002a20dc03f8cda907301cc4204837823e007400a81d903da07bc467807f05d6345241ad4e11e6120be0e78d2a903b074c176881c905b0ba40e981cf10c920ae6cf94811b1d047e08f82431049209e0e981cf1e463a840f88fa0904b00740e7801500fe49d240dcea11d5e09ec6fa481590da0c3447248139022203c18687fe901b06e4a424805997a32bc65647fd8e8a04946f747f5803a005403f47f1837223d2164c2e52a290a260f88db4823f212c08f88850fe2226418d8289003a073c00a824d05911fc614481d10cf316b4110824d288d150632b923685130a24425429fa0123afc1438f9085130a244028881053e047c44288950d8e074c0d78679061a0ab4155810f05a2150233cc879101a0a244028881023e221443c8317035e225436386790a830cf43b08711230a130c144829f023e22143b284d51122223c367957a85130a7c08f88851132212c18d87f110f215043b087590e221d343fe888f01c6220491f87f5021e0a2440947fd823e22140ab84d711e620923f8c899023e2214425831b035e0a7c0e987f1274a1d8438882ad021e1fd444080e3111e135c0ba47f5823e221427591848fe30a7c0e982d1055519e608f888505c2209214fc11f110a0a7c44c86790636212a33cc84b053e2264302811f110a1fd444787f10cf11fd608f8885112a0a7c44c86050d8e038c44086570ffa34423f8c7f10ec647c23a2c5470a6a187a33cc4d70cf1150608f8885257a209214fc84b112a150414f811f110a074c0e8917b0e8a1fd411086890d061d9429088908ecb13849164745823e09422a0c11f110a074c0e8917b0a82220214fc11f110a074c0e881912a4a220440a8891053e15061858540853f0a7c2a0c61b10f10a7e42581d303a20644a928881104a181408f888503a6073c170882b0eca1d7438187450a820a7c44693d910f9205608f81c104a1047e124811f100700740e78015059301fc69542c785d6074c0e782c9058e1a9c0d4411f904a206c08f82eb10f9047e08f8881104e21e400e8015049201fc401807303a6073c12a881519e607c4689482b8226222a413c2ed1035208e68682f31a25206e0e9881b10f22076ab982a89037047c44083111095205e0d98073028d205640181d3003a0054412807f00e63362406c1111049067e0d591c11621047e0e981d1023e0c040c883030d4a566a08fc1d303a2212c2a3853510f245ec18088990322066c0cf831d023e203430f881383a6388c761480d865e005485c48099e823b0c0f78d2c823f212c43c831d03a6009c00a8825023e044470a8df081c7058c071480583a607448bd47fd89d2222a3fac6c7014e090c4258881061a055461984e711151d3e7e2874f085a10c4713474f9f9e38ac2238fb88deb06dc24185148dcb2124326862d05dd17660d5923f09c61d3c94887b502860aca2aec6ad0d4e58e4182454988c2329a2a2c0170da646222a0c47d1a8914ee31c863f0d7514ce04c920688e3113421d8fd0880b1acc3548646878718a42be43b3a30e1fd446e881286ab1b0c8f5833a86a736bc1aa8353072634f21b7c1f71d190d6614392f686ab34c41a9c39b0742403a1a4c445085e40aa184c4d109d213745ff4247862a2c820f9cdb11fe605ac719414b836206bc0d689a681c7074c0e8866b0611020e0d781ad1021020626084bb0cbe13e2014c02906320c5c555402996820c6c532402582d2038a00fc6c72391005e00f8017004a221c0f98081106e2444843890d106a242c09781b5290a1d74381814b0226218200fca870bb2005c012801f05da451c43388432c76091a00fc025005220dc4554017804a020400f8017069221dc37a85d9010646341a982ed29350d4e43b86f50692009401481f3110e22ac404887b0b063efa1a4c877150d0096012834910ee1762012c3490bb2221c012849503e60204421963b124606d4a42875d0e064da4089886e86930924415424f8aba0d7a123c1f30102221c12393d11035091e0f98081110e06cc0a787050e061bc43d880e127761012014c837110e009413a8029002e093c092836f048e0d4c48d424786de005c4438025049e091c1d9802904ea049424a812f0692248c1a9c11501020d4c1ac8e5b1c52) (ReplayFast.packedGroup 6 0x19bc00e81cf002a087c0ec8f1d1d0a3cfc12c825704aa03049a78cf68183156c08f81d9038e07f401990cb0e3e1c8c36e871d0f8e030402985bf0c46168487d873d0ae105de08f81cf03b2366205fc007023e074405382210b3616b449b80af0b762064124920111f5007e0e8811f058e007c47d886d017e206412689370b761b1c0bb80a70442166c900417783a60744003917b11ca52342738920817f007c16388fb10da074c0e8800722f623940ef811f039e035c05794471b32088411385ad126e05dcaed401f858e02fc0e981d1000e45ec0be86c9030e007c06b9447240a48b411080af07ce16b4115417d91b6055442d401f82fa077c08f81d3039e08940aa82f510b61ffc74f8f1d049a089c43881ed03e2007a112c1d303a2001c8bd8678817f073c08f81df017e089479b467990b21d9446d422b837a19e408f418f89c2216a05fc2c7000e047c11181d1017e0a2412840bf89f60b1c0e981cf023e0cb412680bf0b3608ac0de91d10ec2063c095862d059d19e643885bb297908ae08f885b120206c411540bf839e074405f44a5862220ea0efc1df049212922dec81d0b132154188889a894b00740e781d1002a3a6478981ef00fe342a0efc11f0446073c0e881df10b623ec0d8833b04a224042dd84e10b1246da1aac1d10512001a0efc1df03a60744003917b06aa0c3443681bd0d92129412685ad10260884053811f0176073c0e880df1d323c4c37881ed0ebe0d02252c1df06aa0c341858851023e088c0e781d104a221c425285898b36088407485259e26342c0f78e98894b047c2dd886d037a1f5c16c882d10a90d560e88e97039e3c340f88f728677074433c8006851316b441c422b8b7657a20efc1d303a2001c8bd88e503a60744003917b10b2077c08f822304a2074c0e8800722f6047c40786cd0b5a0884053822b222e23820efc1d303a2001c8bd88db023e093447385bb0362138489e925d064e1eb40fa927a83ab076408f41778ebe1efc3b086f3023e0744a4187fd2481038e0e78f370512362a003c00701c61d1447440e3900609340e781d1107e56ac05fc221010703a469540078e8a047c0e981d101c60c0c18087fb0ca61a940a981910106241446b893510ea0b640d781d9000e02fc0ea84a2817f1e943d487490ec64b1c8739485126224ec49e84910a45001e08f80830ff6235c0ec8745120a0b640e981d1060221d40a98535039e001c11080a702ee0c5c45d80bf03be0f5c74391a7262e0ab20efc0bf03a607441788535039e077c38b8605055a469c1eb8f0e83bf156c08f8223039e077c2c4872d0e3e1f142d090cb0baa00cc12880e919fd075626184cb0a4224ea0bbc1af039e0ce479f87610e220f6c0bb400781061fec46b8875023e07640e7821f000e0cec6cc400781061fec46b81d110ea087c08f81d9039e001c19d8d92800f020c3a2890503a621d418b88bb0ff6235c10f811f03b20b640e785890122001c0ea833b1b2a365c6d38c45054e35ba19dc5350a8616c412680af103d07560e78d851d063a540b482a71bd9001e17881df0e5a1c7c398874301061d144828875062e1fec46b821f023e076407181cf000e36140b784f70eed001e0e981cf0f56001c01c8d9481071fec3a2811f06760d540ec808310b60b640ea84a5043e1d1442d831910a2038c41b84f703a6073c0e88f251e2e3a4479980bf0b0e02443388c451ed60a9c70644a58632047c07181d9043e1c4c07182f10a8e074c01381cf03a23d447448f111e42156c2c3867b084e3d3a0eac74503a60744180833b0ff60d54041885b05b2047c07181d902a60c0c32982f104421c4c42d831910a2074c0e781d103aa36146ca8d931b3a20c46cb858901221cc43968c450e861c7c6b782a71b4e001c3d541d590b60c6408f886903a6073c0e881d5102200e43ad8f111e42023c6df85250b7a30dc37384a50fb61cf43d4475b839e07440ef875b07b23c3a41bc84310d120460e781d11cfe077c74441d58eb61cb438f81cf102230e40ea8f469023073c74483d91d0d1d6e00a836a8107047c3a281d106761fec1aa81d901c60bc40e7831b063a020c3ad82210e2620dc4088d84906f0c740e981cf03a220dc6ca8d931b3a20c42c480910e5a311438f8d6f18724c046cd48378636204629a85430b6202bc12688109063073c0e88d9303be36723bbc1cf1d22368c0ea8f688eb7087c05fc0e305e2074c29a81cf03a23a4c7938f190e263d442c4809103be31143968e110e3e469c61c8f488107038c3a2831b11ee135c18e87fb03a20d542cd867104421c5c05f8083049a167c480471781c60bc42a381d3004e073c0e88e7f1e163c6c2ad93171e1e010461b84271e2902fe0e8859b0442038c0e780bf1d2a4c5c743871307ae3a22389c0170a8e14d42a1853d004502fe00b858703a2166c11080a701c60bc42a381d30a6a150c0e7853d0ab602fc79493171e3e30e438f872d03be008c79040bf81c61d1447b84fd03a6074418081530606194c178811f0cf612843d4871302e6311405f8717106119ee2f78003186d0d56461831b10a90cee3a2811f06aa076419d435583a6074418186530ff6038c46188cd06aa215219dc1cf0ff61d1419d827505aa0bbc7954355835e135cae687fd246d0cee3a280e303a6074418186530602073c0a98535106e)) (q (ReplayFast.packedGroup 6 0x112c721489d886610d4726489b9cd239da44cc6610d19225e04f81a6912b18b49ea4893835e0b840bc4891817a16e48d5488f853a539211ec23d2859201e31584930c9d16fe31b813b1dc2581401585bf02be069a281c503100d1d162818744904f140c413453b8a0614ea446c5032a55222e28196088967140c25948898a06550a443c5032c31221628193b29107140c9d748818a06566243fc50324f121f628193b090f7140ca45462f8a0618ba43cc50326d917e628185f88be3140c2f848778a0653fa43ac5032a6d21c628190b88ca3140c32845fb8a0617ea084c503021121be281913490db140c8af48698a0640ea2b8c5030ae1219e28190e290c7140c85946bb8a061aea0d3c503034d21860d7830d2b06461242fca2508ea288242dc043269d216636a84912ab1215e2418b4490ab05a4373425f8bde097a429c22f044121465ea884b88ea120c5164847979e2f2c23e8a2a908b27fc23a89fa908717ac99c4505933a25744d845038a0a140a41fc431073220fa420c94505a6252241fc45710764cbc983467b85e619ea41dc45721b920b64168a9e907326dc26d89c08a1304bc6f145058a0a322c1ea8c7f0a12141464583dd250e30b2282d10b0a0914262828c9f07b6322a282c5050a124474978883919060f9c614483987c20f8c618483786ca0d8c007852d071520ce26f8326906313b48e14289981a0a22417c05118f207c4620482da86a2a222aecd8713960c3c4e641a985ce1574a0482cb0d4a06a2414c6d703525682413c5e52ac9209630e86150949208e9d0929e904337ac139481f89be134c5a4481d8c56192a40cce6f212a391a2efc6c50bbd205605d80089027167c3eb411b89ae046a408c1ad09d651b2407c4e1114d202e26f922c900f01949be4401a25210044038b830d520eb49664807819244a420095b907fd200e05791028fff058c33593f08ff7137c89e47f981a200aa3fac189029d1f1e26183268f8b17d43d5d3ad22b1046e0ab919902f64e9a004c1bb22890006000800902351ea632f868a8f4b51a4a9893aa8eef1acc35486488eb7137cb0d47458ae653f200bc0172b791d0e00b94568e7b005caa44663802e198a398c0172b111c8e00b950c8e3b005c8c94717802e5472389c017243119e600b95388c47005c90845c3802e4d7a2dfc01725ad16f600b8dc28b43005c9074589802e170a2b8c0172261152e00b90928a8f005c888453d802e427a015c0170055129600b854a86b3120c9c64355825e1b24b1e43498bfa12a4214433b807a17b41ac42f58d9a49fa163c1b529a50a260288c5503ea30f212dc62b0926328a0cec19d106509663618e9c817f120c05f425788820d2212ac33711bd08ae0db91f6844f0a0c12d4225836e46fa103c1bd21d908160dc953483bf1b24a2c41d58dae566a0c7c1bd2aa505de3139506824f1b24a7340e38b923b4a065c0170446047c06540c1862a2b4a05fc1ab27d5020ea4c9578804f139c9fa40238616518a00fc0c92159001e0e78007003e209405f8d2a800f074c0e8800722f6008c42c801f0106009c428830b1bde216c124914701821a2441c40c190a20c2c42d86430db5020e00f808303a60744003917b0046216412688710182208407193f310bd038e2c180791045030600f80bf803a00549f980848107047c111808306aa0942041c0230ffe074c0e8800722f6216400f811f039e563c3fa885501822082011c1d303a2001c8bd80bf0046203c07187f5010620ba071c11f0046038c0c74027804e005409340e380460d52041c311103a201a011c249000e074c0e8917b0046020c0bb861b1b49020e0e780828047007c00380e309da008a071c1c12006001a011c017003e07441108249000e1b3c0e9917b0a8e14d42a1853d0046038c0bb91c3000e1a246d240e3839e00540718f3706d63fd40f8917c817f02fc06b8802838f1b3c92340bf81ae0744003828901ae02fc08f818f844609420bbc17711b60c5c44f4177861a0c4445140bf823e02ec00f914705a220741258177062222dc163858921f61cdc3a4811f03b2035c00e801500fe20a405f82f3286d05de00381d303a245ec40e8177058e22fa0bbc00703a607448bd889f023e009c0e7801503b2238c09381171bda09fc70140c183b201cc05f82f319e502fe08f81cf03a207640398cf0803f074c0e8800722f6007c05f80c111ca129443640c182ee02fc19d801f03a60744003917b11ce21c418880c082ef05dc05f824903a220e20bbc177017e092408f85bb0b3646dc10f86c509c221043ff40bf817e23ec19d890103a205dc0c78221039e511c0749274831f047c2dd859b031e46da05fc1d303a2001c8bd801f102a02fc0e384e105b20c9a0e3c1d303a2001c8bd801f017e077c42c82f3023e074c0e781d91e4502fe05f801f03be074c0e8800722f6071c46d82f3104d071e00f81d303a2001c8bd82c70b7a22fa05fc1d1000e007c0e9917b017e216442a830b105a214205fc1d1000e007c0e9917b061a0c5c45f882d113d007e00f80bf038e21540ea8765118507560e981d1000e45ec45f885502aa0924125880b11a61b146db41c7839e075479b417da3a2446c1164177837a06ec0d8885b04921ffa060c81d116d02fe00f88cf03be047c0e981d1000e45ec472820510da02fc0bb82070ff2) (ReplayFast.packedGroup 6 0x395e76f8f9d050a395a3b4c76906bd215614b88548a1311f42844359836e0d62700c65b1c01394e0d58e529b5f13846d74e77836243ba736c5f726b12266368889890631b3c418482985d620a2670c041258917fe2ff8ce09cd3129c29783d1004214c4213486d83ae21b272cc2e52a412b5e18e8ad69ca704bc86c4e4ba80e4a7a012c03d0049391e31b8ee09c8b16ac00386230b1215f2721cf431eb63d147034e379b5e139455a4e2ba57e36bc553426982b609a214ac29525bd389e7fc8fdd08a238ca6eec059195d372e6e58ddd06320c6c5354e2385320a0c752484b9c2a28941718b1c890312044254e1585be0b944ff43e987d244542894e0da0a237541ec9020926b10dc49a902e9bbb2c7418e8a909b972ad45e28317169d370e5da831d151536f630093ad21a91c4e9f787129b6f3f2c7db83e11f8d36d697f82d305c22822134c00704d20c1a6d9c107034d364e172855d05ca364c50c4a83950636cc58e8311170136ce9b0831716192a0e5489361150536be27384eb17ed369e13183009b4706bc6d14da5963a27fc5a78b0d036a0c3c6d14a49949227626d1c6c32465292652489ff253628f26cec6910f5213c2134c21704d20c12580c4b109e9091e1238b00970b008c5c24d9b861a2e2a6ccc4870902287a499d1711266460444d4d9794c22c4c18d8b2e9b2b04244444d93861a249248fc6c1123e144a6c5c4df09b22ed26c3cd4b20420e8c8374d858b121aea6c1c71715a619f435d40a181420f326c0c063221935de2fa82ac9ae719c46a84d6da7420ed26afd3a1292d355632f86ba9a8b0b944394d4185fa21e2696d477093534867fb8db107ca3f7268fd5eb197134166828eab1d0a07d47604d059a0a07ec0f68f3c9a3b114421e8fde8b7f0ccc2df48cd8be23092442c199119a22141564d199d623f5c0fe8d1c9a2f0114aa64d15a5d20eb42be4d1383ae0794436c05110d9344625684ee9047208c9ec4d0d838203ba682cf2b03e23eca25dc731097533fe75f8d2903fa401a67dd0011b660f747f640a58332029429e4cf7833205842ff82ce99eb028446d4cf3855a33c621283b2993f18ec64f4ce185fa041c1394cbd96162c349678b049973345475581fd1f6532c6183815b11860c0a0b0c16102be19b2657c3330a7a00ac0d38107059d32b61d683c299571cc4abb4bf38042314a5d6cd1f1fb207f47594a41a4a23b745f9440f975a2ec450f8bb5081e2eba51dca3b147a13245204c9f91162092649c8630241236e43788da991707648d64c83a90e48da63fc019071d31e61f18c928c5f18bca9684a498d300fc6b64633808e555a1c0c633070131967968ead03e23ef262cc1f503f63a1a62ad17d1b1d3116a618fc6858f04bc1634c418662069a61bc4c5156130c63538c6882fb030c0be4c2f90c64f9a616d4b719c130a61539096826f0ccc25286310bf604da606c5ed1dd92f5604f802a91a70bec48245038a06234c0d34b8389e21ea427c4b499df207fc67349258aba277246ec5f10bf60ab214ac8dd052a0a4c7324919924a24625a2d02723da3902433c631059d192e35986a90c95199619886bb10ce1992569c7170c8d2a3e2718a8e83d74654324862d03d5241e00c8906950f17e48254a21a7ae508c51f48958dae22524fdc06303c514ae295826e938318c435d497992f20ed24dbcd5f206a0e8c84449798776124ca19495d8c5a0ba4194493d8d9621d249dc86d03d124e616186ba926f2ebc2638bb0926b113444d4933913611448b849318b1a199633284a4925f25f44a182db12f124b676c849690bf217c50f8bad08fa2ec2495c963134226e476e89bc87030e042be485f90be120c23c8bb69253131426d8bc0907320e426284c91379249e0db8948924b35cc65581431971248e33193fa924310ec2288ddc923b0424825491b9aea360c21c8d7a923335cc65849179c96396248acd751b020f5c6bb46358e8a0e2a318c6350c62129225fc731097d244e44080169223165435d490fa1521932486c163034d242e31d86410d7524266738ef907463b32483c0210279241631e86450d75240604d80d491f73f747fa83951fd123de369882511eb1c5c32448f38afa151a474d0b721fd239e47186ad0651239633088e291af235c7ee48e38c362386365868a91bf1ab435286488ca3194487084ee91bb0a546fa48db827a069a134c2690949236684e83b4918f231c7fc48d79fe60f547f548d58be21292469c46507111286651864d0ac61c5a22dc0eb01ca069a22cc7b10f5a1e643d0845908b61a6c0c284a091a3159cb0348cf919e23444a18117127d2346089811512b5233e4a789830222258a25ec73109792336081813c852b0a4414a8eec9197551424448c985f20882463c29d1c65230e2fd826e896f2b6c5d494bf16bd0f4e25b859507a512d625a819c85ff0bfc10c48c18cbe059222bc45701ea17ac998883a84f3230414882791c31230671482851f0922fe773816b1b1d22f672e8ee5050a3e7a45dc15f1173056c0154781a7d24112099c7810fc10436099810c916f121c43948b59bd65142459c07303660b9490d880c9163061405f41a984c206a2457c381076115261d4854891571b3c276851e9153032c11f406380c6017c0d348a38216180462e489f8ac24d5244ec235034d226e44d889d1cda))) (q (q (ReplayFast.packedGroup 6 0x29941868b1683a718f4322888b000e166c16885b10c5e14c48fc891d03a60bbc0448f85113600841aa86af283a0ffc628827104250d5644580070b360b4435d8cf702c20d520e9c00705d2089c0e9802b02420ffca2082ad0ba6220a2b4c473000e166c12682d1098613e475984f1110e0bbc0448deb0e6216cc0d382bd0c1a3cac7138b0f0dc22a0a1aac60d060222ba109c60d115d074e00382e9044e33d4015402d80ba0d5403f8043005a19040e986330ad2088410982110466242c2f8866d0cfe1fa2336c66d21fe12b43f445698c820944110911711d10d5612193a10ad2039c07682ef00fa03a40e9863300ba0d522b4c0e9005a18540e986330ad2001c11085931f9d0f264be89891e8a4d02016c3ad005a3c4c1e4805d00fe010c0e984051d2e0bbc49e8633119b13e43f4475183e23d221e4c243274203b401682ef00ba01f407380e903a618cc1aac00704423ef4657402d83a60174174835522ea0eb463a805d00fe010c01682511c3e09d43198221055a08449898273076617a483c92f71e610d5607680e701d218cc0e9807d00ba001c1108fbf044f218c08182ac83a70eb4113835505de074c32087c10ac6001c1e3824d0c821f04ac843c79dba15cc6c141d3875a0d54177862d266a191c202822727e601f407680e7049a001c2cd863300ba0b4412193a103a632bc0108f890c5e1d4400f83c9078e32ac98881a70a620af421481250c1a0ecc457cb17160e2d0459e8a6504aa195c2718da286ab089c1268007115e001c1d6840506aa1cbe2d38ed886ab089c1d6807d05d203b4073800700ba0d544319405005515ae0db92c122790d5674b824d000e0ab4081802b299e1ae41394227875a18cc02e806b1f4e387c03f9175008608742b5872f04a20bbc00383551e26089a1aac64117f5089e31682b105a2101474b93350c5e233430682230722089c1bd90af26220d542988eb0844f314c62a8b61145e3dc42aa8fc70e3e1cfc113922111bb11142238e64844f409c7cb82271ee9233615d823f0336449418394488e5f15ac1d686d30bc616b446686e48ad7087402e807f008600b48ba8e1f1f4e001c1d6863305d242742b582510e5e22be30d87698c5e3a12397c2ad080a3a5c11f819b03424abc98982732b0214e4892456b85d2427413a821d000e1b4c2f185a50b5622bc46e8ad3094a39b40d2856b06fa0f343b48e09287257d43974e099c1252e2397cf99205240543978f768ed317541c8876929713826223842d1c1253346fb4c9f888e10b471a4bed97ee44845f648af8da622bc64f955a9faf36447604fd18d8a1afc5fb4fcf894a0df44744f719c7a48847b88fe69f8f3a948654fbf80563ef605190fe9f6748846c783e31dcd3e76341867d138133de15e8103057e069c015888b19ee1aea5eac2bd02062f540d34dc987c637222e4c3ff2af217249ad4f958b2a4d6a7c9c53110413e4639884c0995f18b46574f858c7a32bc177435596722cf458b835513f13dce2c982189ed70a5c61c4db384e24fe443c493589ee1f4a081c1031b65119e2338463076124ce33186ba913724cc44d844f12693da633e886d0a953d4636a95ba9e9f0bbc36a8f4d8c5a191a71fc47d15cd245e1f28da0922b245448b83df07ca38fa5fdc3350ac61f0478f8f2494a32fec5284f459312250c23e8984968f2d34500847d168d3d060ee83c28b2316441e54d959b2a571279fd3830a7e3e525e5cbcb14562f3c1aa8b9a9b2b2cf457e93c3167d12d625a8d949e7b50c42fb8c41820e040c620826c9e6b16441e84a0785c60b7c16a8a069e67158c2d8854b0aea360a798cec92b5a363a785c6cb0c9139fe9ce8f0b1cfd3cb65158b2502222a626aad1f90a5a14e4436867f0c3d24463688d548b231644488414d82220532795cb3d26822c5a2cac5910b2a2412211c4a708450f766dc83dd20253ca614182991d4128be5179022858f2f4c5cd8bcb164a28ac18c82c69e4f42f498f85cd003d3c96aeb95909e47016ca748f2190ea24ea78fc1770b7a360a78ec0070ae116fe30c857083a716fc0e993d890af11e442b4f1ba5ee409a78ccdf51dda3d147644f178cc2086278ac703102d164e2cb859312153c4e9e586d50c9a3a5c43a82ee9e230b7c1718a1e8f830ccc316888a8c5f14b43e045e18bc218ba787c5af11e93a960208ea49e1b195c6d14f0ba73a4ddc226908e9df31a7491b4ee18d9623d24e0c33313813b7e7f98dd502d2397a76ec1770e853b662d78d82879b50541e783cd0cce242a769c3cf079a14fc4104ec3874e3e0a70dcf431b3e0f647a6425d9c3630e438f873f04ba396c44790649d670e9c4434eb1a0960eca755d3a107612096a0a95e30d75068e17c81a304e5192e412864a97f72feca128a4697f711e45fd4c69807631a2752c039007a35d274fc3a70afa15c274ed18f11c53a5e35686a50c8d3a46748933a9d2703dcac6933a826b11bc23481352bbd3a46ac692fc96f30c6c5bc4d838d96360a746c1d102164c4c10a802a9d1329fc555830f15153a1e5538aa308fa274a742c641193d3a0e2e184029cff41042279038818306ac08984e901811ae629f86b89c3f004c8b14d919b220a5c13f8e1e9b233e4c1428e3a8ed348843b48d909cfb0aec72bc5fb1c89364672b83d91b21395e80c8edf1cae48823b4c5530ed1) (ReplayFast.packedGroup 6 0x171c177824d0c5e4dc498f8405003e391c6f595b08b8f55fcb0682e9055a171c37286cb231e1a32372c24d0c5e4dc4202801f2b623e4c98845c79d6613e2232c02d00b2021c9cd864508ca01748e184911e4e0e34af1874488cb11941778473005a016402e8085008a021c12193a10c6603b407380e927160b4424b813b27b211840d387cd298a0f7426186e51152171a372c3dd09861b942e3c5c71e551f363228d4112090c4e5c08313178919b66f584f288cb00b402c960d0c8a222c04380ed01ce4e2c174846523861244793935b11b51196016805900ba021402282ad05d21914043863301da039c074849708ca069c2ff8635120a0fdc1d384b589f20f7202cc02d29aa0162163d2e729f22cba02cc02d271601641749289005a0b1c02c929f05d218b410e84b51bd64cd4043957f05a201ac3c08bcb19e238f430692e7165d12d601682c700b24a7c04380ed01ce21ec1d980872afe0b44035878117950b1e02c82e90c5a166c0168087048603b407380e927360b4432284b50cda470c43f82c70cde20c444395b110f616cca2987cd11f641249e282990abe3f1c1a494d88f9b021c074824d0b8e2e6c5e894870fad1b964638c548d6f2ca45898abb165a1f3459142c7805a021c073824300b2191433682e901da470c43f84b50f8211cc10e824d27160b4427b8deb0b6218bc29891f904e2412c30682c711f64f1412a8349162d0b1e03582c725c6403208dcb29165e2c4c5938a610812046a336c02d010e039c076824300b20ba43228497096b18b409d8c4d034e36f425a9453059d119e410945080b300b404382ef043a4e6c9e380592afe3a5c233862b2b0e4284a82804503320ab4183931288cf1e04177802d05a201ac5e58d1719e50166016808704864ba4177821d01d24e2c9cd93c70c8a18f444580590922119c29885af1a2e0ab427c88210b2b56c41ee405985de08740168087048603b4073938b2736236c02c8d170559119e1268e9f0b61016612685ff120a3b0c298941d104256c41ff402d80b200b432183b10ace4c6a12ecf8d050a38ca0e9cee3087637d202cc1d308ce097402c86d30dca0ebc1e4c3c90967010c7d380b687933e9c65590fe8693384c336884880b3119c02c84951e250166259802d03a6094412e846705de1b8431693470792011c1a4933500fe086c108822f00b210942ca885f04aa535a2cac6b71dc90f2601681d304a24ae47d3859503a609741e444b383a600b412892b91f4e16540e9825d075e0f267d3946121fd0976016846705de1b8431681d31c3e3e9c12e86d30dca178c23983af092a4d1c1e484b31116209c2f1859b05a208742d68e7d07a2578c3068deb113622ba1e4c21f0bc60ff49a382ef0c5a209c32986d30b360b4403585ad1cfa18341ee84c30ca20f246d2934116422c54360933e918f0a64a2e48a9918e3aea011c02304aa2df212ec1d3043a094401683490762125412e43499c3e2ab212ec02d03a6094495c8fa718a6119c177802d076219140e9934708e6087c3708e1f07220f7462a87e30986094415882d100b60aec11b8f210c1a0d24795825d168915a602192f31151119e2b481d31f4e001c01684930c56561c8509505008e119a5c9cb931d1132ae2f3911728293146a5594a487bb38346e483dc97ab375c82983df20e91ade35b8bd503e2422c83e90891bc232047384bd59ece3d747b28e0b19023682499c517126613da424d4cb1c2515a62b4849517aa001c4248c750c47189c314862297ab074c174856904a21254a7581910daa387c9e58e97255e220c5ea4c0d98a621a22b4c1d30ad22f568b282ac90d331543f1ca2f03e2386a2cac3cf0a5e165498d456985d2074c70f85691d3a16b417485690d96074c70f918f10d21a3474e82a11f4e001c0168251043a169c2d792b91da61c5c44388810b7a46842f4821f0722536c62a8ea504ea171c9108f1a8b8f315470981f1145d15a65ea802d0b8e0ebc2b48c748b8f2f54212802d076218f40e982e909f21b4c12292e90fc6171c72b91168fc70ba412292e90542226c36982751f4e0e4460685e7282a51843f14c0d843e2fee7d994b897ab074c12882e91c3e2f5402383af080a01fc065877100b614c411f821104e52f5601681d309f20ba412892b90542109413a8fa707222f54a3087e897ab226c629821f0c5e31547d98f6322c207c47a14b6185d23a72556c047075e01fc065840500b608fa53dd06f1eaa07c477348e98d5e08fa46bc62b074e1b2c39186ba910b009c55346e189264a7a27acaad08f22762113c4932a09074e03e807b01da039c00386e1044e0bbc3168bd509ea069c29e80a3044e0bbc03e800701da039c03d86e10c5a2f540e984f583320b3c11790db23f1074e03d86e101ce03b403e8007044e0bbc5ea887f0c5a4fcc0e980e9034e0b0487f83af266a3a5c182920d09ea0d54a6b95d314f63752438cc0d1d41089e07680e70dc201f403d802d000e089c015809f034e0ba444284932b0e3a34a5046e181d2074c110466da98e4ed20e9c21d03a515a61d8856526350d567038e6103e237d20e9c07d06d6090c0e942139e8215c20e9c24d27e6001c03e807b01da039c074802d0762124c322863d0ad2074c2d7868d0cc2197c357865b0a8e108420183c31a2a433c15d82e910e2183444d88d7197a)) (q (ReplayFast.packedGroup 6 0xc2c4398b8e80470b44281821d0c5e008a281cb1710e62cf2011c2d105de008c12192750576183414f810f0a0637765d88bf7137228f436180732b65008e1778023151f0aec88690d10c19008e6958d030046372c0148deb151e2ed244cc2ed1131375615088b51135370e6e194509b6b16bc6d7c5a715a522661a182eb048222641a285e91b5e230493a4daf8c5e07946d18d02903f207c9864da3a57e36bc535489985d6087444c8da31b9122661758241068a09242f4821d043e36d434688990cb609b46e4c0890c1936d6ae2862f03ca02243068db51071371691e92c89b8737ac86a429f9a320a7a6dec4331d7120e641c8d029b7707944fd85ff10d936d66f592a6907320e40398cb32631369621995271b2d368e45a8da18112226a6cbccef1e0e07dc74a4433889610cc77a48e98c8644aa065c0cb11d1365605780dc980716e46014d779bfa0a6c78345e9805a17a48958d55092a17a26aecdeb09ed35568d8802c9a830bb40164d379e523e8a68cce231e0609fc7d54287850e34641418ea29a333ea413f8efc850f40147c782871d7917a62f4802c988331041374d15a572427458045e98bd20e448d845e9805a0bac2f44cbf9602427434945e9805a17a48d848b5916a4c4a43fd4511aee109a3f1d5b109e20f722f4c06b043e0b44016832f05da09241a28241268e387c974887f08e6190c31e8493111622a46ca85e920960d222f4c8a9000e14e42f485311e32390c2d881f10a8e1a343f18423124122a665f88a8950f2dbc8218aea90ff00b412092e90492387c1769347068a0cbc003821f1a2a191c20286270c5218ac4618743150e21fc27c83b317f534561d880071a29345e20288c30c1934562b1863b1e4a222c1e34cbf918e3bb414d8df491830794436866103ae01440f281e313f621b400c801b118132d665f8d3907ce32d267bc1f903fe3bfa61dc277051630ea490ce7b22fe39ac21c8e489237246c4908dbb1b8933d686783dc82672c745908a5f162a04cc55c489786622a1c909409b8136225a679c0cf071131fe24a83ba9083210449740e381c631fa678ca8b175e135c5da4c67a0c610ec7314b278c522c9a5add2ff1b6a286c16b8b5a987b412c7174b53987a09fc63346498da6001c30986190b12179a1c2c37d070a125a311c6230c9108ae03a81bb227e08aa16cc2d905ca0b745a942d994220b645024cbd9fba3fac1eb8ff6995f0f9469b4c6fa89e51ac4af405980b2365a629c4df123d027604e83d0814b06840524839907226e2624cdcd1bd60282622c1ad12a930de0dd81b1127d309e2d284a0983f3894637888c80d3066c0344c11848a4e825e5cc09212d2e7613993132bfd286643288fa8237046c59249258bf21082428c00f0719211e42888468abb15744928a29061a28625c9cd1b028238a248cc0af12312d864368d80969307a411f4577aa6215da318c631059915de9d5838726fe15dc1664b018ba22c02593c62b0719243668c8b4903f62432580c0d3047d2be6007940c94eb29d44414aad833608fa503c10304e5184607580e5185d11de23b8a3c8c171844293860a93df3f2468d81fd1d5d24ce14c8fae921b07e46ae48fb940e23ec4f982d913dd23ee17282dd15f111ae2e1801e88d342fc84e846908d615e47804139ab46078c9d081e5027254b247cc5bb2455236e0818270919337ac87c48c5988a3eda43fd4d706aa0a5c1408ea090932a9c5d8830d171d206618484db186d0c3e586830f169d1f360148dc3162d016602c8ba3063a2a22232c465179d00b6016872b80a231240f88c988dcb014460f8c26850b0a147c543698c5a0da231ac61b1d2e238a2e3d0950b8e110c46245c7a12a23e440c450390e6362a1b4c5bd04250b3e5c98e8918222ed202cc319062e2a7a016c369005a4c24016938b010e03a407380ed00b20da428186432afe190431d82432736171c17782cf1ee60882167c087048603a4ac687e91aaa0b3c0cc915909e5171e016938b010e03a407380ed00b20da428186432afe090c9cd861b04423dccac684f30fd1140e1518e6d25f20af446481a688032f1c2648bbe87a72e8c5cf84c917390da602c802d010e090c074939b06d21b2c110868b0b2e3c5a1b4c02d010e1004abf805907a60bbc316836901d22332200c02d00b20f4c177862d06d2021c07486452732100424888cc88030bbc0168087048603b407380e927164e6c9e38497238613dc20084f704425634a1682190a6e24ca200c2bd121a10021a4c34918a11006395887886d3021c07680e701d24e2c9cd93c7008e0da401593371bba14c443788c904e10f4e02c802d2716345c200802d00b20f4c043957f01d24a0c46643d380b200b49c58d1707a610065b082ac87a700b4941864505d2016404380ed01ce03a49c5939b0b8e0f4c3f484f9092210047ca88da87a7017494190bd0a0618d42488b0107a60f722e3c059005a021c07680e727161b9427c85c70922172446d46e5a506021c07487e88b8f00b4941863d0c8a021c02c80e92736209487f4465a6822e6a02cc02d08ca01649e38087049a18ec320888b0c86158c1e3959088cb016431d8641111600b404386430ac6039c074824d27364f1c1b48f330a9657c429c83c31d0650541ee4059805a021c02c960d08ca4cd402e8085008a0874121938b2736) (q (ReplayFast.packedGroup 6 0x17a410e861710f220e230bc6810b5e18f43228007043e0a844928251066a22042b887430c2e248c24884ed225d248e24b892309e124ae2f483bb092a24ac27c80229257001c2d785a70e2e24aca4a47398abe1ce4865492b8046001c2d785a70e2e21e417485e9043a087c249892b076a24941288b01071e2be441c492b8d961a044408251124b446475948f3855a22d41d9487983ae01447598887046e0942430c3a31689079e84e81e7138120e615688b506911fc600385af0a8e1a322f9c0070b5e17ca17ec1a705fa236a358caa91516258c3f88aa08bf3299426a8b3a8be71a3435788f28b2b197cb0e443f9d7648847ee4433859e38ac67f43dd8be610cc49542c783fa1652065cd030b2a11b40fe8da48047008cab480230fa60f7416380230bd2032c2fc87cd087e0bba2fcc007043a087c2d786cf0d1a1ab435786b10cb6151c3308879269a15f400d826307131254248838884c744a4580825081970f7416380230bd2087410f82a1009e17e423986d505d2125429091c3032209442ff94911a5e0b3c891826301960c1a2ffcb6317a22e6c51585ff135917e61ee82a1058e008c2f4821d043e1b3c34686af0a42470c0ca8251047e448c1da8d2f14562a64b1789ac87bb008c3e98023043a22641ee82c7059e17a410f8b9919fd14162fc915a87bb0b1c01185e9043a087c367868d22f6197c1ee80890c1a2c5c5328b0716760c3426a8cfe87bb1b3c346865f0d621ab415694051e6a0f72163c0230fa60b1a236d08512490b1e10e82c71492370c6d042c788da008c2f4821d043e141416386d50a3e509c044819104a238f43f38a5d0aba58bc63742c78112226c30688b31cfe1254163883929222cbc2748a60858f2c3c2c182c68a0b008cab4846d0a0a2184442492baa4e3b52492d02d086a410244cc3031ce60c02442c4e509ce133455848618a0a0ab423680230bd208746f5849509221ae48ad859510c23ff40fe8dbc90c3157403c882d09d21f8e6cd8ba28a0b0ab401185e90a0a124489786f79ace17cc0fe88608be73c0c2f98ece8a0b0ab457c846d004617a410e8deb05d2125424888850a72456c37b8d670a0a1f8a442c1e91a0521868479039087242023f1cffb201114162ae807900e61412236c0230d9e1a3432f846d28a2555444d446d80461b3c346865f0b5e001c2a3821d08da1ac435782ef0112452444d8251124a1244a1345959ab234cc21a8d3a88db008c367868d0cbe0ab410f94050b2910fe15d8d2a881f2d042648b3a86272cf42708a64861f08fc128429f861e0c4c18c830b172d05d6b0888848047008c0ba8a411c55095e51580731359008e5208899043a008c0ba825709b224aa12bc257087e11047f34257a00a112c7f0417584ae008c44c85e9043a0b440ba82ef066618b4207829f1b860af415d846d0fc6218453c885f06322fb253ccd5b1dee07bc7b048619a523afc0f78f3a8fc7087c36596230d5e198432f887900421f8a207cb17064e2cf20bac5e90046095c13a8a791132087410f82d102ea0a8420782cf11662abc4308ab5150e217a55ac4691a052abe5d88aa706362fda207c2a1000e0b442d785a7081e2124430962305d21c5c32d8b9d064e217a430cddf268239bc0b48a8a881f1984b114175a83e087416882ad10c2043c16781751bd622cc18183010d5a0664236840f26822a1e5f6831b1d0d29e68008d291d7e3f8c1d0922090c33a5cb11417597622fd455394850d8e1d844308711171e37ac8bd8bef17ee0c6c0ba430f861e2c722f0c1d7213a014423786a70bc1095e10e802304ae22cc53c88990bd2166c5438a41150a15742418d5b1dee07f4a3f4a87843a008c12b88b314f22264520943e916737aca2888b284af40c412b903d085a420a53cd001201211147f14a4985d23752520c5a70b5e008c0038a3b8e2e4cd249bc4d909ce29aa459c303060217f49d64839abba38e23d3c5bb0fad008e01188b309b21e9c0118899043a087c41c88b308e60b449a08023113217a410f82e91a0633fc04493650576346449b8e74916722643d385e9116628ec174962319fe19845414a3b8f4e008c3e8865f2c4522ce3d380231132087410f883985de3754b1182ad0cbe20e23e8c4cd09ce2aba3d3c21d0bd22264011862f0f4e087c17487d111651e9e1778dd5055a043c57c81e90f4d1f4623982d105de022415d8e7f0c1a1f4449b934109ba136c5374937a6ca297c26e8cb303fa37ea3e8cb1d14922d3c3e88a6a8f4f11cc16882e91a56340c49584dd09b6277453c8a9527461e9a495d43f1bd60c24267cab5099e2aba459c089113634ac6818dc31b96137426d860d14dd140e6118dba840f090c6b64023804622642f482e9040e140cb1145ff825a22ca281c65f0cc2087c28185ff055a20e6a0287e28bff1ac48c7801b03c6090c11a81c50205140e6958d032c222122103c02305d211cc44c85e9043a087c168862f0a06081c7158d028a070ba423982d1055a094c827850318464dd47808243046e08d40e289050bfe069a103c10f209e081c1218af903c5081e7e8892b1bba081c50f8de310e6500a281cd2b1a060b3c6f58a3b19e220e473382430eba1d245438a411f01008e3228473113217a4011868d0cc2197c16884730a060bbc49b82d108e6140c15d8dc8926f11cc6958d03126e) (ReplayFast.packedGroup 6 0x3c521b5cdeb249213dc0c8851c8427033c24a80cf004615942d380071255033e01191f51576084c2398377019e087416884f911520c4c1b58f2a84270ddc01180cf043a159416885b10d72469c3b880130be6084c6e1956702c9084e10e859b216a18341238213115d17ce06784f886ef008c0678251066a15941bb86450c7a222c2d8437785d22aec15680cf004608742b286b90ee2004c27c882102c90dae1898b03048e22cc57d428786fa17341fe42138c1a0c4c1098e3908924022109c287062640020b2c771084e05d40238e5f20e6419c82f8d4b0df23b9a067c2510b4e087400380230aca0cd4365871706d60ddcb1187f10cbe198439180cf1e3e1dc41d48011002617cc10981c502ca04f444e436b804615942d380070e2e0cd4443823706d60ebc93a436b8f6e008c2b280070b4e1c5c19a88870ba208dc2d986cb0446087416883871c960daa3dbc0230aca169c0038717066a221c11b8d4124e90dae980859b06d600444128a410f6d2aee9808022889f1254abe90ac886b2aec22784351cb52c0e1898ff281a342bc9d080d083e73e24015416d82da07ca21ecdf51dc610f47764afb9576417c21e8e5e94cf2c245338b1895773994832843720e52ad611d81e29563351c77181fd20c11d5e009875694832944520885e955f03342014a9b9c620a747f34a8f866209aa543c195217529f60038c090e790f1e2d385af000e0f1a53cc6cf238521e643c824694bb13545ff4a49a62212d20b6c16d02de35e2520c18f0fad097612e829704fe386251dc69d236d139e09793e0862724dc18944cd899a2f3426a8a98899b13342738a9a92ff12547a7492b8daa2b4a492c035007e3302491c8f9163d14162128505055923ce15d8c1690f3012484b874101fa0c023e8cb0316260c345304175ac221f440ba4877962e2df41888a8a81a30ffc1fe80d1295d21a62308424909f1f3412388b311350f466f58c4707a11fe6a1587f9073e0e9469847f9a0460e846a642fd857a0afc17e819d034d1e9e3d387f8905b4b8c4169445153d20b618e831117151f8e41687e316f20bc418a882c90732e845ef831b15390fd61b683f48ff30a643e0cd6b03de3dba3d3c2990e8707f40f88d088d6f3b049108fe48cdb0c0c123461783e2330a12ac2811be9091e1238a5d04aa2e122f4cff51a4a07f475d424784aa091c52e40cd819a1fe228bd2fb0c15125e1858a7c88cb3b241f18d8e871322a4996811a86ef1aa4427412390e62d343d38ac281df1a9c7d240238bd2087c01180ef0c761904ac88377111503be011867d0c82001c2d3801710da17a493a40c58246433a027c42120962fcc9df40238bd203140278023070e03ba011c4970712013c0628023043a11941248241225619b428b88a90c2e046a336c345000e36d231bcabb13ea2cb44bf88ef15f5185e33692a0892f013c06285e9070e125c93a862f03c9145e5958b25165a2aec4bf92b5165d125e02780c525de008c340804f0bd253044824465818a013c1774389809e031441c838784820bba08dcd372879031e7538e8103ee3362027c0c70482013c0628023000e1d0c7a784f8818f0bac02780c72afe0942063c0c70bd203be1318d2e818f0874062804f10d2185c01184c305a2211c044862d08ca38f499a8058809f185c19980230bd2087406380ef0a2e12440278d2f194e2c041c38cf310ed013e06280c7048203bc24880230a32185c19985e9043e0224027863d071201646958333000e0b4411a82bb03b60b0430681a70e62046a1c4c4ed110e08dc11c887b069222a459240ef8c2e008c06384970c6e0ccc2f484f9110e08dc93a40c785d6185c07784970bd2087c1288d0d018e0e24317910d24e90e262f48617043e03bc24b82512252343406383891a5e008c062859b09da022445486b681df124417586370276185c2398333018a008c2f4821d043e094464386450f8203bc230887909f21a0444384f12aea130243cc21d0bd2008c062861708e619143e080ef2742118431b83330986022443c949111e60d243e648f38d02221c3a285d290f30b441a4846481df130c1688d2f189a22cc6e180ef27b221b45478b1326822caa30bc5e9077620e419980230bd2125424983b50c2e49d411b823522da241468890ac8c2f17a401186450f82001c2d786810c2d21a672388b3217d20e62f4843f876a098e9d0927483cf0a5c14c8e4c81df1a042fe960a818b0bb401181e7018a09d42f4821d04c603bc691843e84c7098c128800703ce1d0a131c1e704c517fe4d08963061a265a077c0ef09ed079e41c80c50046130c2f4821d0b360b440f384f71bd60b3ca488a9917362f4c7868b8683cf0b442f48023018a20e423984c3000e16bc2d386810d0e21a412881e7066a11cc174863d120a12442ff88810ba24e420f3c46503ce34ba434c0230bd2087c31e8924907317a41da82e9213a49d230bc3b503cf079c93a40ef9bd60b3a062c21d05d2031447980230bd2001c10f861704a21d0c07784f88e870cd42d785a71e3d185e06282638046001c131957f09f1098e2d785a71475031601186170c7a191417485e9043a087c27c84f70a3237ac0628251066a222c2d880ef055a4dbc41c40ef8c5e2be4a0281e904c63032062c62f043e090c88c80ef03ca222c06288688c2f18f449582e90046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6dc0de89f294130aec620446388c62472098cb65145a04c45044a75967e167c5a04a49965e167c5964a2f8cc227be367868a9273193455b861e91ab159c320859311a924a602c9159092d206e3a2838c8fa30e841cf8cea892f1f4440d8317092d18fea568ec88b2f18fc31c888b0a96207c2e6867d0a751506344854085ff44dc16f82d516b9067633088e0813f027c0ce859705fd133e1ef9052861356dc866417d899e49441848ae917e22f8c5f78cf10b7605f2493ccd303fa37fa489cd4f1dd607f483a46f9800e1be2480cfbb08e238b2130c261175923de11b893891eb0a5c910481ba8862a22142c2851d7109e613c881a918707b47a348b99b2257e47eb40a1895e0282443ccdd074a3b42440cca7047e2c04a14486b90d637046f483e11bc921ae435903f07c64232435c3e707ca40e2417c5550aa2153c784467b8b0e19ea0d1c1a70206068a12ac25d1d42095475d45f3831e17cc0d989a6898306ac6224069898201a47c845f3831e17cc51247b78d8214523b4c9a5134e13244d546e587ae30b235bce7907ca35fa062ce1107ca35ba027c04f01891a1e2648929175d199626f83c28ca306d40dc894e8be706ec49345e5951e230a282c60d1b450dbe779836f19c9139e36090a6898f268443989b888db4d9c4e64465886e3ee221fc0170e2e22021ffc3a907fd0f7631683dc87d310b46fb43c7a6020aa21e1c4c717810cd63db8b1c865f2e5423c8a16860317cc26740d983724b5406c429f8602311c45c42599c564afc71b423b83760fa20b2c23b120104de6628e3b03fa37c2067c55d00e60daa065c1370196033c125802302ca159419782ed1e4a0f1c98d4165826e033c12580230aca0d1406580071b5e033c1258137068a032c32386b9004615947c18e9726224c043b8800f00264c6cae795fd09f24a4c0b240cf819e032c09b8259048a158c98d93a1005a49d212cc63b0c82001c128846d066a52543b440cf826e033c2d580cb0b4a001c2f28ad2819704dc065824b004615943b8800f075e090417581e324e9032e09b864304b204dc06785e30b5a09142d585e5005a001c31e82e9092a032c980877107520ab400781e30786391433285fb105e50fc27c92bf1a05032e12c8137005a1254249813704ea033c2f185e5043e0a7c065850518f631e437240cb826e033c12283b52742087c1c880cb17f50a7e09b80cf0b5a13e212cc137019e178c2d682450bca00b423982d10b360bbc4bf83330c5a124c21f9301075239f4306825906262c3212cc4c30ca23cac14f825910d627cc58c84e7164110fe016843e858f07d4774425b8daa1254327416da8e24f6a09bc16d0ac604dc10f8007058e179412285a50496178c61388f704b60ebc219425b892a096c30a861b04ea0e4444383ad1f4e387c1e1904b22ee21b49748d010d0e231423281fb0d6e2d4c837446588ca3b9a343d5e305110b1e10f8137058e05b2311c56314910b1e30d8563058e536c219c9ef086635340fd8ce2886707fc0fc8ee8858f4c44144cfc118aa07ec517426199ee358c0fd8ce882db001c5c3816d0bca188a0b6c21d026e0aac15780ff02da094432684950eee237c980862f09f20a2413092af03362be45a4428985560abc07f816d0c9a124c212849522ca0b1c219416d8eee237c35586d7112a29d48824137826e05b42b18007184e3c942d38717156d04de144816d043a001c31f8639011204dc19791050496207c44581930cfa005c309886d0936041c7da41378ac60874003846d048a16b42d285e3184a570c2fb91510be204dc58488fb183d0a260b68007092a18fc1448f250d0e169c33e801710da0c4c53d42898b5a178c61282890be111b60038f2504a2169c33e891286fb0df4741416d82da169400385ab0bca23d20b6c007170a1b5c0b685a71e1d05b63268b85228e090410f859b08e6022427c829502da11b25c2c007170a2e1e2d385af1dc12e165c28089052a193410e849506262e1c1d78b0c970f213c7f94b858c9a125427c4b7f80e605225bcca8d06222dfa5a9d2bf287d09962ae82cf090650fa0f9c26503e5207eac8863f0c72222a207c81f081d2d16026947c961b352c77381fd20dd09664be898d04b225ea343c68909f115062d386871e1d0a7e4c489ff03662d3c58e8b0d053e150253ed32514f917ce27085f2961330ec5a94b03a16e312240cc50b10312aee07e81208b8f11cc2e341a3813e068a55ac6c5235d297602f8ab492230cbc4884a418d8a48f24cdc1ad23f525a60d78e588cf709fc33d44cfa6322064267440f881e2cf2052c0a50c610dfe1bf8aae926332dc37bc1fd1bad141e199850682db05b476f446d94d629b44988a4c87bb029416542c787ba1bdc163846c9267050c0a28cc8926316ec457922a9247248462881fd19a922be0db8c36820f09bc13681071b99227636784ed2af5183e21c860e8247048c55c892316391ede0dd897c851f1edc754828f05263aea443cd6d292d20966af83b690430ec41dd805d22e91fc6270962a8f6f3aa44998eae8df324c418346b79ffa1ada134c26f04d209b22f9c4eb14b90dae80b946713360c344b440cf819e084e8fa8022819f084c4bf80ce8427033c24a80230426033c10e85650b620dac011856504261ae4174877100260134a3743778d8e0d04164875d0312) (ReplayFast.packedGroup 6 0x12d625a8df50062338a308cb6703522e22267c2e9093512f6252854711161a3a1abc2bb1cd90cee73487710022004c79f420f8ab64bd43c740918ab619ea033c4cf20a60f5c8118ee920a64c5c0258c9920ee019c83492252b6a43141c883a9012239849f38abb01f61f0a048cd4d208e014c01981c9069e07e47e4878d0e3e1cb436f821b1efa024410786dd05e203c407984bd1f42115413990dd05763d5a033c473262e41dc7749225213214b43088e61007a0cec6a683b9028207bc7ab806708660d5c63982b12c010cee98b90771dd248943088e61007a4264296839108e60eac823869320c20cec22a929f1fea41dc869871f0dbe43748b08f5686771124212833b1f41184664c86112aa11a4e2ad86930f191fce07985ed25d91f9607a829b0fe63012300d603217e09ba233c10b0576180423347c388b63022349c7250f760a7449544cf899e375a03ec00700f916fe26885be86ff034c349401d803a0dfa159c4db0565179635985e48833017c20c477786b62d92356c15b1b4d13060d884c082cb017c0b245738b5615ca355c2751a2d0da60dd8a4086670ccc1b445e1839e17821c4c275071117ee1f28c6686630cc465845c9866e364a1bfc00f06fd0f4685a83d08993066c2e4449d8caa132424e42b3836e120c15945f3817a055c1df81730e121df43d083f30d3a1f0a2e9c1ab035a06bc4a4424f8ece093a2c5c58b0ba517360da831729a2224a25ec0f101ea412c83044b5806600f466443fb85da09421f4c1bb243e17ca1eec8c31da10a1e2e6801f050e021a1bec24b00590bf665b8a7b1bad0b3e65b8d3107b2350a030cca71602018444042c5a4aa523c2b84265809e032a0bec3e91ddd05861fd83b082bf26e491689a0824b3164632404f96ba013a076c5fb05f901eea588d82809f013c03d94dc81cf3f2c6d58faf1f9a38a46408fc280fb22ec6e6407b80f614e412191f880f701f402780e9048647e4296807b043a1dc4a3d407b81d203b412192e9039e01f40af83dd044201ec073887d27421b848fc85370a5a18b40df84b52bde3f4c0278161127204941898473075e3cac61e8f9d2b850586126895d2621057e03e81cf00f603b4073824325d221f401591f90a5a0df429b81bf2bde3f4c97581d7009e093416281a70fca057c46d895d28fa13e40b0853b02fa0b3ca1f826510323f520bec17d1f6112d6121807d00f603b407392e910fa47e429685390c5a09d47e992eb009e24e409283af052a14ecae1867f0cfa36da0f9cf3103f657ea027c249000e1aac0f984bd009e18d403e807b09691aae02780e90fd201f40f982d1097a58543b8454b9de210c46fd44bd85a207cc32694b122aa013c07680e9048601f403d95ef01ce23ec43e95a3127a21d4015854b0fd2234425e82211f12028c123830119f6212c916885e8a970b440f99155296223ec03e807b127a12d6af784f883e7013c07680e9048601f403d95ef05a2039c12683ad075e07cc47d83330c5a21f401587e909f21b2c78586130c3219fc74182211e4608546d9886483e7013c1d7807d00f657bc07482d111ce2332052c6af195a4552027c0070d5a01f403d82d101da039c126804f0d7202942b188df0eee1aac25a8a1911f6236c0f98874896b0b44a3e40a580fa01ecaf780e9049a4c443b884b4809f001c10e86ad05a203a4073807d049a169c2d785410d963b842a588070c36184c33e837d009e029447d46ad800e090c168824d23f214b429b8c170b611a9e483809a85871ab4353886d0585179635382bf0bc924ae2f59314904f032c473420180f206d4363858304022eb2331c6cb1b39169694793aa832f4554a588f20826f1b6485d81972256001c2d585ad0b4a24ac38b84f7026e001c2fa84a91b0904de2d684f723ea001c2d585a50e2e128426188270b5a16ac003859b0ca6198c3358d552b861fe415387e3026e30dc5e98c83173530de64f84311fbd2bde02d8af6984f032c0434c25848200b21d1c3a31ad634ec1cf8d60874730941d083a32115309682083a5206d308e8e9880c983f1fb478540cd819a477260bc6cb1ed23b8221fc5a70b5e001c3658ee10cfa10fc1284c0d800e15025ffccc9196e35446408d4e8be7037c8f085f2831f063c1a0430f84360c3a3f6c6a70fd92a26ad3822083cf079c5444bfb81ee426c85646cd843637322f3c6cd0bcd21461b183650a5a2142349c8810d25118e23181a685fb0bf46204bf38a6214b486143e997e6111c1f44bf39d9610c46f9484386a2210a5c5d31b06c52a1e5c58a8683bf121c0ef4be3842234522dfc157237101460eb8051039e16fa5e6c3bf0dd61df48e54bad85ca0d025cec12f08fe4aaa5ccc12f08fe528a5cbc6bf0b3e54625cac2eb2b452a1e247837b2a2e2a1c20148138b72204a3ebc7d70ec21bcc3c1939501bd2e2e1bd86a90d66123c9d44b8797b64d045d04b8585d600b2107c587041d2d967528c6896bb09240164b5385c6416248bc9171ec92d26812901307b64082584c3e12c692bee88f906a81ab0424aef405780ae0352469c8d304e52b4e065821285870b0c0f24173835a02bc0b94ab783ee4f8a54dc24d024628b651689ff036a2c72547c4d328be2a92544ca9b1d7114ae29685310a5515ce2b28022886b15cc887413d886a2bea032c065027929ee1ce8dc6945b)) (q (ReplayFast.packedGroup 6 0xf8c63e40239942087c011821d01ae30ac6318c4b18ee023c2af8855260230d2011c24d0046279e6258c7103f6326a40ec4910daa20724b8c39506e10dce28084ff00a60e5c1b948ab855a0abc1748a069017302482547c7ab4223ea33bd00b1f5a3dfa23dc48708f628e22a0ca3305ca2e8a077c5410c3603bc19446359d6a3ab2210d19b0841148e0339074899f1abcaf190ac87e3279c1f884cf07e2279c2918f1105ba2afc4ae8ac88a470fc457782d113ce294c78882dd157e2b240d48acd228e2bac2ec82531051133e1728ad4829f01d40d987b10f661c0c378814f03122d921f8ca5303be25c42918aeb099e2b544f383f100e636521f8c9e703be25c427081b30de21ecc89e83f08a47279c0ef8971099e2b54ae78add00ea148c2488ae7173a1c1437887c68a47077c4b884cf15aa573c56e89e700ea070c2918aed0cee2bbc2cf863515ce2e7438287bf29c519de36d84c30386279c0ef897103aa22ac55f8a5315d204446ca81570dda444c0b94635899e2b5436d84c303be25c44f380750d7e167c5298d950de61f548ea86bf0fde19dc3028858899f077c4b889e70366133c19c87610de618d456e80750f8f03740578a528c6b18d40ef897113ce06cc26783390ec21f1c26195028f8f294c0ef880312e118d64f381df15d622dc56e811f019618d4573880b15de1b2c39187c70d1d202e267880a8c6b077c4f38971025e587a267c4cf157e0c5c52944cf899e1d84379875d0e06077c4b889e703662aec576863515ba01d40708c230312051c0b48a528c6b2b8c57581df01961254529831b0c6a2bba571cabb15da133c3b087b503be25c44f381b3116e453c56e84c3019653c463942c9817a0b2255dc3371fb62aec577831b14a52aee30d8f5e899f0cdc0ef897113ce06cc733834115da1b0c5778fdb14a6198418b85ad11c62afa221cc27076d0fc61258aec83bf0934221824313ce2bb40da82e51cce1d743b087030f6a0fc456e81df17322bacaf38ae687e30fc42218337099e0bbc027843287e3090c1f893a1088609344f382e515da399c3b087b50d8e06d49f986e115d638fc28a43f1899e110c126824313ce0b945768e670ec21e0c3da86c7036a4fcc5758515064e11cc23e84c315ce2b449ec86e11c8e42fc571836d28a216e41f888d7877a477a267c24311ae2bac63c8443049a279c1728aed1cce1d7438181b527e62b7403c8201029e2aec0eb812b099e2b2263cc4732afd235e221824d0486279c1728aed1cce1d843da81b511ae31ce3fd8aee91af090c221824d13ce0b945768e670ec21ed40ef8add023e235c573847d10e511fe51e9595154d117e0da812f173211fc37f87030f2a1d74a87845e98df31bc50582d313f131be17082db15f931a635d865f0b21319e35f91fe8afb01e4171814c8a970efc72a44438492090c56a442b8a9610ac2218df6897b49542be84bc85ef055417b4c65a1ca0bdc0aa8aa498b304447194125824a319262acd9f07ca3d621eec19b01424d6c29f8e82824b04941ee4c4d8e563126a6e82c7858e07b40fd8f56858f0b1c7454b8383e651ea395c02d0492021c1d780cb0e5612cc3f4472b805a0d1404380cb092a190c5c146938e561a4a25ec72b0979128639584a0940f1cac5034c458e56324a353c72b0d4d01ee395807a858b1cac1624c2f8e5630ba04dc72b0135065e395819690371cac40d40ed8e5603b206ac72b01a9234e39588d28b2f1cac2cb48d58e56235247bc72b11ed31063958d8083471cac0d1481f8e56207a355c72b0d551cbe395872e96c31cac5b048db8e56236a61ec72b1e69040e395810291af1cac46b45938e56164a48ec72b123930ee3958f1c8b231cac2c843cd8e560f3261bc72b1e4124ee395893a92171cac48549058e5624124fdc72b13f5018e395806288b71cac22d47458e561d1229dc72b0a752236395888c91131cac44448838e56220a43dc72b10f517c639585f094871cac9b541098e560422437c72b10dd15c6395857090c71cac43146bb8e561aea0d3c72b034d11de4238477090a11fc5f4447788ee290a231c72b08c5309e1dc8128983b094c302810f0559305e1488e48975b0c447194b9ba20a190c3484b65836648ba584c10722f52aee0da95d492674e84a5795788faf06e42dc80bd0fae2032325c933027d172e2e5864a9573093461345ab849a032c2d5836294f70a5498782789433506455c4323852e00f419147c384ea32f431f90ff052e1f0c9a88e408f874d4472883d71cc50f56584905507aa41c2387c7c30195054638682e50e1a06d4126941b0d8e0cdc121948528321d843af87b50f7e05448d793f300b11c36501831b138d05466e58da32279036e0d681510e1a1c3c38186f101b605224b2c1b32a224aaa4b0cbb50b3e2eca46fc9bd0b3e26ea464c8c904412336033903e8ba74a049b4446d8ba6516c23648c381e60462250c5630942162429d489380b64cf402791749117124c1dc48818bee57823f9c9c700e6256a304c5870e321822211c4610845179ea2585e68847108c0109570806311240a080310fe51f263e4860a90fb34747ff4865836606dc4b2411d82d200dc07985ed05e6323408e485f809e01fa40cd52912c11f0e12680228e331cb439f85ed18391b76196871921f51a4e16089fa8cf706143d7911324e5) (ReplayFast.packedGroup 6 0x4894025956b264a02dc6048731097612fc04991c70bfa42a48258463091e07141a1838928fa368c58643239fe6417c77390730bd61282073c39d1cc100be1d491f501ce00bc83183a90155039e1d4846110a100be1d4928307520d8c2968365001e0e3423080ab2b2e41941d480ab06c614b41b2800f071a11847f783a9015653d41b1852d06ca003c1c684611cb6565c1d49225015653d41b1852d06ca003c1c684611dc600bc86987250ea619c4246939f00260044298854d106e166c6e883df02d24134191832507f20fdc178833707ce417c267890501ce0abc13844a18fd61f7c394913b0f1a333a246c29d053238d2138c2710f8d122e9f980ca891328042cf8a02889b02ec07091b3249d112e34186ba888b181c732441b83b21f6c34f82b8882b105420d89ce8047001c78580230fd9110609793cc885f19fc34286ba80471c742d185a90a72008c77044239c3e021c24981a4883f1b5c496441b8226045c4fa44138826457469984471aa51056089811514c1104e6638ccd085a332a1f1c0cb04410f5605789cc878b0edc2b38442875719c43e4953a874b1b94a5343a191060ab21cdc14f0a1d0e5e1cb83a1073e35a21cbd03f074a34e21cac7d1110d0de66fc84511df90dce1f08ee6806700cca39437187aa2d221a5c6190c2616f449e42a5a8a21f12116c4732599083e08883171c65063684c8220831721b48864183800e162208fc85710890406111811f0b79001600286dc81e3001438a40cd800a1a8a01ac6791215009610f8648804719f425040219a6a356c2268ccc800b0e6c6258005182a008c1168447074205040124005800a017442d80208047008c1164005800a3212011c023186a52a40104023986a008c64d402589fe13ec91a8ce08047312c01182752646323a011c023004243440749174804730541cf855309fe13ec01a802506be1d9c3b587870f3a122c0a281fd0042008c27e84ff189e30fc20a82a701e2425a012c42d191d00160028183004a306465281fd189d00960c1818b0042008c6488c9b182a00940ff8c3518e204046144025830608b422380cd004a30820c1cc9b030600140118c8f186a063463881f51126317a0c6c2a72609060e0c58c91045a111c0128c57045a111c0128393004233843b386df03064bcc630418b831a3054010818b15ee31320c6c20f0045062e0c58c7d031a013c01080cb06e232720c6c18b06da0ed2002c22d000a10ec152834b03190a9661a8021004631ac08ec2a526a1001600287670dbe0472002c4fd09fe0d2caa0841508260014078852706be0e541cb8c21186a0084021812086971e243b9811d92e2326a010cc2b045a0d2c27f8021191e13f41d58023023a30d41b9934318d603e420a87890f3608b427d8379192212241d08393072230549458c84875708b4216839b99220de6011864313cd0476615822d023a0d2e1f28c9c823b04746478021845a0d6c1f1822d004630ac01083d9191100862c793830042577a08ecc2b045a00ec011843b2a821b8c3b583e5193a158c1b9868907b23224988824d0196326c08e834b192e324460a8c8521925314af1853a86e708b41ad83e2845b31f40c5c0230ace1dc4023818a841f312c0fc864318e106362f780f9083504761cf855306bd00961ca8025192d033627f84fb02820e6c3ba850109fe54f2011c22d194230ac01180cd191e047463e8451295230d208ecca10046312c64d818d023a30d20c6c44906e504761168c2b0046328406694a9191d033621c842f0319008e0118c9d19420334647954f0f0e1f642f58c4b0fd631da066c11d045a30ac1078c7d0096140427e84ff09f60cec3b883650a6a0de45f28bef17d2107c0664379841e31f408e822d1856140427f837910b22f821bcd0c500960d9454384212096202c25581050382290a107c11d1942008c64e822d1856312c1078c8f07ae322425393210a7e45ac61a878d0e4e1db41bc83d719124c8429f8c1a86f30f5c64484a7223a020c2118c9126ba0dc460a420f8082553c107829918ed0dc61eb8c8901d229f208ec023193a325408e83e118f9047664a8371045a30ac02583651896326c08e8373992256d40fe8c14823b04740fe8c85075630521b8cca1089611040c6cc7d031a3242116c023193a08b41f38c94845b32840118c9d045a0f9463e422d845a323c19d83df191108b61f28c7d031a3244217954f0f1e1ca4625956318ed0636ada818b993630540fe8c4a8307140427f8378823b13fc27d839911960dc2012d0d706e1008e10f8c2b18ee32840118a39019647d4625821d03060474ab187270eda1c7c3bc84fd18c631f461a83c5088a4d740128c89182a323c2c790c9270504766508a39019647d462595630e3e1e1c14c821d18fa062caa783d918c630d46478c89023a57946354183aac61c7c3c3821d0196060c63e818b07b2553c27e8c63191e322445984a72bca2e341798c6a83171de436f843918c6324464783c51912163c9c18423219232141b98c148307060c2228c7c8307043cab187270f3e087427f84fb18fa1234ab1871f0e4a1eec393876d0e5a0a6401c855f0306062c0c6935d25ee182c2948c63011e36fc1168315028e4964373422d8e5a1a840c1818d011e08346df83150dce0384375873503da08b251cc0cb043e47d41f1cc2b192a))) (q (q (ReplayFast.packedGroup 6 0x1314378875f23e20ce41a08bf9061a0c5c35e8b91167e186c3308a2f01261472262c9bb00e6037206cc07305ca2fd426286c901b2062405d80bd237a0fc45f3950b14a116364dd90f117cd03be07788e689f70b9451f44c597ea22dc5e8441594d629942628a6888072374836421391760c1a049c58d0496024a09bc2bb0a05024e04986d90316084c09b85ad048a178c9d0821f05861aec2cb827308064f2427d808905de190c71982bb082a046c59244fb8a3213dc25882e913f5100e10e821f0b5a07ac2018deb09ee3b1467a413781261b640c5802d0a3604dc0e2421381261b640c58213005a146c09b87f6842707ac0c58093042616b410e858f0b5613ec6954597831647d227dc4031bd6190c45984f711320a8444d825709f6352a2c7c18b03d608742d6864323ea022469584031aba213a0b7ccb702de352a049c0930b1915ce76d81fd20a50716a4f906881970d0c0e240938b5a15cc10984f90196021c10f821d0b5a0d8c9e484031bd6024a201c24b080516365698213802a093410945798cf2512a2b2c9ff05ba2bfa0dfc1bf0196307a21fc31d18b1073e260886480f7001c21f85a70b5e3b8403d8597039d158e04488cf1c51128e1088b00891715e41dc425784ae01e403b894e88071f8c1398c1124e9017e0f1805f080503b61a180ec88cb0bac8a3441f85da186c065841f2b7d0f1e0ab80af25ba30cc38486950f42128a139c3911a5e021c1398d2f16ba03a45c1438f91263122139cd2f03d61e020c5c015019503465ab8a0508fa2d6200bd04b1561005600a80d1009e09341da83bb000e207c341867d0b4e1d1400b40158916013c06882432152003c00a86830cfa062ca4b401581a242a4009824d009e087c64385630916087431786b91e4a207c37c83c7002a09ca068c48b009e093406882490b1a1594121862f043a4c043b89287055e003c643910d0df2091c695420789261932068c04f09160344126858d0c5e0ed4103858f071e45b4007801908c9163e02783b52ada4eaa103c04f09160ed484e949681a31634245804f292e013c12680d12b3e081a2c6c5a70b5e122c0038ee08917013c12685730916163c1dc85b11f06163448244fba8be13ea2c7c04f0b17090c131448b809e1c3c12185730ee2003c365848b24ea062c340865f02ea2c322c4c6430771150e27588028a7f58fc6ca451d8d16303434642b983fe07dc15c44bf8f82365a235c1ad015e12fa220c4950a3900ae70f8fa7008e016c0154361868a00b20bdd1f102f6479a05fc0bf03120022071c5bf0d36110200ac04f07760ee4ab680e31a5a00540598464802b013c00a804b06c251dc31840e3809e090cad183b9077614dc297853f0a86038c2c4800f00960e3c23585992b49038e29b80e28b13013c1dc956d08c915d665a85748af301a41da4575997632bc6b2455f8ce20c922a9ce05052e53221bbc2e506ed11861888460888311e4220454d83321a4a29ac6290c9d08061728200806f1ddc01b448d8cd21232019c0410065007600d801c8a533d34355452783fa2ada1bbc1b506ed148626a85f287f30b842e641d183a2235214fc007053d0e561ca890884cb38a413281fb03ea37b2132cdfd03da383a0f5c265010e090c124824d1aaa1484239859b189a016c0f5889303c652cc36586d5052a28b454d83f91096286447c84b88a43148455c881e8a4319f42b186130a760404a298c4c89cb167c2728ef92979141626f91728a031b0480d44ff89ba3c1433d850e89fb54bca9944fb910a2a3c55544f190de0212026c04d1889133e08094ae81cf039c72744bf8b3e319a25cc151163d12ce11191f8895703a425944a19f8a111c714448f84220882246c217060500de7528d8d006e37ca04ed35b187a027448381a688e34abc1088aac88cb18b4389446381e60a04607446182aa4a8a201d3a1296a100a03fd283009e011c03f805b29ad115e02380848897016c04243f99fea3aec0fd8fae87ef2be4042c85f010904fe09f864b1725073e12481cf0196021ca4b41cf849209040e786d10b5e169c1fb81e50b16151c4e043f78aea15e41f38ad31e150f9e33e844a879f010440043a9848208641f1439d8bb644b46ca4389811238a41b4c4151e590c0604493651c510b2e1b492c884e32404238846482bb0104492403f807e00f49c9410da7ae040e0448e3281fb03fc15092b681f7112422b40b796522c8c53083bf09aa4142034c04b043e4894ada90a900d20204348849501270c04586408180d2489424a84f080d303f484c8535218a4a1c02590a9244a01a499280b72ad61cc404980fb08c6125404040fb8a3213e4a2587ed12220712034c04b01fa03ec84c85350a5e14b48629287215200bc12680e501d6040c086819909924d6c25584b102c6090c124806903ca5074a5988db120a0b2c13887ed048e32e2086c04b2152426429680fb020603ac29a810d00c61682086d0c508b6012c07d821b213214d485480eb01ca02cc1248deb0a7a281c1c4410381d6039400d810902ba040c086824903d20e2615682ef292d03f6025838901f7048407d80fd08b630221c4d225043e086c6f5838901ca03ac0598249009600bc84c90a90a5e14c4348839d0752148435286a90972100c1e743a99156091c46d850519fd0e76298888b12390e2610d8deb000e) (ReplayFast.packedGroup 6 0x1c943dd8fb7052624aa0f6c32d1b7201242018fb71d9207e40f68d3108963d0a201c39b065a36e49a98e4107ee409c1cd82f10806407486a82e92625100e764878d0e4a1eec6028fdc87ef0e6c17885f707d23edc151934d29710fa676483a783f6408a1cdcf9705e63f7219cc1fd1d910cb610187fc865723746f984491da90c9e08a844485ef01141fb42dba0da100c81384491c810b2601990ca84e309c41648e6505323302164c297053633ba138ce3310120a7466d422597fe351a102c20514be271c16d8a5a840b08144e682d31391081617082d714e5080631a8d8883bf167c26f91b483ab00640088084839f19e42b841c3800e3a0a0dfc48108ed063ea058113022a29aa0c0d157199d034e06990ac82f33e7c7bd905d20d63fc40488ee482e309c4714403f807e37ca0b3c0bd07d1020e041911c81df3adc6a740d9943e284c18689d28197146406540cd9a4243e465e4027803e26e401a80cd171e2a9c4248027015e2cf45d895db0ec21c440aa89b9037205c40888a3c804f00d45d8801f019a2e3c4dc8aa72bb61d84388802710222fda013c0351762007c0668b8f13722a9caed87610e22055442486cb0c364b74261957b004d033601a80cd01b203bc5fb86610316238a077c9b91762007c8488aa681b328f401a8bb1167a0b8406c80ef025e007c36389b9031e1d74381881702222a9a077ca3d019a2fa407780f189262b42077c01f006a2ec436389b905922f9206cca3d16de04b401a8bb113722cf4553807307f103365e7801f006a2ec436389b90372081444883f117ca128c0eb8201147900d60c08005006a2a9c066801f01b249945fb40d981b20bb400380ee806b036417680cd000a0cdc50f86d7003e03c40c0862b039e00d4239864e806b02ec96487b30de2201c01a40f181b203340028337143e073c003801f04820fc407886c51d0e3712078c2ed0d8a48f43f092c901de2fb206cc0cd000a0cdc50f801f01b203c40b38a6515463a1c09792c90f621c0c0398b5282cf001419b8a1f039e033406c80f1003e02240b38111167211f496486c5247a06020b3c01f0d8a0cdc50f816705a20bac2848b6b11de06020b3c337143e38a40b3847d1e222ce20b3c337143e4b243d887b30e061bc4937818916fd03c6044833701e2287a06cc089019a001419b8a1f01b203c65538b3d022203c47888e2881e3044416882eb16de04b407840d9819a001419b8a1f039e007c06c81810dae059c11288071531059e17588eb14ed0366066801f0482203c1f840cd82ce26f40668089119e036471940cd82ce26f400f800513721b144b18337143e09041f885bb02f226d423e8e770f621eb43a480cd132e06a44c882dd27fd03363a683150cae033417b862504a620a44c84179800a26e400f8337143e09041f88225135a1b5c176880682cf00140b3866102f2107c471417982ce19840028337143e073c36b801f0112233c4c1824107e23c442dd856301260bac47090e91322344c3218b09025a076470782031c1608a429392ad0e6d059e0c0800513720cdc50f801f02ce0bb441382251359059e4cb89630112233c5d68982806b095c0704005ac66001401a95cf153100d619b8a1f006a233c03a8391003e021c086c5831a99001600f8337143e001401a810d0d7e233c0d981112b9e2c94a808180821b2aac0888b40806b451c0448005066e287c00f82d1006a04b408689bd102e090437f83f10e6a16eca91410d9c6604b406c80f1902e1bfc39a87470836060206cc963063a260a01ac2eb14ee2dcc21f8afc800b070c19b8a1f0dae007c0ea8089228e024c17590e904820fc446080f11c6603640028a77015e2642002c093000e04b44778963130606ac0b38311000a265c061866118da00d44d940f1919e23bc9e940d99c6603644b1898313220c440ec89971ade086c58440d9836602ec06f86eb0e6a4504101810722f623bc53b8b5506222bf200fc3270dae03c406c8b3f003e26ec55481ad000e28fc788858f00e6024c175810d16e22fe43d4812d0cbe242c0bc86790e0a1bc42c640f195522fc40ab832701b22cfc00f89bb035a28fc5108f110b1e01cc1758b71025a0cac07880bb0301043606c8b3f15520c740868a3e830309041f840d9803e26ec55481ad01b22fd40c08bb305da077c5fc861b037e28fc4ae841f17a22dc4348848705ba130c1cd41df81b22fd400f89bb03022ecc554824107e202ec0ef40d9803e28fc06c963317650c9e0c08bb2845b02ec93641df803e4ac44dd4181803e1312064c6c109be428a00fc181003e03220e0c70711f9007e554801f17ea1384193401fa7e62f4400f8bf9030209245d9883317ea28fc0da86c306821d743818b992bce2faa0c0c4fb019309245d9401f947e09245d982e5147e2f4400f84730a39007e1248bb3003e21cc5fa401f8d9e08b41d3824917662aa451f81b503be0cb453c883109862fc40ab801f17ce170406183bf02b24a645c8812d025e19845b8850717d5007e41895610d9e0e9cabc801f005e03240e08181187a18f430d82ae838344a401681eb28f5032606481c1185e31140229128845b2f441248bb315522cfc8e68bf506721b3c1164339862e28fc0da83390eba1c0c2be458f81122884714451d890e55fc5fa44c5947e036655489bb015e0b944dd81b901b2)) (q (ReplayFast.packedGroup 6 0x35e10f808fa1ea01060498432801b0d6c00690f7001a32dc6a88ce30ac20d6c12680d7012608741478d0b1a4a023c42a86e7199205bc60682cf0d720f3c6218d46801b087c05a8ce31a9e35442b080411a4a003414c90d30e4a1eec3078d47021a1144a1d8cc8821b0a64020851721a5005600a804f0b16122a00ac04f048604246b68015009e07b479890f703de3152084c35b000103f651d891e81f70da471940f9848e38ca07ac2bd1e7902c60448e29031e11fa051c4831451025e5ed8483170d01be4938e7880c703e412f4057a9ea07b201ec3bf078d00e62cf90708063153c7754001800207b4001c01b00063504001802f803600ae6aa804f268d000e2f4801b01fa006c8d1802f0236024c0158ce31a9a353c68785550062000c6854031805e343c2f68093001a338c08d821b196e00e439c402b805e046c93a809300623ba483a8fa122761c7c01e802b045e3a4c291403d8b0e1c62018c02f023649d404981fd105e3bac75088710ce200c43048e988063024c775822f1d2615cc1ef821b1b1d00be776907703fa354200dc38f086500366a78d731a4900060f68001008e112c00d8001184a3122000c433003607b40318ce3096a088c93a822f0002003413a825522462fcc02b400d9d32072c0498eeb1bea363c9c4808f0e661ba40178ee306a203d4006806d016205a475d402f84ea228c12a4001a4ea08bc74c81cb19c6024c7758df5096a088c0188d8f2712023c39986fb00023b8c01e802f01e6119c750402f8df600bc006403da4ea338c1a6834f1dae3b6c2a491230676071475088bf0282230a017cd8f00de04641ef88bf06763b6a000c6fb19c60d4407a800d00de014c0008ed7086200bc0e2403180963ba493a8069038a42a475d8ce31bea05040498eeb0a9e12d47768097007a19c445a803080c712d400d81ed013649d411782230486018a04dccc903fa3982031c02b0126026c2c3855b24ea018c0518d5101f6432c38f872d0bd2082c17982f11a1e0aec60340fb852e3492051c093013607f483b80a3052e3fd2051c5670ab6432c89c871f12621cb43e591910ae5026e8f1907480c71e3438f872d053a161c89c820d1262022cace403d85620aec6f38ea080573df40fe8d0a803707b4015803d24ea03ec219956f0b1210cc161956f01f6006c1a1834500aa153404d83b90496028c0318c41034e2d8412494af0a6e059484d866b01ee0ff2051c19b013e08f47b6958d01ee0ffa00dc4332ade03ec00385e90772028c15d934b03ca52d400d853911a5028eab783b908e6086c454809305a20ab424981090032028c10a910d0a5a14e44bf8545145a048c5338a83161e2f5443985d713e64d942844109aade0ee41618093021a0944a7981090c8a344a086c2ad0772086c4548c8727e61914086942d24961aea086d58d22b2103c2798b0c821355bc1dc84930586024ca7985e7021a042400794af2ab90436049942d2ab90426156848d2b1a0c140c8819b1176056c0f08109094a21ec30141098a6210a427b813d0f9903ee2198093000e49d42f4956f01f614b429785310ace106488681e5043622a4a59800f0032006c15d82eb0432042412894f3060a024c27e93ad044904266438d0d122624a4182915905fa1abc0a883df155e04ca07dc43324ea55bc2f48093218e086c855800f221a52bc9a581e30a6e095410c958b055a0bacaae82512af2321c748892922b22f542c184b8807b00ac01e8432812f37d42ab84b51dc610f43f2867319020c8c77280811b1d00f6015803d03d9000e2c38002806337d40188ea0807b024c93a93a1007a0aec0f2852d0442015e245812880ab0aec1a183450a0500f601e809300d2088201ed27527420ee401e80930442012c91c8c74807b49d49d083b9038a09542f48093007a088435a92db29663a5c470866c807b4e841dc82c304920d0c895854d08de0bb41758b4709fa043431b402b83da011c015803d0126115c00c82211aaa013cace403d88963122015c1ed00560ce4163402b83da011c319802b1d5e37d476b8ee90e563b941cc83391d1600f46a08b8521be3b8c07d8eed2862006c042403d80563abc19c8e8b0e5618cc6fa8255007a0ab42b38b8a807b3ba43198ed70e563b94750883f1dc6024c03f8007007a159c98485f511a2164c2a2804f0f5609447d38097075100f67728eeb1dd23bb474b88e10ce242c40ec8ac6805701fc015829704aa38a41aa82bb25d100ae003803d049a00ac1be8c48807b01fc319833906aa00f418f8c491eae411c049872b00aa15bc83a8f390ab6432c38f87250dbe1d4c6aa8391009e0dd441d90dd04a23e9c1f7906108aa086c19b834300ae04240d28dd720ee05a42af431f807a15540f88f2f21961c943a98d5501263d6403f804f04a23e9c10d83371b3e05a418f832505e219c41d485931eb50ce6023844a83db3b240f68f75204607f40fd94b91a623edc1178b8525d10cb63698caa83db3b240f6902501260a4e1d38fb6800717b40018719248907b61498d3105ee07b2149cec903fa408a0f6d02303da0ce469841ed9c820a4c0f68ec9007a156c7ee829721961c7c396930b1b72161c10582230659017602e8084865b1caca5c8eab15ed0a4e1f48fb683db3b242ad82f107360fdc20181ed0526407415790d485273b248138e410f1a) (q (ReplayFast.packedGroup 6 0x100e00384ba87ff003441043fd801a1ac21fbc00d0c6d0fbe003872e87d300342ff43cf801a22ba1b5c00d06d50cce00383328793003470f43c7801a24ba1e2c00d119d0ee6006853287630034903414b801a052a1d6c0070e790e9e006956a873f001c391439b800e1c5a1ccc0070cf10e4e00394de871f0034a07437d801a4c921bcc00721410dd600385c286e70034604434d800e151a128c00d04a10cee006894e865b00344ab432b801a260a194c00d12f50c8e006898c863f00344be4305801a261217ec00d13110b3e0068942858f00344cc42c3801a265215ec00d128d0ac6006896c853b00344b54299801a25da147c00d12e50a26006894c84c700344cf4261801a256212fc00d1339093600689b0849300344a54245801a25ba121c00d12c508f600689a0844b00344df421d801a26a210cc00d13010856006898a842700344a041e1801a256a0e2c00d12a906fe0068950835f00344a241a5801a263a0bdc00d12bd05de006896682df003449f4165801a264a0adc00d138505460068974828b00344a44141801a268a09ec00d134d04de00689aa826700344c34123801a254a08ec00d1349046eac987e2823313e41304103921610bc25484f6810f003404340fb822e2eb204fc22f058609441a186d705d627eca5a809e81af08bc161825105ce0d0c1a28a5d296a035a02ec0b329e5010e021805d0761009605980250bcd03be04480fa812f04645ef80970206451c0778ba0823328c40818097003e2a7408981191742046c30d881d17ae04bc23c889d17b213340ab879705ca174a08dc119174228c404b8b2d05c2163a08cca310206025cb198b2d05c6163a081c10317b6025c00f8a3109063f1420b858f02320ca45ef4119812e040c5ed8a310232163c54e801f0d824fb48bc8315025a184208cc103003e2f6c51884830235040e518810317b628c404b86d702322f7c1718b2d0c36144208cca31003e2a7408984dd036e0acc3d7911316222e2408c8b2d03520b745b3411985c628c2081c2e51741025e08c8bdf012e2a7404981c717b2055c00f84d11462044c08196330c3623845d0866112d20c345c4409782322f7c518810301260b4400f82ed0c36025a08dc87317410466518810305a2007c08c8bdb0906136c1768b868233040c0779633174103be0778a308207040c54e40978d22130c04b4103965a040c18b8ba106222e24049831d17be31b43218b2d02060c5c5d0834304822b7c12489af063a2f7c368801f022e046409b9555146246c40398cc303b20bac5b34119965a040c18b8ba1063a2f7c0498311171231b48ac87c5033202249bc8a31003e11e4ac08bd68207007c5968117020504360d788ad02f60c6c1ef8ca881df2a740da86c30cde0cdc41c833f0ec200342a189ae81d713a49ef40e9968a0aba073c0070086086c109409b91f6455443a4053a5e63132027c477037e11ec4234031809e1b64059824d0791000e00180b320ea00c4110805300cd00c60018ee90436039a001c24501d212ac01880030166093400081fd01360d6c29991088063000c00081f1006203bc14b8f6b01d61c9c608954b0eda0e441d68ce1088e3ce2077d2f31e6d03ae000800306b609cc01881f12442111c9798c4d1ea500c6000835b000607f405980310baa49d42f493a11ed609cc69e87210ada1612074c00301cf039c00040038006011405995ad0001000e001839101d248940f640e987220d6c9b9954b276d000e00184ab19c5000e0018ee501d201a40f640e981660d6c31f805381320cb2001c0031bea01ac059824500620934000927506b64e1c608863f0ece3b5c99286df00a6304c8864003800602cc12685330c7d039e1ad80e70166011487b81fd2b5d039e1be80e68063155401840e781660114073835b2b5a56bc0fd947a81cf07b4027c0b3186256d4651404581d600040278d8f008a35e40738dd301d2371c1c98447113e36a407785f706b604346d582a3076220ac62e8b5d0ead03be0008d8f01ce374c0748dc7072601146bc888f1bb5011607380e9105600041ad80ef196e01148f440ef8dee363a074c0ef01d104366c781fb1bad03be6c78931170a427441540e781ce363a027c0eb009e374c39580e99bae36ac0fd8d8e809f03a46d5804f01d724c46c7404f8002375c1cf847306b6363c6aa8db1009e20846bc844711e903a60a28cb7028635e44498dd703ea367a073cdd7126207ec3958daa81cb02bc93340d78a9a027c0d340d5835e3a3a05ac39125a6015c0738cc88167024c55c8432814307b421d8fee812314ecab4408f8c82024c003817702020f1425e822f07c5020e31d86410ace10bc2f895d72b86129202fd2b900bd010643e8e32802b0cac1bc8ecc801b04240068083008200540fe8f308107010408480152bf50106006806b00810056006806b0486098c006806b24ea087c00a8eeb000e090c05980b5011e020c000408f81d6116c29e89fa81070d6c1b9863f0992028200ac00d00d600040fe824301d6087ca49956d086641d42a6806707c2116c04184af20dd0036000800d06b600549cd8d55048603a41448c4900b644344999332801b023c06b9107016603bcaf18d4f001a338c1ad824d04860394075821b1a4a03546858d4d1a8e0244687811d19920a5c21d93232442352413984350a75) (ReplayFast.packedGroup 6 0x1b2c35d862b0a76242c43a80250c3600f4185831701222a0453882d31f8a11e41ee403d8cfe1b2c35d862b0c5214ec4858875004a184c30c861b012209a45bc808906024d9413b82051c3a0c4423c8a10804b035430d805d007a1864365890b10ea00940888c6f1f5d044604883f681ab0174365803d121621d401a861b05fe0c0201ec26d00ba1b2c01e84c30d1d00f601a86130c3204040c1801f07e200f406a8111004e203c0af411181aa00f401a86130c3204040c1801f07e20dd4088823d174a06b405d816b01be266c375815502ae1df45be8baf239613b446b416b806a044411e80af01a9044601e861b0222022414f411181aa00f430986190306007c8ed88030ec1035601e80350c2618640c1801f06ea090c5458aa107fa06e4363833f25ca1d843c183df239500f630986190306007c1ba8025006a00f41218a8b15421f5c17089d2807b00d430986190202060c00f83f106ea09b40128317047a2e9401e88a7004d00f611e81c701662eba012c05d006a184c30c861b0d9629941958b17004a0c34583809106ea060c1368b31003e1a3c261803d038e2cec059cbcd01c9024643a86bb0662085c1cd403d967a0cac080818307e2229c00f4025806a186c58b8a65004a1d9459e40318c2618640c182f4804b186c5328035007a2cec2768025162e007c8ed87610de627e41958d9500ea540c59240258c3627e4044832b14ca01743098619004a060c485853b0062246201ec0350c362c5c1958a650932024405985f9007a2cc2048c61b14ca055c01a8b170656007c8ed87610e224b7402e80350c36130ca8182d70732024202ec0350c3619fc330811114ca0cac5838b17061a083c59e805d011227e400f8e330d8e03543b087110de609ec0b59503164a01d406e427b861a055496e420f806a186c0888b1714ca1984583830d0cbe2cec19584cb239d0446088874d0eb2198401a861b00ba10fc1c3801f07ee4762088c619069a197432f86610cfe194c01a861b0d9609ec1078089070e0fdc719811107d23194129805d07de0cf4321851f0326077421e43efa802282a19ec08904f100d6125803484f7197c33086530c3602241c383f71c660444632827b1f5e198430d838707ee1b24a1780891c66194c32f811118ca09ec19e87610f6a142c30c834d0d5e0bd400f83ef170a0774695438781120e1a088ca13022229fa107cbb1154e02241078a3c87df0cdca0f83ef07ef0c2c18b8a7e87df1b1428986c507de0fa45b684cb14ed0fbe53f95ed17190fa623092a515490f7618583171395035653280d5160d0e2e241838a821b135408640e5835a03921e3c00304a10c0e1819142816702cca9f41cd839a118a1c5c1b109fd0e263658b9a86f309d453d436983a636721a4c2e508bd0c0e18181d2853f0f147194247853e091a10fc0b3043d0c0e049914685af2c9400f832b1662482458b426d8126062c043843283bb0774128426b9a7e4b2210fc09300f5074e049843303d6024c326818b23ea02cc04994b107de087c31141cf9b9e061c879405fa13a017a0cec3c708de0b8416b81a4813f173c04f414fa83e547c9dd845b029e287a0cdc62b06f105e629d815d8202094209dc26b18b609b2077ca3301b301cc1264099a28e4b6c605837d0d9e02640e390f9223a30f429b86390c5a066c0ae40cd981648941be86cf02760334003867f0c86206c1a980ee819b04ec605922506e6425c1be84ed0d9e00940ce944b13de222432e80cd000a0bac12081e3069103360668041124233544308496819b0334884849701b201d41f4413b983e302c0bc8491027505e6605922506fa1b3c29a817903360e2c1a9419b8c32073c593835282f31b3c077415d96b60e22077d12b217603bc0c886cd092d04ee342867f06fa206c1b9909709da53dc344931704e604ec592821b04aa4be43e18dcd119214bc1ee413b84e60dcc84b83691cc207b466481fd03a5039e02c80ee811f08dc1284051804a094411a809324aa523c255837306ae186c228864300a2242c29b857b0cbe023c87c8178812b0b9c12081e280fb523c225403f91ee24ea019c15d006600fa003c61b000e19840128093027617dc1b9826f043637340cd82bb00fa523c8a1830e80fb001c09d837d0cc2039c1b9821b1b9a025403e804b1bd617940498685187a148c31f81fd221104ee330821b0605001e012813b000e09421c3d36510ee38ca0bcd0ad0ff2095405b400782760dcc97c845106fa0094049821b095618ac3218823006a4c5c0bc800712f21fe412a83f682f3024c485842f1c02171c0bc413b82760e1a1a5c27f1c2d04ee1b9813b0c865604700834a84cf099c4794007800e15e204fc0070b950036006809e81af003406b408f801a023a041c0070105059e006816688df003442041cf800e073a236c00d2b39119e00684fc800b00340024035801a00d2013c00d004d032e00680ca88b700342634457801a158a03dc00d00f50ea600683a888ab00349ee4451801a2f2a211c00d08450d2e003834a87c700341f143dd800e0f72225c0070979111600688de84af003412b443f801a11b221ec00710cd10ee00687f28853003440c415f801a057a20fc00d2aa10fee00683fa858b001c162430f801a0c3a20cc00d0ca1105e0068768881f003426040cf801a033a19ac00d0669))))) (q (q (q (ReplayFast.packedGroup 6 0x18e448883cb007a017401280a10c72001c1f3853b00fa124c2ca8b0d156210dc73183db1ca101f6050864300a2451c003863907ce571c488805d007a186c365960f0f4a0de4ac5859102ea361c05b4051800e0144aaf861900fa001c028805d00620094309861b0c86125424883630b2a05c404c825111f615dc19940998cba197c33e86610d5e2fec110809906fe094203ec0310c2618640bc8051000e557a028c07d03a600f400386190d961a3c8aa80a524ea214c41e8c2700a10296018825080fb190c0e9803d000e1864365868f00fa20f4a4b407d800e074c365868f0cbe198430c82c5291e186c018864300ba00f4012861300fa077444682790bd22c3454184dd082900f630c803d0c72028461d83e70a764c0c32180070166029497987e8816700f4050863907ce4c0c00386cb016631a41b840b3807a028429d865f0c3218e461d86cb050e4e6c61e40a1800e09b4a47403d84da001ca47826d000e184c30c86cb007a18cc19c807c807b186c01e80891216021c04dc26d000e00941cf85950b8e2bea01ec6190c26186c49c800704da4952003c007004a186c0448e3300020d6c22380a11fe2108c3218d1e800f026c05980070c36022401e80d5004a0454309861902020dd430d82e31c52190c1758343020e22f2059c09b000e184c30c803d030604041ba85b30986009430d860501660f140b7821305120cb418b83110186051415e80df038a103c28786c524561eb43c8877d07ae0fca06fc2890c360f1404484ed228e2c0c09186430a9502ce04d86130c3200f41ba8025016613b406f8317022e057c474914681bf184c30c810106ea1acc26180250c3627144e889d702b219641df89cb0efe53bca7682a50f46080c0eb8b091b9a054c0cc849f059a102432190bf13a902ce00386130c3200f40c18101098602cc4ec89db138a06ec520850e8167001c3098619007a060c0808375016628d44f282cb146d02ce0d686130c3200f40c18007098602cc523850f0f661bc407240b3817a06b404d8025022e0c5c3098619007a001c30d8089020216cc261815d01be27a4362933f21e648a405380b281bf130c3098619007a040404d8317035a0c440ae80bd0cfe00949598a1701be57040708a0d0dd60bac39a83472282064493b40df804a130c01e85b3000e026c0d680bd022e181405780df0dde1bac37987930e6a1df43ea8453235a0fcc1eb81f70bb502ce0fb81ff1c52190c17594b50b89026e3098619007a060c0808375004a186c04d89c7059e28044ef89f701664acc4ff40b3859e13b44fe80e52366196204dc6130c3200f40c1810106ea186c05981e114da293453181b3013629ac2768a69077e10ec226409b8c360784261809a8167001c30d80890c26186401e818302020dd42d98689098600943028113035602cc10a8219053a030c09982fd0a1e1b143d687910efa0d6ca1083f282670864276948902660efc72840b38356009408986130c3200f408083750986186c05984ed02d602ec09a8b3502ae02bc8d48172826b186c30c8613007a0dd40808025022613b40b58183026a19fc261852101ca1bac3768735222645040b9820302a605541838b0a826b2cdc2908b4a816706ac00386130c3200f40c181010986186c0598b4d158a143c05d87b30de249b2059c03d0c32184c1ba861b004a044c08085b3098604d40598377163904d608986c5015e073a059cac315ca23bc9378aff0dd60bac39a83470fb6064c0eb849a800f184c30c803d03060404012861b08e6001c059813509060bf40c78b4d15860ddc4778b1d250a2bfa09ac0070c32184c01e861b030602cc0808025138e0b3c50089ff2566277a059c0070c26186401e818306ea186c2768135138e0b3c50089f7016627f209ac473225604d20b5cac10a422af209ac00708e6184c30c803d03060dd430d816b034607845368a63026a1f5a0d1c02508f205ac3098619007a060c003861b09da11cc3598113061a071c0d1830503720ca20e3c6190c260dd4359861b16662c140dcd25b054a0e4c300848c8347039429086eb16862d2c3be83f524b505ae27680070c32184c01e83750c364d9458d8b1514be148418f415f943a05142908a2282bb28940a289e30d8a494a003c00701ab184c30c80d5007904d61688f51040903560c1815c800f11cc3098619007a060c08086b3004a0354ae48111000e10d409a40078c26186401e80d52b92009408884730c361acc49c8689000e37640004107820e09bc9c28455034503560128117007a11cc94286130c32040430d94b501120d52068c32f08ea120c50a403d8cfe009430d86cb0d76242c29d862b007a451c04480d11f8a38a408f81170221034633f890b007a451c36586bb0c5621d401286190c36035408f81110622024416a80d081ab186c01e80890d9619fc12586190d7618a429d8875004a184c06a815f138e0b7452d40d5851a09dc06a415f9216451c29d815f022639720afc2cf140227fc120880f13bd044627a84750906275206ac2691c39026e21d8814807b186433f86cb0c36024401e867f0d961aec315853b1216009430d8a6701aa2a0c23a809b1f89035630d867f0d961aec315803d14ce017430c853b1216009427694f701363f143a78e2908ae11e484c8431138e02bc6d6405d8c36022201ec6190cfe) (ReplayFast.packedGroup 6 0x5940f180bb048205e20f1c0ab001a0464360815b02ca06ec93686f10f661bd400f41cb825a01420d0c15b0156061600f84831a8905660298086829b102422c40b188221d9c1af840d08161c6a055c14d01620b44055414d829a02c4168815905fa159400686d70c5a2d3c35f8241158654043278b2b00a610ca0a6c2fd036627fa058c15905fa02c400081a10062072c17e818503a605346a741cb93fe072603983e5184506860ac82fd13fe09040e441858162056417e818513fe06840e4cac311de0bac57f41a18482061601680b0829b01cc4ff40ab806202ac4ff40ef808e346a055c2fd1c2a01cc00bcd1b008e021a002c005228d004e233831d08510016ae7808722561244002836501560d8c0098531002d0016895800d05da190c3e98465000a024c04484f7029a43fc25380ee829b021c1be82410436078c6f58d2b105a03d61ae800081df246c2fd81ec81b3068407a40a180a61932023c06b008e03bc1c880a119c21dbc39480d91c523dac7d740ef80d6011c029835b01de010c6c440ef80d6011c0c58eb481b301ac0c580d901de0e44050806b2442011a077c275005d0366023835b01b20802050c06b00a60bdc05040538e5607ac0298045075e07b407783e51f9503be0f58053075e07ca06cc35b077218fa03dc1c903963a6a02fc223078d016651980590a82083c5ee950900b303bc10a805f05d22cbc1078bdd049a025c06c8ba3101a1d84388807b08e655a454f805909860fe40c292a880bf093404b80d9174620343b086f3036603bc8788bc9010e1d6439a875d0e922da4096841b15c2017c25187e31a49036603d8473041e44ac5ee407b81b201ec06c821705da2cbc1268097153e053437f873504822b8405d90fb05d62da210bc0d9049a025c5d186c7040d085606c807a841f03bc5198097049a06ec9bd93bb04d61ec40c4870302922f4c0898a9e840f06d41a0875d0e061fd4a89407da5720f1a001c00300f9023e001808e81af000c06b40978006025a102c003091100160018004803f000c00f40278006009a0eec0031491073e0018444838f000c4b041c3800629d20dcc00307f506b6001830e8357000c20041a38006505a093c003024d06760018a50832b000c542419180062dd20c7c0030659060e0018a6c8303000c163417980062b120bbc00313d505d60018a3682e7000c5594171800608920b5c00304390596001821482bf000c0bb415d80062a4a0adc003140105660018b4c82ab000c5e14153800629120a8c003141d04ee00189da826b000c5df413380060592094c00302b5047e00181508233000c5a8411780062bc208ac00314ad044600188fe820f000c513410580062ee207dc003149503e60018bc681d3000c5fe40e58006300206fc00316ed03560018af481a30bc498940cd857604ea061cd070ce202de6cb8743097d02ce03c814480eb01d443540a589c214fa050c4a1008d027605c80e0807f00fc11f409b874a019c0fe81f119fa0f5c67c40999a4a07f47fa4081940601cc191407da702094203dc0871a35011e0f68d1b2b6a346c023890e80eb15d40ff88c480bb096408c40518dde1bac3a48735083500f6a81808926ca12540c586d5007a01447a8830104b61934a58819d040a189c00380af2bc213dc07c805d06fa0dcc1dd83ad112d01766be8d75122a10b42538d7a80a300f40449365092a1b5401882d100a213dc07c805d00ea2204ac64075892a00b41dd405d8c8e39943108607026e2a545148bbb015e394c23c84071afa0ecc1d3921280a312540038f4e809b003427b403d8daa201c42c8007092a0bbc01690bf11a231fa018c03d063e000c58f803113e602f493786f30faa2e5a018cb15006201345438495163227cc58b9365011211e472e404d807a0cd458e84df00062c7c2cf80fd0c0a0c7c8da85510ff61ecc37887b10f321c0c3ad85b70b6a1a7c4f986c5006222844528073214e49bc05480ad031202e40268b190926081c56882ee809b11f40a4923108b900f60068b2080632c4c0018b1f0b0627cc18f8b1300ea000c58f831f001a2c842cf839d14bd009605388528047167c26983ea804302f4601400d800e0034010802300f6239a010c093000e238474b800701261a4406588e10cba0034472944b0fda1b2c3d482e900420da442c809d21fe0dcc20f83a08043003400380e9001a001c04988e10d22239432d865d1d2e350404980810196088484d804d11550036003800d03161fb499a84950cc5003600680070d960da2006c007043e238474b8007043e1a44043800d000e227410f88e10cba2a2487c80cc801b1244003889d015610845584007800e014403e809900420144003861b007a01f413695c7250a4c3c36d805d0062009430c86cb0d1e026c1cf800d117a044407d80d0801b047c3fb883d001a309c1f1402180a2001c010865f060502668aa83028043184c01092390026109c30c8129000e014403e86db00ba00f4012861b0132119c0c08cb30829026602880070c3601f413695c7250a4c3c02e825480430144003861b00fa09b4ae39285261e0174365868f04aa1974028807d250a001c36d805d007a009430c861b08ce0084209804f1c0204142f0927480fb014400386130c3218e432180a107ce30ec1c49147032a01f41c281c280fb028429d865d00a2)) (q (ReplayFast.packedGroup 6 0x1ecc378806d072202b40008085a5a21eb43d0865507b20f9424e91e518a6023421c824e807b000c0108127007a1994000850d0f5a1ecc3d086f10f7e02940b580f9026a06ec03b808501c20f640c391e4814b538c2cf83e5026e021603b80dc807b00440018021007a083a037c5810b3a176a01ec3d3012e074c2cf84ef20e1000e0108011000601bc01e816b078e507c26f913d0b3e1ebcb18877b2b96098a01ec3c7007a01cc010806f0006049c0088167020e287496487af0ef6137c2cf95ca80df00f409b80731451000e01e806f000605ea037c07307a900f6008806f007a074c0ae80a5152900f60428021024e06ec28a87b30de20374053803c810b04dc0088021010a05ac0e980a58b3e41ac0298d4e810b05ac12f85830b3e137ca3f406f80de000e09b816b004243ac001836a80df0084093801880430044037813d010a2e7c0aa800d178a160c03b8020810b0044042800d17890216008815500de021409e8ba9017a02940a58a2500e649bc94a86ef0dd61bb41b687030e6a444c01384e90182044c5888bb717021b841139587000612dc0cc94510fcd02960a5813d092628940138bb700e649bc91180c0810b01bc0088155027a02140068bc51b96027635f859f09d60272042c011027a02140398a24810b00440068bc500de052c09e802709d22894089808516be05b40968147033e1bfc5c087350e8e106c5f18ada810b00345e2808501e22eda042c11309d2052c06086ff0e021e543d0911301c62c445de87ff170101be0088a90807b00440e98087021243da00cc1bb0149004600c8011007a097c0398a1a807b01dc0594019801a004400c803d0b06059402c403d8022021c6a640218b3e0e7200ec3c7045e088c89c8f788033007c00880f5012d0046008800d09ee540a008c01d001a18ac0c5825b10b200b4008861d007a02240374011803a003424a88590c56096c36a8019002211a420e84cf0c3e30dc08182e90cce11040c985e08023003400e8a8700420044315825b10b20f34016818b1a0e071c04d83c7007a11b430a822102020e040e84021803a008424a8019010a0eea037d365038e01ba010d0a910b1006600e8495001e00641c1819a803b003400e816b020e057407c810500e602bc275801f022611e406d80030329007621f800d02de007409b8a95177601cc0578d950dde1c0c01081c7018304bc0898479029100860c58d4f0956011200ec16f0daa10fc24a818b0b3e0f1c0108141018201ac0bc82630ba2146c00e844f095a30dc11e84791df505e60bd84eb0b3e1afc0bc40c182de05ec275859f078e1afc24a80c104c605e62dc85dd0f9e1ef43c29381058503060bd83c70daa10fc2e892b90a360074227836d095a08f461b887508f2030423881a505b2482a010c59f031601cc0108a8d20d611e454540218b3e1afc057846b09d6365401086ed0de61dec3ea83eb0bba0ef42d9844f27022dea0b7c6d5087e00340188a29139a02bc23583c70042284450e866b0ba2128c00e8c3682cb021c2cf80be82c70dec03e415b90a60f1a076c34501d9055e1cb89b6828b0aac13e802882470a8c5044119855209e4014404198a2231c020410d8b0633aa075c295055e00a2055c1a9005102762a187d50fde475a040d263004500c60188081038a0274055408181020034130893501570204091816f021a051204ec08102460cec00682610caa063c35f816f02ae0f3c4818ad7037e00a4120818f042616ec04e816f0dae06e440382490b06497204ec081024605bc26b80308103063c00682610102084c0b7809d038a00140a2831b0b3e480a04ec18f001a098435f8081042616ec0b783cf0fc21eb43d987350f7e02ac07582bd02c619ac183820302322ad487e8229035e07dc12481f5013904660c782130b76076411440eb8fc21ebc3de91130f5a1d342718657062a1c2c91f8b1122a6307401440ab82de48540a24081806202040e280ab27020af2055c16f062a0cec0c78005028a10fc272408182de48541208144806300341304029810200c4002802881030204075885d02b502063b086f3066e003413680eb0102056c055807305ca03bc6ca802d14de167c6a740eb82b60204006811903060c6c0b287610e2202bc075801e82cb003408c818306361b0ca7d808082b70034501815b010242444e340ab810200340558119012e1b0c03b815b05ca081c242801e815702ac04086c708ce544c0c4800d02ca08140ee81c3090a25920b2c08708ce02fe1368d4e81570b94006826d08ce021c1028d4e810307841958029000a00c416781b502ca0034191831b09c900a6040832b00520f1c0408034813b0bac0774029862602ac1208031239e00340148081926e02ac0bc809d006206f489e87b90ec602040f091cf001a2174386409d813a02041208a4c813b02ac26c81790b7602ac006809d06460b3c0db875a813b05e405586c50376494a040c00d0156137404081790b7606c489e87b30f7e1ebc88986c5013a0c8c04482cf078a177c2ee84831c6619c43c883e5071649cc0ff88b0813b02ac040880f02f1020604e800d048200c405581b102f2137489e87b90ec6078c8e791f10e1a020405f41e3806247c4191409d853a027403989de813b05e405584dd053a02fc4ef406d80da02720d0c2b30906489a0bcc1a10062) (q (ReplayFast.packedGroup 6 0x16c14b805d80e207f430b405b802e34aa020c035078d003e01488a3057614ac02d804101fe1d04007826680b700349354051837200f61e39147002e00de006805c805f21a466a4007800e234200ec8531a09005e0848017010e05641ff4017805e021c2558017055e01840ac8087031600bc13a8051002e0b6c7a594c91c0a00f433885170f19005e028802f002e35040924017810e05640c5855900a212ac01b802f04ea01ac7e387270e4a1bec3a9805b1fea392481f90331b8200740b48337064a19d481c806f002e04644f8902d2bca2332037c2a301ae3e6c8d28f7880b700bc04384ab00d601ba028c02f04ea021c0ac818b072212ac035805b00a201be0fd801700c3035c1f1405ba44201440f880c5088e245a028d2210d6e111c0bf402f8052014402d8061005e079a030c02f00b600a4463807e80b700a40ac83c900d6016c19c92b700de00b403f829704fe01849428e6c80df005c148826480b700bc028802900d6016c00b81fb182d016e02880290792154c1ab805b052e0a1202dc34b1c6501460148087079212ac035835b00a20a2c14b827f002e00b41b08343005e231c02d80610bca036497c83e300db056404382fb05f21aec0d3816104660e3c278406180da364202dc08703160f241ab8d7107ca3882028c35b010e062c2558d20807b1d4481f403185a20f1c04f81ac80230f1c008803100020144168800d05da190c1758029011200f40c8801f064e0d6407481c101bd01460088159001a142c02e40118062142c1e38051078e00c4285801100520bb40ce8fc4802300441e3800d01f61b5c0188001007a005c09d831d250a45546898d26807b003407d81530a160bac0a888fd0e961ed40ce83cf279e007a008c3c70062142c02d801102e20034028812f02523f14176803d0051016e1e3803100020f3c2858073001a014400b82eb00ed014636b82d10a6a4a140f2819d29c100c60188051030a000a028c061006200041e7800d172a01bc02d82ed0052014403bc22d0de21ecc0e5850101bd01be36b862b05a2193a030c03100020f3c2398493003e025c03c8d4500060034030806f05ba04cc06f80bb0d8208aa037c00d0002005c176864300520224193812901be072c1164061879e00c4249809700c201e400682eb025243349d5801704a64e84171815f0bb20c2401487ff030101862398001045a02ec6a2822b0dd6000c34c873505d61692028c12900a204ca02dc62b00c2193a028c12d007b4c9c00f4031878e00c404b803d02ea124c00083cf001a2e5407d815119161cec3da85008063000401880bb079e009407086f10f660f1c19b800d01f636643db403d8c560004249910106f65614568812b032605441e3803101760f3c00686d7220a191c16882ed00a2234494b401984820002004c6d700b605640cb4001878e01ec002800d0002035401e8af30fe22962000c3c7000a01ec000817713d2167c1e781df0eb61fec26f869f0f6203f43a48605112a27844e287f12562062415c400180120f1c002807b00e6000400c800d14aa02740378077005206a40dc8acb05ba03ba004c07b00e600642cf81b3078e1d6c3fd84df0fe24294004869f0d3a1ec407e80ad0152062405c85050e92181444a884d149e0b7415b81a1039a15aa00cc3c7000a045c36080190229000603d8073078e00140438001017e0f842cf83e509ce045a03dc3c70062001414783cf00f60f1c0068299000a0a3c08f859f0eb61fec26f80fd0d3e1a743d887b30c0a14143a487bf29c6091444a82b1025a0b7415b80ef05060bb4014407b878e0034002828f079e00c408f803d0b3e1d6c34f87fb09be03f43d887b30c0a1d243df88950bb60ac409682b880df2bcc037809c80ef2b3c18a8a5480e337f470781ef19a101be579831d14a901b60f88e02807b0a6403989ec8037006c24a803c80af4b4c02b401b803600f600684f880370bdc087803d016a006c04482a70126001400682f700b2019420f815a80cb030c69540618dae0f1a022d14d03d100f62489011092a329ca4b8495007a146404481b905d201843538211046208cc431890500ca585c0d3403d892a00f40498af9071a14b41b387e8807b086c03081b9011100ee11794968073231c6bb402580ee01e4018402184220652008c03108fa05c2001c02100060094010800d000600440e98d8b09f200e40518bb4804b007c2418106800700340014023842232fa001c021024e0044001803b082e14343d987bf0f5e1dec09b811d011a074c2cf85dd078e16cc2dc826301a60ef407b8023004a2c0201dc00300762f040468021259200f41e18045175601f40b18bb506da05345dd4045a5921ecc37880bd24de28a201dc00300421a1c04680210006004401d81bb024e4b2491e8ad90f661efc3ad8b970b662e9c02280a7214e288a022c1d301a603dc110403b811a008496487b30f7e01bc0dd86f100da1ebc3bd87ad0f42049c01e83910022074c3ad8b970b3e16cc2da85b701fa0f1c038807b11da0004022803b010901ee2cf92c90f5e1dec3d687a10722020405480ad01a60ef424e823b06a202c421c88f080e3167c0dd875b0b6e16d4053821b0046032485283ed00f60d3c1e0818700e202c48cc408d807a000c010812701f204d40d5802102d6044404690a7020d023601081bb25a2) (ReplayFast.packedGroup 5 0x1a417488d8801700a46a0802900160a8400d821b01ae341c402801f0482005200fc0d71a56043c1e38211001a0084001401b8016107c1104015801e0f7c7498c2c8017003c014800b0436035c4028d0702120f94a53400b801e002c014822100360a8c00a8559002e0df41b98095294e341c29280c705e6007c04d8d072bbe0f84681401f801e529c019839502fa0d7c3b3873f00c60dba00dc00f000600a400582a3002a15641ca801705a2186c00d8ced19ce33646608cdd01e6111c37e801f0392073a00dc2a30c36003c067958d07a201347634017801e3aea00ac00b0ace0632005c0150016349200ac00f021200541dd82568017003c01482ad19da33ac6738cc119de335c22486710b0e0eac305857f0fb21f743ef872d10861bec3aa8ce50016088c1e3833705ce0344190400b8b0e0004106820b0f16090400593570005003e00780930081003e00b8023001e018402e805b1fe9005e01780450046468c1498c390e3e1cb400b949700c20144027801b083e005c011802f234601d2028c00f0446214c11783b90762022c033867704123dfa027c017121a525c1e39147104a04e402740458046003c08c402f8046003c0a2402380d600a4011802f001e190c156801b001a0ba4176815b011e01241dc83b1120a0df4a1d8403188e0112017c01724e9008e0358029021201bc01180170ff200ba011c2ed001a06e417482d1213a000c00b837d087e07a48ce853700a20d4c04b805902361f8c18d881321f2008c54b402f802e341ca4e87f72442111c04d83b9005d01be084806b0052088406b806e80d74d24035406fa93a005c68383e5100901ae007825c80b707e402d4061802e07ec0fe8d1a804300841b583770ab9017600b8d250516346a02dc27f1f0d00f602a82350245003e084800e804f033c69285c91a35003e0138041001e090401e4051802e026201ec0290126003c00b82ef057634ac14b87a7005e03fc9959097091d00be00b805c804f0144013804105420a8c16d800f0482000c00b80930ab209d416487250f760b44129805b003e1064a42875d0e9200bc910949d03ae448c23483b702620ad45b1402f874600f430540278082005c049855904ea0a84164805108e6003c12080030e4a1eec15182d1005e016c4918419003e009ca42849510b21d7412b8a2b0262430202dc10b10fe4e04989402785a221cc013402f85420a8c04982d1002e00942f4802f10b21094491801f0b0635ac6688d69180a355a017c47300b600bc139405b803e053c0134051802e010415d92748083005c219403d9a460e8c3388156801f0144044803d00a201040078029002e)))) (q (q (ReplayFast.packedGroup 4 0x6e0078021068a0d0c0058275000e00ac0298109044207541e48023003600d42c9817d2be656341d4402387920d142944021805a001a00dc3c901b250c415f806d25f10056006861e800f002c00380150c8609d4044801a803f039418e8172802b00549a4800a802b001c0058275001a005400d88810775006e0078d2b007209c405b81f7053637b200ac00f1a5622e406382810035001e0058275000e0054044801f019609d404783c705de08d424a822f0582076c0d3800d0c8a13cc258803e802b002c9a48015000e002c13a808f2266183404183ba800f002c13a80070112008400fc01f00aa08d411b80ec8043002c13a800701120bbc15d801f8c861832003c007002b0bac93e4007800e086c0058275078e003417782bb03b60eec007804b048e3aea003c00b04ea056c044800f05d642741db8ebb068a0d0c13a8015000e007c2fb803c803f003c45e842b0069005613a8def1d2e10145f980910199002e014800b02b20bb400a401b998207dc6f64015801e002c239802905a2000c00a801b0c860ba4006806500b20094675858301be03ec09492bb025a22dca8d86ff01ca1a5c3a38491056e03a41298349055a0db402b401b801e00541e3800b0052214c03482e9001a427466f809700b2167c7754015a4ea002c1e3802910a6) (ReplayFast.packedGroup 3 0x7c01081208027062c0028013092a00da009c18b000a347c001800d027e004c18c831713b9004e0c5800501d6017ca4b80231a3e000c00680130886427400b8026801f003c014401584ea0052000c03b0001007600e80008047214c00040218d5a00a200fc27510f1006e11192e8802f340401440138c3a00a2008c2110001003e1e48053078e0f8c2b492f3047200c2005c2df000500160038d55001a003c009801b001600140128d25021a007c120801080270034007800700b2002c13a80170026338a00dc00f001a002c00d8ebb001e000c012810d0345006e0068007001609d40734007800e014c00d81090085)) (q (ReplayFast.packedGroup 2 0x11c0298337000e099441a8143143e111c98e8124800f006400380ab0035002e001949700020064afb81090769001e0ea84b325e614dc1d440038316001a000c18b000a0004023800b031600140008047001a000c02f800f043600442e4801c8003062c00680050006017ca4b80011a3e008c0098049004e) (q (ReplayFast.packedGroup 1 0x6001800d008e001c000800904ca0a34682400d8006525c00080192bee0ed40068003000e159c08c85f70029003600180ea800f000c00580a10002) (ReplayFast.packedGroup 0 0x2021c21980930009000600082f70015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29633 : (runProg 6 (evenMask 217) (s29633,get4 s29633 0) p29633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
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
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h40 h76 h78 h82 h84 h86 h88 h94 h104 h106 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29633 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3980 u78 78),(R Z7723 u94 94),(R u1 Z3 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4976 u76 76),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z2027 u104 104),Z5870,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2958 113),(R Z7052 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z189 u76 76),Z4322,(R Z7837 u116 116),(R Z189 u76 76)⟩,⟨Z1294,(R Z5132 u78 78),Z1294,Z1294⟩,⟨Z2253,(R Z6558 u116 116),Z2253,Z2253⟩,⟨Z3211,(R Z7175 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z441 65),Z4542,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1494 u94 94),Z5521,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6774,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3433,(R Z7288 u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z728 15),Z4818,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1799,Z5659,Z1799,Z1799⟩,⟨(R u20 Z2660 20),Z6899,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3684,(R Z7487 u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4050 u76 76) u78 78),(R (R Z7750 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5006 u76 76),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R Z2130 u106 106),(R Z6019 u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3018,Z7105,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z238 65),Z4377,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1317,(R (R Z5165 u78 78) u106 106),Z1317,Z1317⟩,⟨Z2318,(R (R Z6651 u40 40) u104 104),Z2318,Z2318⟩,⟨(R u63 Z3244 63),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4658 u106 106),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R Z1522 u22 22),Z5541,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R Z2504 u104 104),(R Z6826 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3489,Z7324,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z751 79),(R Z4852 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1833,Z5714,Z1833,Z1833⟩,⟨(R Z2775 u22 22),Z6927,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3733,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4106 u76 76),(R Z7767 u116 116),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5041 u76 76) u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2148,(R (R Z6190 u82 82) u94 94),Z2148,Z2148⟩,⟨(R u124 Z3110 124),(R (R Z7130 u40 40) u104 104),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u15 Z317 15),Z4424,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1375,Z5426,Z1375,Z1375⟩,⟨Z2347,(R Z6731 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3267 63),(R (R (R Z7245 u82 82) u94 94) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z580,(R Z4736 u76 76),Z580,Z580⟩,⟨(R Z1631 u24 24),(R Z5571 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2535 113),Z6855,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3557,(R Z7352 u94 94),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z793 79),Z4897,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1880 38),Z5746,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u63 Z2826 63),(R Z6998 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3792,(R (R Z7660 u40 40) u104 104),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4152 u78 78),(R (R (R Z7820 u40 40) u104 104) u116 116),(R u65 Z127 65)⟩,⟨Z1262,(R Z5105 u78 78),Z1262,Z1262⟩,⟨Z2217,(R Z6283 u116 116),Z2217,Z2217⟩,⟨(R u127 Z3154 127),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4482,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1406,Z5472,Z1406,Z1406⟩,⟨(R u38 Z2363 38),(R Z6756 u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3320,(R Z7270 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z659 79),(R Z4758 u78 78),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1754,Z5605,Z1754,Z1754⟩,⟨(R u49 Z2551 49),Z6877,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3618,Z7388,Z3618,Z3618⟩⟩,⟨⟨Z963,(R Z4953 u76 76),Z963,Z963⟩,⟨(R u38 Z1941 38),(R Z5817 u106 106),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7028 u116 116),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3854,(R Z7692 u94 94),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3996,(R Z7729 u94 94),(R u1 Z9 1)⟩,⟨(R Z1044 u22 22),(R Z4981 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2084,Z5978,Z2084,Z2084⟩,⟨(R Z2987 u60 60),Z7062,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4332,(R Z7846 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨Z1298,(R Z5138 u78 78),Z1298,Z1298⟩,⟨(R Z2263 u60 60),(R (R Z6603 u40 40) u104 104),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3220,(R Z7180 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z450 65),Z4560,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1499,Z5526,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6778,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3451,(R Z7292 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z735 15),Z4822,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1813,Z5669,Z1813,Z1813⟩,⟨(R u49 Z2719 49),(R Z6905 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3699,Z7577,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4066 u76 76),Z7754,(R u65 Z32 65)⟩,⟨(R Z1151 u24 24),(R Z5011 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2135,Z6064,Z2135,Z2135⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z7111 u40 40) u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u38 Z251 38),Z4382,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5175 u78 78) u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2327,(R Z6702 u116 116),Z2327,Z2327⟩,⟨(R u127 Z3250 127),(R Z7226 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4672 u106 106),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5546,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),(R Z6835 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3496,Z7331,Z3496,Z3496⟩⟩,⟨⟨Z758,Z4856,Z758,Z758⟩,⟨Z1846,Z5728,Z1846,Z1846⟩,⟨Z2790,(R (R Z6964 u40 40) u104 104),Z2790,Z2790⟩,⟨Z3741,Z7626,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4120 u76 76),(R (R Z7781 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5053 u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2152,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2152,Z2152⟩,⟨(R u124 (R Z3119 u116 116) 124),(R Z7134 u116 116),(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4444 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1389,(R Z5436 u106 106),Z1389,Z1389⟩,⟨Z2351,(R (R Z6741 u40 40) u104 104),Z2351,Z2351⟩,⟨(R u63 Z3274 63),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z587,(R Z4740 u76 76),Z587,Z587⟩,⟨Z1659,Z5577,Z1659,Z1659⟩,⟨(R u113 Z2539 113),(R (R Z6864 u40 40) u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3575,Z7360,Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4908 u76 76) u78 78),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1913,Z5767,Z1913,Z1913⟩,⟨(R u127 Z2846 127),(R (R Z7009 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3814,(R (R (R Z7670 u40 40) u104 104) u116 116),Z3814,Z3814⟩⟩⟩,⟨⟨⟨Z139,(R Z4170 u78 78),(R (R (R Z7824 u40 40) u104 104) u116 116),Z139⟩,⟨Z1280,(R Z5110 u78 78),Z1280,Z1280⟩,⟨Z2236,Z6410,Z2236,Z2236⟩,⟨(R u127 Z3165 127),Z7159,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4510,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u124 Z1424 124),(R Z5489 u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2367,(R Z6760 u82 82),Z2367,Z2367⟩,⟨Z3378,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z688,(R Z4767 u78 78),Z688,Z688⟩,⟨(R Z1762 u106 106),Z5616,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6881 u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3633,(R Z7392 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R Z967 u84 84),(R Z4962 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z5839 u106 106),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨Z2912,(R Z7034 u116 116),Z2912,Z2912⟩,⟨Z3874,(R (R (R Z7698 u40 40) u94 94) u104 104),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4006,Z7736,(R u65 Z20 65)⟩,⟨(R u86 Z1051 86),(R Z4991 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2102,Z5994,Z2102,Z2102⟩,⟨(R Z2991 u60 60),Z7066,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R u1 Z213 1),Z4354,(R Z7852 u116 116),(R u1 Z213 1)⟩,⟨Z1302,(R Z5144 u78 78),Z1302,Z1302⟩,⟨(R u124 Z2274 124),(R (R Z6635 u40 40) u104 104),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3228 u94 94),(R Z7184 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z471,Z4576,Z471,Z471⟩,⟨Z1506,Z5531,Z1506,Z1506⟩,⟨Z2477,Z6813,Z2477,Z2477⟩,⟨Z3456,Z7299,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z742 79),(R Z4831 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1818,(R Z5690 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2738 113),(R (R Z6914 u82 82) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3708,(R Z7584 u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4078 u76 76),Z7759,(R u1 Z37 1)⟩,⟨(R u88 Z1158 88),(R Z5018 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2140,Z6096,Z2140,Z2140⟩,⟨(R u127 Z3057 127),(R Z7118 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4404,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1341,(R Z5186 u78 78),Z1341,Z1341⟩,⟨Z2331,Z6719,Z2331,Z2331⟩,⟨(R u127 Z3256 127),(R Z7233 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4690,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5559 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),(R (R Z6841 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3522,Z7338,Z3522,Z3522⟩⟩,⟨⟨(R u15 Z762 15),Z4867,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5734 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2800 u102 102),(R (R (R Z6985 u40 40) u94 94) u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3760,(R Z7639 u94 94),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z88,(R Z4134 u78 78),(R (R Z7799 u40 40) u104 104),Z88⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5092 u78 78),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2156,(R Z6214 u82 82),Z2156,Z2156⟩,⟨(R u124 (R Z3123 u116 116) 124),(R (R Z7145 u40 40) u104 104),(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩⟩,⟨⟨(R u79 Z344 79),Z4456,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1394,Z5454,Z1394,Z1394⟩,⟨Z2355,(R Z6745 u116 116),Z2355,Z2355⟩,⟨(R u127 Z3294 127),(R (R Z7254 u82 82) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z591,(R Z4745 u76 76),Z591,Z591⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5585,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2543 49),(R (R Z6868 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3601,Z7375,Z3601,Z3601⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4913 u76 76) u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1922 u102 102),(R Z5771 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2852 127),(R (R Z7016 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3829,Z7674,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z4178 u78 78),(R (R Z7828 u40 40) u104 104),(R u20 Z153 20)⟩,⟨Z1286,(R Z5115 u78 78),Z1286,Z1286⟩,⟨Z2241,(R (R Z6467 u40 40) u104 104),Z2241,Z2241⟩,⟨Z3195,(R Z7164 u116 116),Z3195,Z3195⟩⟩,⟨⟨Z406,(R Z4525 u106 106),Z406,Z406⟩,⟨Z1447,Z5503,Z1447,Z1447⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),Z6764,(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,⟨Z3395,(R Z7279 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z692,(R Z4806 u106 106),Z692,Z692⟩,⟨Z1786,(R Z5635 u106 106),Z1786,Z1786⟩,⟨Z2619,Z6888,Z2619,Z2619⟩,⟨Z3642,(R Z7434 u94 94),Z3642,Z3642⟩⟩,⟨⟨(R u20 Z974 20),(R Z4967 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1998 u40 40),(R Z5844 u106 106),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2940 113),(R (R Z7042 u82 82) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3879,(R (R (R Z7713 u40 40) u94 94) u104 104),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4034,(R Z7745 u116 116),(R u65 Z24 65)⟩,⟨Z1075,(R Z5001 u76 76),Z1075,Z1075⟩,⟨Z2108,Z6007,Z2108,Z2108⟩,⟨(R u124 Z3002 124),(R (R Z7100 u40 40) u104 104),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4366,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1306,(R (R Z5150 u78 78) u106 106),Z1306,Z1306⟩,⟨Z2295,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2295,Z2295⟩,⟨(R u63 Z3234 63),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z480,Z4640,Z480,Z480⟩,⟨Z1513,Z5536,Z1513,Z1513⟩,⟨Z2493,Z6820,Z2493,Z2493⟩,⟨Z3464,Z7305,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z747 79),Z4846,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1826,Z5706,Z1826,Z1826⟩,⟨(R u113 Z2745 113),(R Z6921 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3719,Z7592,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4096 u76 76) u106 106),(R Z7763 u116 116),(R u1 Z41 1)⟩,⟨(R u88 Z1165 88),(R (R Z5036 u76 76) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2144,(R Z6174 u82 82),Z2144,Z2144⟩,⟨(R u124 Z3100 124),(R Z7124 u94 94),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u15 Z305 15),Z4412,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1366,Z5420,Z1366,Z1366⟩,⟨Z2342,Z6726,Z2342,Z2342⟩,⟨(R u127 Z3261 127),(R (R Z7238 u82 82) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4712,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1627 u24 24),(R Z5566 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2531 113),Z6846,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3540,(R Z7348 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z766 15),(R Z4885 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5740,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u63 Z2814 63),(R (R Z6994 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3764,Z7646,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4142 u78 78),Z7810,(R u65 Z116 65)⟩,⟨Z1248,(R Z5101 u78 78),Z1248,Z1248⟩,⟨Z2210,(R Z6226 u82 82),Z2210,Z2210⟩,⟨(R u63 Z3140 63),Z7150,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4468,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u20 Z1399 20),Z5459,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u38 Z2359 38),(R Z6751 u82 82),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3298 127),(R (R Z7262 u82 82) u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4750 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5594,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),Z6873,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3614,(R (R Z7381 u40 40) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z4917 u76 76) u78 78),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u38 Z1931 38),Z5780,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2880 u40 40),(R (R Z7020 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3842,(R Z7682 u116 116),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4314,(R (R Z7832 u40 40) u104 104),(R u20 Z161 20)⟩,⟨Z1290,(R Z5126 u78 78),Z1290,Z1290⟩,⟨Z2246,(R (R Z6522 u94 94) u116 116),Z2246,Z2246⟩,⟨Z3200,(R Z7170 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z426 1),Z4536,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1490,Z5510,Z1490,Z1490⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),Z6769,(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨Z3417,(R (R Z7284 u82 82) u116 116),Z3417,Z3417⟩⟩,⟨⟨Z696,Z4813,Z696,Z696⟩,⟨Z1791,Z5653,Z1791,Z1791⟩,⟨(R u113 Z2635 113),(R (R Z6894 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3661,(R Z7450 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u20 Z984 20),(R (R Z4972 u76 76) u106 106),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2016,(R Z5851 u106 106),Z2016,Z2016⟩,⟨(R u113 Z2952 113),(R Z7048 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3959,(R (R (R Z7717 u40 40) u94 94) u104 104),Z3959,Z3959⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3990,(R (R Z7724 u94 94) u116 116),(R u1 Z4 1)⟩,⟨Z1023,(R Z4978 u76 76),Z1023,Z1023⟩,⟨(R Z2028 u104 104),Z5958,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2961,Z7055,Z2961,Z2961⟩⟩,⟨⟨(R Z190 u84 84),Z4324,Z7839,(R Z190 u84 84)⟩,⟨Z1295,(R Z5134 u78 78),Z1295,Z1295⟩,⟨Z2255,Z6564,Z2255,Z2255⟩,⟨Z3214,(R Z7176 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z446 65),Z4544,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1495 u94 94),Z5522,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6775,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3434,(R Z7289 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z730 15),(R Z4819 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1800,Z5660,Z1800,Z1800⟩,⟨(R u20 Z2666 20),Z6900,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3686,(R Z7567 u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4052 u76 76) u78 78),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u65 Z29 65)⟩,⟨Z1129,(R Z5007 u76 76),Z1129,Z1129⟩,⟨(R Z2131 u106 106),Z6022,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3036 63),Z7106,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4378,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1318,(R (R Z5172 u78 78) u106 106),Z1318,Z1318⟩,⟨Z2319,(R Z6662 u116 116),Z2319,Z2319⟩,⟨(R u63 Z3247 63),(R Z7222 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z4660 u106 106),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R Z1525 u22 22),Z5543,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2505 u104 104),(R Z6829 u94 94),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3491,(R (R Z7325 u40 40) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z752 79),Z4853,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1834,Z5716,Z1834,Z1834⟩,⟨Z2781,Z6928,Z2781,Z2781⟩,⟨Z3735,(R (R Z7617 u40 40) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4108 u76 76),(R (R Z7769 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5043 u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2149,(R Z6194 u82 82),Z2149,Z2149⟩,⟨(R u124 Z3113 124),Z7131,(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u15 Z320 15),Z4426,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1376,Z5427,Z1376,Z1376⟩,⟨Z2348,Z6732,Z2348,Z2348⟩,⟨(R u63 Z3268 63),(R (R Z7247 u82 82) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z581,(R Z4737 u76 76),Z581,Z581⟩,⟨(R u88 Z1649 88),Z5572,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2536 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3559,(R (R Z7355 u40 40) u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z794 79),Z4902,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1886,Z5747,Z1886,Z1886⟩,⟨(R u127 Z2834 127),Z6999,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3794,(R (R Z7667 u40 40) u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4162 u78 78) u106 106),(R (R Z7821 u40 40) u104 104),(R u65 Z128 65)⟩,⟨Z1267,(R Z5107 u78 78),Z1267,Z1267⟩,⟨Z2219,(R (R Z6323 u40 40) u104 104),Z2219,Z2219⟩,⟨(R u127 Z3162 127),(R (R Z7156 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4486 u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u20 Z1408 20),(R Z5481 u106 106),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2364,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2364,Z2364⟩,⟨Z3324,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4761 u78 78) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5610 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2572 113),(R Z6878 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3619,(R Z7389 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R Z964 u84 84),(R Z4955 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1942 38),(R Z5818 u106 106),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u88 Z2889 88),Z7029,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3861,(R Z7693 u94 94),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3998,(R (R Z7730 u94 94) u116 116),(R u1 Z12 1)⟩,⟨(R Z1045 u22 22),(R (R Z4984 u76 76) u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2089,Z5982,Z2089,Z2089⟩,⟨(R Z2988 u60 60),Z7063,(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨Z194,(R Z4342 u106 106),(R Z7847 u116 116),Z194⟩,⟨Z1299,(R (R Z5141 u78 78) u106 106),Z1299,Z1299⟩,⟨Z2264,(R (R Z6604 u40 40) u104 104),Z2264,Z2264⟩,⟨(R Z3225 u94 94),(R (R (R Z7181 u40 40) u82 82) u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4564 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1501,Z5527,Z1501,Z1501⟩,⟨Z2454,(R (R Z6786 u40 40) u104 104),Z2454,Z2454⟩,⟨Z3452,Z7294,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z737 15),Z4823,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1814,Z5671,Z1814,Z1814⟩,⟨(R u113 Z2727 113),(R (R Z6906 u82 82) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3703,(R Z7578 u94 94),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4068 u76 76),Z7755,(R u65 Z34 65)⟩,⟨(R Z1153 u24 24),(R (R Z5014 u76 76) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2137,(R (R Z6075 u40 40) u104 104),Z2137,Z2137⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7112,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u38 Z256 38),Z4384,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5177 u78 78) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2328,Z6713,Z2328,Z2328⟩,⟨(R u127 Z3252 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z512,Z4676,Z512,Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5547,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),(R (R Z6836 u94 94) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3510,(R Z7332 u94 94),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z759 15),Z4858,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1848,Z5731,Z1848,Z1848⟩,⟨(R u86 Z2792 86),(R (R Z6975 u40 40) u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3756,Z7629,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4130 u78 78),(R Z7788 u116 116),(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5055 u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2153,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2153,Z2153⟩,⟨(R u124 Z3120 124),Z7135,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4448,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1390,Z5439,Z1390,Z1390⟩,⟨Z2352,Z6742,Z2352,Z2352⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7251 u82 82),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z588,(R Z4741 u76 76),Z588,Z588⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5578,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2540 113),(R (R Z6865 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3578,Z7361,Z3578,Z3578⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4909 u76 76) u78 78),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1918 u102 102),(R Z5768 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2847 127),Z7011,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3823,(R (R Z7671 u40 40) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z141,(R Z4172 u78 78),(R (R Z7825 u40 40) u104 104),Z141⟩,⟨Z1282,(R Z5111 u78 78),Z1282,Z1282⟩,⟨Z2237,(R (R Z6423 u40 40) u104 104),Z2237,Z2237⟩,⟨(R u127 Z3166 127),(R Z7160 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4516,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u124 Z1427 124),(R Z5490 u106 106),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u38 Z2368 38),(R (R Z6761 u82 82) u116 116),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3392,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3392,Z3392⟩⟩,⟨⟨Z689,Z4799,Z689,Z689⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5632 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2594,(R Z6882 u116 116),Z2594,Z2594⟩,⟨Z3637,Z7394,Z3637,Z3637⟩⟩,⟨⟨Z969,(R Z4963 u76 76),Z969,Z969⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5840 u106 106),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u49 Z2920 49),(R Z7035 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3875,(R (R (R Z7705 u40 40) u94 94) u104 104),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4008,(R (R Z7741 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u86 Z1053 86),(R (R Z4995 u76 76) u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2104,Z5998,Z2104,Z2104⟩,⟨(R u124 Z2992 124),Z7067,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u65 Z221 65),Z4356,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1303,(R Z5145 u78 78),Z1303,Z1303⟩,⟨(R u124 Z2276 124),(R (R Z6638 u40 40) u104 104),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3229 u94 94),(R Z7186 u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z472,Z4580,Z472,Z472⟩,⟨Z1507,Z5532,Z1507,Z1507⟩,⟨(R Z2478 u40 40),(R Z6815 u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3458,(R (R Z7300 u40 40) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z743 79),Z4835,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1820,(R Z5692 u106 106),Z1820,Z1820⟩,⟨(R u113 Z2739 113),Z6917,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3710,(R (R Z7585 u94 94) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4080 u76 76),(R Z7760 u116 116),(R u1 Z38 1)⟩,⟨(R u88 Z1159 88),(R Z5020 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2141,(R Z6102 u82 82),Z2141,Z2141⟩,⟨(R u127 Z3061 127),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4406,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1343,(R Z5187 u78 78),Z1343,Z1343⟩,⟨Z2338,(R Z6720 u94 94),Z2338,Z2338⟩,⟨(R u127 Z3257 127),(R Z7234 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4696,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5560,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),Z6842,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3524,Z7339,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z763 15),(R Z4876 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1866 u104 104),(R Z5735 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2806,(R Z6987 u94 94),Z2806,Z2806⟩,⟨Z3761,(R (R Z7640 u94 94) u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4136 u78 78),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u1 Z92 1)⟩,⟨Z1235,(R (R Z5095 u78 78) u106 106),Z1235,Z1235⟩,⟨Z2162,(R Z6218 u82 82),Z2162,Z2162⟩,⟨Z3124,Z7146,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z346 79),Z4458,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1395,Z5456,Z1395,Z1395⟩,⟨(R u38 Z2356 38),Z6746,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7255 u82 82),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z618,(R Z4746 u76 76),Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5587,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2544 49),Z6869,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3602,(R (R Z7378 u40 40) u104 104),Z3602,Z3602⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4914 u76 76) u78 78) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,(R Z5773 u106 106),Z1923,Z1923⟩,⟨Z2855,(R (R Z7017 u40 40) u104 104),Z2855,Z2855⟩,⟨Z3830,Z7677,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4180 u78 78),(R (R Z7829 u40 40) u104 104),(R u20 Z158 20)⟩,⟨Z1287,(R Z5116 u78 78),Z1287,Z1287⟩,⟨Z2242,(R Z6482 u116 116),Z2242,Z2242⟩,⟨Z3196,Z7166,Z3196,Z3196⟩⟩,⟨⟨(R u1 Z414 1),(R Z4528 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1452,Z5505,Z1452,Z1452⟩,⟨(R (R Z2397 u78 78) u106 106),Z6766,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3397,(R (R Z7280 u82 82) u116 116),Z3397,Z3397⟩⟩,⟨⟨Z693,Z4809,Z693,Z693⟩,⟨Z1787,(R Z5637 u106 106),Z1787,Z1787⟩,⟨(R u113 Z2632 113),Z6889,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3644,(R (R Z7441 u94 94) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u20 Z978 20),(R Z4968 u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z2001 u40 40),(R Z5846 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2943 113),(R Z7043 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3880,(R (R (R Z7714 u40 40) u94 94) u104 104),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4036,Z7746,(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5002 u76 76),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2109,Z6010,Z2109,Z2109⟩,⟨(R u124 Z3004 124),Z7101,(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4370,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1307,(R Z5152 u78 78),Z1307,Z1307⟩,⟨Z2300,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2300,Z2300⟩,⟨(R u63 Z3237 63),(R Z7200 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z483,(R Z4652 u106 106),Z483,Z483⟩,⟨Z1516,Z5537,Z1516,Z1516⟩,⟨(R Z2501 u104 104),(R (R Z6822 u40 40) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3465,Z7306,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z748 79),Z4848,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1827,(R Z5710 u106 106),Z1827,Z1827⟩,⟨Z2753,Z6922,Z2753,Z2753⟩,⟨Z3726,(R Z7594 u116 116),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4098 u76 76),Z7764,(R u1 Z42 1)⟩,⟨Z1167,(R (R Z5037 u76 76) u106 106),Z1167,Z1167⟩,⟨Z2145,(R Z6182 u82 82),Z2145,Z2145⟩,⟨(R u124 Z3101 124),(R (R Z7125 u94 94) u116 116),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u15 Z308 15),Z4418,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1369,Z5421,Z1369,Z1369⟩,⟨Z2343,Z6727,Z2343,Z2343⟩,⟨(R u127 Z3263 127),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4718,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1628 u24 24),(R Z5567 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2532 113),Z6847,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3542,(R Z7349 u94 94),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z767 15),(R Z4886 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5742,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u63 Z2815 63),Z6995,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3765,Z7648,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4146 u78 78),Z7813,(R u65 Z117 65)⟩,⟨Z1257,(R Z5102 u78 78),Z1257,Z1257⟩,⟨Z2211,(R Z6230 u82 82),Z2211,Z2211⟩,⟨(R u127 Z3151 127),(R (R Z7152 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4470,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1400,Z5460,Z1400,Z1400⟩,⟨Z2360,(R (R Z6753 u82 82) u94 94),Z2360,Z2360⟩,⟨(R u127 Z3300 127),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4754 u78 78),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,Z5598,Z1712,Z1712⟩,⟨(R u49 Z2548 49),Z6874,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3615,(R (R Z7382 u40 40) u104 104),Z3615,Z3615⟩⟩,⟨⟨Z960,(R (R Z4918 u76 76) u78 78),Z960,Z960⟩,⟨(R u38 Z1932 38),Z5783,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7021 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3847,(R Z7689 u94 94),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z174,Z4316,Z7833,Z174⟩,⟨Z1291,(R Z5127 u78 78),Z1291,Z1291⟩,⟨Z2247,(R (R Z6542 u40 40) u104 104),Z2247,Z2247⟩,⟨Z3201,(R Z7171 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z434 65),Z4538,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1491,Z5511,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6770,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3418,(R Z7285 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z697,Z4814,Z697,Z697⟩,⟨Z1796,Z5655,Z1796,Z1796⟩,⟨(R u113 Z2636 113),Z6895,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3672,(R (R Z7469 u40 40) u104 104),Z3672,Z3672⟩⟩,⟨⟨(R u20 Z985 20),(R Z4973 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2022,Z5857,Z2022,Z2022⟩,⟨(R u113 Z2953 113),(R Z7049 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨(R Z3974 u76 76),(R Z7719 u94 94),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3992,(R Z7726 u94 94),(R u1 Z5 1)⟩,⟨Z1037,(R Z4979 u76 76),Z1037,Z1037⟩,⟨Z2029,(R Z5962 u82 82),Z2029,Z2029⟩,⟨Z2965,Z7058,Z2965,Z2965⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4326,(R Z7841 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1296,(R Z5135 u78 78),Z1296,Z1296⟩,⟨Z2257,(R (R Z6575 u40 40) u104 104),Z2257,Z2257⟩,⟨Z3215,(R (R Z7177 u82 82) u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z447 65),Z4550,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1496 u94 94),Z5524,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6776 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3436,(R (R Z7290 u82 82) u116 116),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z731 15),Z4820,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1808,Z5662,Z1808,Z1808⟩,⟨(R Z2668 u60 60),(R Z6901 u82 82),(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3688,(R (R Z7571 u40 40) u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4062 u76 76),(R (R Z7752 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z1141,(R Z5008 u76 76),Z1141,Z1141⟩,⟨(R Z2133 u106 106),Z6026,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3037 63),(R Z7107 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z244,Z4379,Z244,Z244⟩,⟨Z1324,(R (R Z5173 u78 78) u106 106),Z1324,Z1324⟩,⟨Z2321,(R Z6663 u116 116),Z2321,Z2321⟩,⟨(R u127 Z3248 127),(R Z7223 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4664 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1526 u22 22),(R Z5544 u106 106),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2510 49),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3493,Z7328,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z754 79),Z4854,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1838,(R Z5725 u106 106),Z1838,Z1838⟩,⟨(R u86 Z2783 86),(R Z6929 u116 116),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3737,Z7618,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4112 u76 76),(R (R Z7777 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5044 u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2150,(R Z6198 u82 82),Z2150,Z2150⟩,⟨(R u124 Z3116 124),Z7132,(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R u79 Z328 79),Z4428,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1381,Z5428,Z1381,Z1381⟩,⟨Z2349,(R Z6737 u94 94),Z2349,Z2349⟩,⟨(R u63 Z3272 63),(R Z7248 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z585,(R Z4738 u76 76),Z585,Z585⟩,⟨(R u88 Z1650 88),Z5573,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2537 113),Z6858,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3566,Z7356,Z3566,Z3566⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z4906 u76 76) u78 78),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1897,Z5749,Z1897,Z1897⟩,⟨(R u127 Z2837 127),Z7000,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3810,(R (R Z7668 u40 40) u104 104),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4164 u78 78) u106 106),(R (R Z7822 u40 40) u104 104),(R u65 Z129 65)⟩,⟨Z1273,(R (R Z5108 u78 78) u106 106),Z1273,Z1273⟩,⟨Z2224,(R Z6338 u116 116),Z2224,Z2224⟩,⟨(R u127 Z3163 127),(R (R Z7157 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4498,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u20 Z1411 20),Z5484,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u38 Z2365 38),(R Z6758 u82 82),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3325,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R Z669 u78 78),(R Z4764 u78 78),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5611,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2573 113),Z6879,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3620,Z7390,Z3620,Z3620⟩⟩,⟨⟨(R Z965 u84 84),(R Z4958 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z1943 38),(R Z5819 u106 106),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u88 Z2900 88),(R Z7031 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3866,(R (R Z7694 u94 94) u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4000,(R (R Z7731 u94 94) u116 116),(R u1 Z18 1)⟩,⟨(R Z1046 u22 22),(R Z4987 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2090,(R Z5986 u94 94),Z2090,Z2090⟩,⟨(R Z2989 u60 60),Z7064,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u1 Z199 1),Z4346,(R Z7849 u116 116),(R u1 Z199 1)⟩,⟨Z1300,(R Z5142 u78 78),Z1300,Z1300⟩,⟨(R Z2265 u60 60),(R Z6618 u116 116),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R Z3226 u94 94),(R Z7182 u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z455,Z4568,Z455,Z455⟩,⟨Z1503,Z5528,Z1503,Z1503⟩,⟨(R Z2475 u40 40),(R Z6790 u116 116),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3454,(R Z7296 u94 94),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z739 15),Z4825,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1815,(R Z5688 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2731 113),(R Z6907 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3704,(R (R (R Z7581 u40 40) u94 94) u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z35,(R Z4072 u76 76),(R Z7756 u116 116),Z35⟩,⟨(R Z1154 u24 24),(R Z5015 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2138,(R (R Z6076 u40 40) u104 104),Z2138,Z2138⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7114,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u38 Z260 38),(R Z4396 u106 106),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5179 u78 78),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2329,(R Z6714 u82 82),Z2329,Z2329⟩,⟨(R u127 Z3253 127),(R Z7228 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4680,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5548,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),(R Z6838 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3517,Z7333,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z760 15),(R Z4861 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1853,(R Z5732 u106 106),Z1853,Z1853⟩,⟨(R u86 Z2794 86),Z6976,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3758,(R Z7630 u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4131 u78 78),(R (R Z7797 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5088 u78 78),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2154,(R Z6210 u82 82),Z2154,Z2154⟩,⟨(R u124 (R Z3121 u116 116) 124),Z7136,(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4450,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1392,(R Z5447 u106 106),Z1392,Z1392⟩,⟨(R u38 Z2353 38),Z6743,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3292 127),(R Z7252 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z589,(R Z4743 u76 76),Z589,Z589⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5581,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,(R (R (R Z6866 u40 40) u104 104) u116 116),Z2541,Z2541⟩,⟨Z3589,(R (R Z7370 u40 40) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4910 u76 76) u78 78),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1919 u102 102),(R Z5769 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2849 127),Z7012,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3826,(R (R Z7672 u40 40) u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4174 u78 78),(R (R Z7826 u40 40) u104 104),(R u20 Z147 20)⟩,⟨Z1283,(R Z5112 u78 78),Z1283,Z1283⟩,⟨Z2238,(R Z6438 u116 116),Z2238,Z2238⟩,⟨Z3175,Z7162,Z3175,Z3175⟩⟩,⟨⟨(R u88 Z396 88),Z4521,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u124 Z1433 124),(R Z5491 u106 106),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2377,(R Z6762 u82 82),Z2377,Z2377⟩,⟨Z3393,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3393,Z3393⟩⟩,⟨⟨Z690,Z4800,Z690,Z690⟩,⟨Z1765,(R Z5633 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2597 49),(R Z6884 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3639,(R Z7395 u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u20 Z972 20),(R Z4965 u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5842 u106 106),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u49 Z2921 49),(R Z7037 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3877,(R Z7707 u94 94),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4012,Z7743,(R u65 Z22 65)⟩,⟨(R u86 Z1057 86),(R Z4996 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2105,(R (R Z6003 u40 40) u104 104),Z2105,Z2105⟩,⟨(R u124 Z2995 124),(R Z7096 u94 94),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u65 Z225 65),Z4358,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1304,(R Z5147 u78 78),Z1304,Z1304⟩,⟨(R u124 Z2285 124),(R (R Z6639 u40 40) u104 104),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u63 Z3232 63),(R Z7187 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z475,Z4588,Z475,Z475⟩,⟨Z1510,Z5534,Z1510,Z1510⟩,⟨(R Z2479 u40 40),(R Z6818 u94 94),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3460,Z7301,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z744 79),Z4838,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1821,Z5694,Z1821,Z1821⟩,⟨(R u113 Z2743 113),Z6919,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3716,(R Z7587 u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4084 u76 76),Z7761,(R u1 Z39 1)⟩,⟨(R u88 Z1161 88),(R Z5032 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2142,(R (R Z6143 u40 40) u104 104),Z2142,Z2142⟩,⟨(R u127 Z3062 127),(R Z7122 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4408,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1362,(R Z5189 u78 78),Z1362,Z1362⟩,⟨Z2340,Z6721,Z2340,Z2340⟩,⟨(R u127 Z3259 127),(R Z7236 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4706,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5561,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),Z6843,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3536,(R Z7343 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z764 15),(R Z4883 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5737 u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u63 Z2808 63),(R (R Z6989 u94 94) u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3762,(R Z7642 u94 94),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4138 u78 78),(R (R Z7801 u40 40) u104 104),(R u1 Z104 1)⟩,⟨Z1236,(R Z5098 u78 78),Z1236,Z1236⟩,⟨Z2189,(R (R Z6222 u82 82) u116 116),Z2189,Z2189⟩,⟨(R u63 Z3127 63),Z7147,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z349,Z4460,Z349,Z349⟩,⟨(R u20 Z1396 20),(R Z5457 u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u38 Z2357 38),Z6747,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7256 u82 82),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4747 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5591 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2545 49),Z6870,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3604,(R (R Z7379 u40 40) u104 104),Z3604,Z3604⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z4915 u76 76) u78 78),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u38 Z1929 38),Z5775,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2859,(R (R Z7018 u40 40) u104 104),Z2859,Z2859⟩,⟨Z3831,Z7678,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z159,(R Z4186 u78 78),(R (R (R Z7830 u40 40) u104 104) u116 116),Z159⟩,⟨Z1288,(R Z5117 u78 78),Z1288,Z1288⟩,⟨Z2243,(R Z6494 u94 94),Z2243,Z2243⟩,⟨Z3197,(R Z7167 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z415 1),Z4532,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1464,Z5507,Z1464,Z1464⟩,⟨(R (R Z2398 u78 78) u102 102),Z6767,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3399,(R Z7282 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z694,Z4810,Z694,Z694⟩,⟨Z1788,Z5640,Z1788,Z1788⟩,⟨(R u113 Z2633 113),Z6891,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3647,(R (R Z7446 u40 40) u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u20 Z979 20),(R Z4969 u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z2002 u40 40),(R Z5847 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2946 113),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3881,(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R (R Z7748 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5004 u76 76),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2121,Z6014,Z2121,Z2121⟩,⟨(R u124 Z3006 124),Z7102,(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4372,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1308,(R Z5154 u78 78),Z1308,Z1308⟩,⟨Z2316,(R (R Z6647 u40 40) u104 104),Z2316,Z2316⟩,⟨(R u63 Z3238 63),(R Z7215 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z484,(R Z4654 u106 106),Z484,Z484⟩,⟨Z1519,Z5538,Z1519,Z1519⟩,⟨(R Z2502 u104 104),Z6824,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3467,(R Z7321 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z749 79),Z4849,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1828,Z5712,Z1828,Z1828⟩,⟨Z2764,Z6924,Z2764,Z2764⟩,⟨Z3729,(R Z7609 u116 116),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4100 u76 76),Z7765,(R u1 Z43 1)⟩,⟨Z1168,(R (R Z5038 u76 76) u106 106),Z1168,Z1168⟩,⟨Z2146,(R Z6186 u82 82),Z2146,Z2146⟩,⟨(R u124 Z3107 124),(R Z7127 u94 94),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u15 Z309 15),Z4420,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1370,Z5423,Z1370,Z1370⟩,⟨Z2344,(R Z6728 u116 116),Z2344,Z2344⟩,⟨Z3264,(R (R Z7243 u82 82) u94 94),Z3264,Z3264⟩⟩,⟨⟨(R Z562 u76 76),Z4726,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1629,(R Z5568 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2533 113),(R (R Z6849 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3543,(R (R Z7350 u94 94) u116 116),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z768 15),(R Z4888 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,Z5743,Z1871,Z1871⟩,⟨(R u63 Z2821 63),Z6996,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3767,(R Z7649 u116 116),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4148 u78 78),(R (R Z7818 u40 40) u104 104),(R u65 Z118 65)⟩,⟨Z1259,(R Z5103 u78 78),Z1259,Z1259⟩,⟨Z2212,(R (R Z6266 u40 40) u104 104),Z2212,Z2212⟩,⟨(R u127 Z3152 127),(R (R Z7153 u40 40) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4472,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u20 Z1402 20),(R Z5466 u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2361,(R Z6754 u82 82),Z2361,Z2361⟩,⟨Z3317,(R Z7268 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z657 79),(R Z4756 u78 78),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1723 38),(R Z5601 u106 106),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2549 49),(R Z6875 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3616,Z7383,Z3616,Z3616⟩⟩,⟨⟨Z961,(R (R Z4920 u76 76) u78 78),Z961,Z961⟩,⟨(R u38 Z1933 38),Z5785,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7026,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3848,(R (R (R Z7690 u40 40) u94 94) u104 104),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z180,Z4318,(R Z7834 u116 116),Z180⟩,⟨Z1292,(R Z5128 u78 78),Z1292,Z1292⟩,⟨Z2249,(R (R Z6543 u40 40) u104 104),Z2249,Z2249⟩,⟨Z3208,Z7172,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z437 65),Z4540,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1492,(R Z5514 u106 106),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6771,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3420,(R Z7286 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z726 15),Z4815,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1797,(R Z5656 u106 106),Z1797,Z1797⟩,⟨(R Z2645 u116 116),Z6896,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3680,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3680,Z3680⟩⟩,⟨⟨(R u20 Z986 20),(R Z4974 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z2024 u104 104),Z5861,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2955 113),(R (R Z7050 u82 82) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R Z3976 u76 76),(R (R Z7720 u94 94) u116 116),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3994,(R (R Z7727 u94 94) u116 116),(R u1 Z6 1)⟩,⟨Z1038,(R Z4980 u76 76),Z1038,Z1038⟩,⟨Z2083,Z5970,Z2083,Z2083⟩,⟨Z2984,(R (R Z7061 u40 40) u104 104),Z2984,Z2984⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4328,Z7845,(R (R Z192 u76 76) u84 84)⟩,⟨Z1297,(R Z5137 u78 78),Z1297,Z1297⟩,⟨Z2260,(R Z6590 u116 116),Z2260,Z2260⟩,⟨Z3217,(R Z7178 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u65 Z449 65),Z4552,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1497 u94 94),(R Z5525 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6777,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3437,(R (R Z7291 u82 82) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z732 15),Z4821,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1812,(R Z5665 u106 106),Z1812,Z1812⟩,⟨(R u49 Z2707 49),(R Z6904 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3697,(R Z7575 u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4064 u76 76),(R (R Z7753 u40 40) u104 104),(R u65 Z31 65)⟩,⟨Z1142,(R Z5009 u76 76),Z1142,Z1142⟩,⟨(R Z2134 u106 106),(R Z6034 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7108,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z247,Z4380,Z247,Z247⟩,⟨Z1330,(R (R Z5174 u78 78) u106 106),Z1330,Z1330⟩,⟨Z2326,(R Z6678 u116 116),Z2326,Z2326⟩,⟨(R u127 Z3249 127),(R (R Z7224 u82 82) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4670 u106 106),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5545,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2511 49),(R Z6834 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3495,Z7330,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z757 79),Z4855,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1844 u40 40),Z5727,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u86 Z2788 86),Z6931,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3739,Z7622,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4118 u76 76),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u65 Z65 65)⟩,⟨(R u88 Z1218 88),(R Z5051 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2151,(R Z6202 u82 82),Z2151,Z2151⟩,⟨(R u124 (R Z3118 u116 116) 124),Z7133,(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩⟩,⟨⟨(R u79 Z331 79),Z4432,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1388,Z5430,Z1388,Z1388⟩,⟨(R u38 Z2350 38),Z6738,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3273 63),(R Z7249 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z586,(R Z4739 u76 76),Z586,Z586⟩,⟨(R Z1655 u94 94),Z5574,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2538 113),(R (R Z6863 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3572,(R Z7359 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z811,(R (R Z4907 u76 76) u78 78),Z811,Z811⟩,⟨Z1912,Z5751,Z1912,Z1912⟩,⟨(R u127 Z2840 127),(R (R Z7002 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3813,(R (R Z7669 u40 40) u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4168 u78 78),(R (R Z7823 u40 40) u104 104),(R u65 Z130 65)⟩,⟨Z1274,(R Z5109 u78 78),Z1274,Z1274⟩,⟨Z2230,Z6402,Z2230,Z2230⟩,⟨(R u127 Z3164 127),Z7158,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4502,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1421,(R Z5488 u106 106),Z1421,Z1421⟩,⟨(R u38 Z2366 38),(R Z6759 u82 82),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3375,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z679,(R Z4765 u78 78),Z679,Z679⟩,⟨(R Z1761 u102 102),Z5614,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2575 113),Z6880,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3632,Z7391,Z3632,Z3632⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4959 u76 76) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1944 38),(R Z5820 u106 106),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7032,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3868,(R Z7696 u94 94),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4002,(R (R Z7734 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R Z1048 u22 22),(R Z4988 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2096,Z5990,Z2096,Z2096⟩,⟨Z2990,(R Z7065 u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z200 1),Z4350,(R Z7850 u116 116),(R u1 Z200 1)⟩,⟨Z1301,(R Z5143 u78 78),Z1301,Z1301⟩,⟨Z2273,(R (R Z6631 u40 40) u104 104),Z2273,Z2273⟩,⟨(R Z3227 u94 94),(R Z7183 u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z459,Z4572,Z459,Z459⟩,⟨Z1504,Z5529,Z1504,Z1504⟩,⟨(R Z2476 u40 40),(R (R Z6811 u40 40) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3455,Z7297,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z741 15),Z4827,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,(R Z5689 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2732 113),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3706,(R Z7583 u94 94),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4076 u76 76),Z7758,(R u1 Z36 1)⟩,⟨(R u88 Z1156 88),(R Z5017 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2139,(R Z6090 u116 116),Z2139,Z2139⟩,⟨(R u127 Z3056 127),Z7117,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u38 Z262 38),Z4400,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5183 u78 78),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2330,Z6715,Z2330,Z2330⟩,⟨(R u127 Z3254 127),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4684,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5550,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),Z6839,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3521,(R (R Z7336 u40 40) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z761 15),Z4865,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1859,(R Z5733 u106 106),Z1859,Z1859⟩,⟨(R u86 Z2797 86),Z6977,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3759,(R (R (R Z7636 u40 40) u94 94) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4132 u78 78),(R (R Z7798 u40 40) u104 104),(R Z87 u82 82)⟩,⟨(R u88 Z1228 88),(R Z5089 u78 78),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2155,(R Z6211 u82 82),Z2155,Z2155⟩,⟨(R u124 (R Z3122 u116 116) 124),(R (R Z7138 u40 40) u104 104),(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩⟩,⟨⟨(R u79 Z343 79),Z4454,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1393,Z5450,Z1393,Z1393⟩,⟨Z2354,Z6744,Z2354,Z2354⟩,⟨(R u127 Z3293 127),(R Z7253 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z590,(R (R Z4744 u76 76) u106 106),Z590,Z590⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5583,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2542 49),(R (R Z6867 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3595,Z7371,Z3595,Z3595⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4911 u76 76) u78 78),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1920 u102 102),(R Z5770 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2850 127),Z7014,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3827,Z7673,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z4176 u78 78),(R (R (R Z7827 u40 40) u104 104) u116 116),(R u20 Z149 20)⟩,⟨Z1285,(R Z5114 u78 78),Z1285,Z1285⟩,⟨Z2240,(R Z6450 u94 94),Z2240,Z2240⟩,⟨Z3177,Z7163,Z3177,Z3177⟩⟩,⟨⟨(R Z401 u104 104),Z4524,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5493 u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6763 u82 82),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3394,(R Z7278 u82 82),Z3394,Z3394⟩⟩,⟨⟨Z691,Z4803,Z691,Z691⟩,⟨Z1770,(R Z5634 u106 106),Z1770,Z1770⟩,⟨(R u49 Z2610 49),Z6885,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3641,(R Z7396 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u20 Z973 20),(R Z4966 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1977,(R Z5843 u106 106),Z1977,Z1977⟩,⟨(R u49 Z2932 49),(R Z7040 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3878,(R (R (R Z7712 u40 40) u94 94) u104 104),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4028,Z7744,(R u65 Z23 65)⟩,⟨(R u86 Z1058 86),(R Z4998 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2107,Z6006,Z2107,Z2107⟩,⟨Z2998,Z7097,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z226 65),Z4360,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1305,(R Z5149 u78 78),Z1305,Z1305⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6640 u40 40) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3233 63),(R (R Z7191 u82 82) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z478,Z4636,Z478,Z478⟩,⟨Z1512,(R Z5535 u106 106),Z1512,Z1512⟩,⟨Z2492,Z6819,Z2492,Z2492⟩,⟨Z3463,Z7303,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z745 79),(R Z4842 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1822,Z5704,Z1822,Z1822⟩,⟨(R u113 Z2744 113),Z6920,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3718,(R (R Z7590 u40 40) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4092 u76 76),Z7762,(R u1 Z40 1)⟩,⟨(R u88 Z1162 88),(R Z5033 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2143,(R Z6158 u116 116),Z2143,Z2143⟩,⟨(R u127 Z3063 127),(R Z7123 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4410,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1364,(R Z5191 u78 78),Z1364,Z1364⟩,⟨Z2341,(R (R Z6724 u40 40) u104 104),Z2341,Z2341⟩,⟨(R u127 Z3260 127),(R Z7237 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4710,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1606,Z5563,Z1606,Z1606⟩,⟨(R u113 Z2530 113),Z6844,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3539,(R (R (R Z7346 u40 40) u94 94) u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z765 15),(R Z4884 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1868 u116 116),Z5739,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u63 Z2811 63),Z6993,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3763,(R (R Z7645 u40 40) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4140 u78 78),Z7808,(R u65 Z115 65)⟩,⟨Z1247,(R Z5099 u78 78),Z1247,Z1247⟩,⟨Z2191,(R (R Z6223 u82 82) u116 116),Z2191,Z2191⟩,⟨(R u63 Z3128 63),(R Z7149 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z353,Z4466,Z353,Z353⟩,⟨Z1397,Z5458,Z1397,Z1397⟩,⟨Z2358,(R Z6749 u82 82),Z2358,Z2358⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4748 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5592,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2546 49),(R Z6871 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3613,(R (R (R Z7380 u40 40) u104 104) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z917,(R (R Z4916 u76 76) u78 78),Z917,Z917⟩,⟨(R u38 Z1930 38),Z5776,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2870,(R (R (R Z7019 u40 40) u104 104) u116 116),Z2870,Z2870⟩,⟨Z3832,(R Z7679 u116 116),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4188 u78 78),(R (R (R Z7831 u40 40) u104 104) u116 116),(R u20 Z160 20)⟩,⟨Z1289,(R (R Z5120 u78 78) u106 106),Z1289,Z1289⟩,⟨Z2244,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2244,Z2244⟩,⟨Z3198,Z7169,Z3198,Z3198⟩⟩,⟨⟨(R u1 Z424 1),Z4534,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1470,Z5509,Z1470,Z1470⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),(R Z6768 u94 94),(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,⟨Z3412,(R Z7283 u82 82),Z3412,Z3412⟩⟩,⟨⟨Z695,Z4812,Z695,Z695⟩,⟨Z1789,Z5651,Z1789,Z1789⟩,⟨(R u113 Z2634 113),Z6893,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3658,Z7448,Z3658,Z3658⟩⟩,⟨⟨(R u20 Z980 20),(R Z4971 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2015,(R Z5849 u106 106),Z2015,Z2015⟩,⟨(R u113 Z2947 113),(R Z7047 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3934,(R (R (R Z7716 u40 40) u94 94) u104 104),Z3934,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4046,(R (R Z7749 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5005 u76 76) u106 106),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2122,(R Z6018 u116 116),Z2122,Z2122⟩,⟨(R Z3016 u106 106),(R Z7104 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z237 65),Z4374,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1311,(R Z5156 u78 78),Z1311,Z1311⟩,⟨Z2317,(R (R Z6648 u40 40) u104 104),Z2317,Z2317⟩,⟨(R u63 Z3241 63),(R (R Z7216 u82 82) u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4656 u106 106),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1521 u22 22),Z5539,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2503,Z6825,Z2503,Z2503⟩,⟨Z3488,Z7322,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z750 79),Z4851,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1832,Z5713,Z1832,Z1832⟩,⟨(R u38 Z2767 38),(R (R Z6925 u40 40) u104 104),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3730,(R (R Z7613 u40 40) u104 104),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4104 u76 76),(R Z7766 u116 116),(R u1 Z44 1)⟩,⟨Z1181,(R (R Z5039 u76 76) u106 106),Z1181,Z1181⟩,⟨Z2147,(R Z6187 u82 82),Z2147,Z2147⟩,⟨(R u124 Z3109 124),Z7129,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u15 Z314 15),Z4422,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1371,(R Z5424 u106 106),Z1371,Z1371⟩,⟨Z2345,Z6729,Z2345,Z2345⟩,⟨(R u63 Z3266 63),(R (R Z7244 u82 82) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z579,(R (R Z4733 u76 76) u78 78),Z579,Z579⟩,⟨(R Z1630 u24 24),(R Z5569 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2534 113),Z6851,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3553,(R Z7351 u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z792 79),Z4891,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1873 38),Z5744,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2824 63),Z6997,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3773,Z7651,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4150 u78 78),(R (R Z7819 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z1260,(R Z5104 u78 78),Z1260,Z1260⟩,⟨Z2214,(R (R Z6267 u40 40) u104 104),Z2214,Z2214⟩,⟨(R u127 Z3153 127),(R (R Z7154 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4476,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u20 Z1405 20),Z5470,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u38 Z2362 38),(R Z6755 u82 82),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3318,(R (R Z7269 u82 82) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z658 79),(R Z4757 u78 78),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1736,Z5604,Z1736,Z1736⟩,⟨(R u49 Z2550 49),Z6876,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3617,Z7387,Z3617,Z3617⟩⟩,⟨⟨Z962,(R Z4952 u76 76),Z962,Z962⟩,⟨(R u38 Z1934 38),Z5787,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7027,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3849,(R Z7691 u94 94),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4320,Z7836,(R (R Z188 u76 76) u84 84)⟩,⟨Z1293,(R (R Z5131 u78 78) u106 106),Z1293,Z1293⟩,⟨Z2251,(R (R Z6544 u40 40) u104 104),Z2251,Z2251⟩,⟨Z3209,(R Z7173 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z440 65),Z4541,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1493,Z5517,Z1493,Z1493⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6772 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3432,(R (R Z7287 u82 82) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z727 15),Z4816,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1798,Z5657,Z1798,Z1798⟩,⟨(R u20 Z2654 20),(R Z6898 u116 116),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3682,(R Z7486 u116 116),Z3682,Z3682⟩⟩,⟨⟨(R u20 Z990 20),(R Z4975 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z2025 u104 104),Z5865,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2956 113),(R Z7051 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R Z3978 u78 78),(R Z7722 u94 94),(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29633 ok29633)
