import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s19503 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 622616) (lf 57349) (lf 57349)) (node (lf 8486322024707295297670) (lf 1004418179181199434) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734814781461) (lf 8707908146763358076998) (lf 46734814781461) (lf 46734814781461)) (lf 1153058410315284712)) (node (node (lf 110510650499207) (lf 7822347321140702724136) (lf 110510650499207) (lf 110510650499207)) (node (lf 3825623061) (lf 8560027917512914272268) (lf 3825623061) (lf 3825623061)) (lf 123709890928797) (lf 3449251)) (node (node (lf 87970662154376) (lf 136354072559706) (lf 87970662154376) (lf 87970662154376)) (node (lf 1728707) (lf 8707908119275567382548) (lf 1728707) (lf 1728707)) (lf 6912794663) (lf 3293515)) (node (node (lf 10478164980977407000588) (lf 14966390792) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 59928551710733) (lf 8560172049193664806954) (lf 59928551710733) (lf 59928551710733)) (lf 7584194665) (lf 13423370312))) (node (node (node (lf 1204363) (lf 123152819290136) (lf 1204363) (lf 1204363)) (node (lf 57728186064937) (lf 5460866824533992112136) (lf 57728186064937) (lf 57728186064937)) (lf 990909030104334484) (lf 16846119099)) (node (node (lf 9597722763) (lf 123156980039726) (lf 9597722763) (lf 9597722763)) (node (lf 101717107859607) (lf 7453367388276404027404) (lf 101717107859607) (lf 101717107859607)) (lf 140752589668572) (lf 3391773)) (node (node (lf 5704425491) (lf 963880277192048712) (lf 5704425491) (lf 5704425491)) (node (lf 98531217821732469624815622) (lf 11006246948) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129453998121) (lf 3162467)) (node (node (lf 86441664369572614215221262) (lf 1004413777510744084) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1071978770998051014) (lf 1062950674377408560) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 9224480056519836713138) (lf 138546787221539))) (node (node (node (lf 4630814725) (lf 900805694897848348) (lf 4630814725) (lf 4630814725)) (node (lf 10994736881380117200906) (lf 90169080578056) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1794139) (lf 1007735)) (node (node (lf 702640716170477700) (lf 123157785346106) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 66524279021593) (lf 8707601874500905631764) (lf 66524279021593) (lf 66524279021593)) (lf 1925351) (lf 3195179)) (node (node (lf 5838921751) (lf 1135020364117164108) (lf 5838921751) (lf 5838921751)) (node (lf 7047028805) (lf 129753378816036) (lf 7047028805) (lf 7047028805)) (lf 7315742763) (lf 3408249)) (node (node (lf 2214797329) (lf 1062972118746890278) (lf 2214797329) (lf 2214797329)) (node (lf 7584096333) (lf 101167015591986) (lf 7584096333) (lf 7584096333)) (lf 9298276040563618513108) (lf 100065222246416))) (node (node (node (lf 10134560903) (lf 11274911784) (lf 10134560903) (lf 10134560903)) (node (lf 62125695688721) (lf 108860778528776) (lf 62125695688721) (lf 62125695688721)) (lf 51133398294557) (lf 8658034801)) (node (node (lf 1187857) (lf 16912449612) (lf 1187857) (lf 1187857)) (node (lf 16980074653) (lf 97866467393556) (lf 16980074653) (lf 16980074653)) (lf 7315693605) (lf 3359035)) (node (node (lf 3959644171) (lf 9150593980134220103758) (lf 3959644171) (lf 3959644171)) (node (lf 120410416439435) (lf 8707745999584586399782) (lf 120410416439435) (lf 120410416439435)) (lf 13429734148749317144652) (lf 10939924496)) (node (node (lf 10773348921001831055364) (lf 14966734898) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 102158438020455122562727954) (lf 134152767569976) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577650871) (lf 927820693310636048)))) (node (node (node (node (lf 90119) (lf 917528) (lf 90119) (lf 90119)) (node (lf 22542605918217) (lf 1099000918181838922) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327135043605) (lf 134154512400466) (lf 64327135043605) (lf 64327135043605)) (lf 1153058410315186360)) (node (node (lf 110512261111941) (lf 954855487496159272) (lf 110512261111941) (lf 110512261111941)) (node (lf 3825508373) (lf 8560036924712169029644) (lf 3825508373) (lf 3825508373)) (lf 9298167940976811344028) (lf 3293449)) (node (node (lf 5570453523) (lf 138553498501216) (lf 5570453523) (lf 5570453523)) (node (lf 97926681079912863791333380) (lf 6789149506826970382372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257831) (lf 3162451)) (node (node (lf 14832345243) (lf 738667311078342668) (lf 14832345243) (lf 14832345243)) (node (lf 7315628109) (lf 8707908131370195288106) (lf 7315628109) (lf 7315628109)) (lf 8657969201) (lf 14228676692))) (node (node (node (lf 1597587) (lf 95667980976156) (lf 1597587) (lf 1597587)) (node (lf 101716168335497) (lf 8707493781512778776584) (lf 101716168335497) (lf 101716168335497)) (lf 1098999269653250196) (lf 14020102025499227553884)) (node (node (lf 11476787339) (lf 102266795671606) (lf 11476787339) (lf 11476787339)) (node (lf 828762948696850582) (lf 111060070252556) (lf 828762948696850582) (lf 828762948696850582)) (lf 140752589668512) (lf 3359007)) (node (node (lf 5704491029) (lf 7896134315027861192776) (lf 5704491029) (lf 5704491029)) (node (lf 8486466157489772093634) (lf 8560090981101837107236) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 108807751456828358694338600) (lf 3178857)) (node (node (lf 1826977) (lf 1062972117538930708) (lf 1826977) (lf 1826977)) (node (lf 5302231113) (lf 990899676335603760) (lf 5302231113) (lf 5302231113)) (lf 8389566579) (lf 9663873040))) (node (node (node (lf 13221568645) (lf 981870486714155036) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695749628042) (lf 91268592222216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 120410684874907) (lf 2105583)) (node (node (lf 85771571798148) (lf 113263120072776) (lf 85771571798148) (lf 85771571798148)) (node (lf 136351858475176) (lf 9002758786880050085908) (lf 136351858475176) (lf 136351858475176)) (lf 1990891) (lf 3211569)) (node (node (lf 14429642887) (lf 1135023662652096588) (lf 14429642887) (lf 14429642887)) (node (lf 110514274869385) (lf 828753594659766310) (lf 110514274869385) (lf 110514274869385)) (lf 16846266603) (lf 3187075)) (node (node (lf 15100813469) (lf 1099000916034355242) (lf 15100813469) (lf 15100813469)) (node (lf 6510157841) (lf 134152364916786) (lf 6510157841) (lf 6510157841)) (lf 1135041812513980628) (lf 113259361976336))) (node (node (node (lf 13355835527) (lf 119858042454056) (lf 13355835527) (lf 13355835527)) (node (lf 11216124826914795094032) (lf 9003056017858387312648) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 53332555767837) (lf 17249050849)) (node (node (lf 26939175837705) (lf 13825343566) (lf 26939175837705) (lf 26939175837705)) (node (lf 516151) (lf 9002839851673342902292) (lf 516151) (lf 516151)) (lf 16443580645) (lf 3178821)) (node (node (lf 12550643867) (lf 9150566961834990714964) (lf 12550643867) (lf 12550643867)) (node (lf 1053955576127045770) (lf 127554489745446) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 15906717924) (lf 89619862257680)) (node (node (lf 1026913085091496068) (lf 12348809272) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 133605361361107) (lf 111063828348996) (lf 133605361361107) (lf 133605361361107)) (lf 13872528070710259515496) (lf 1116971880478769168)))) (node (node (node (node (lf 1138821) (lf 1008916274136809496) (lf 1138821) (lf 1138821)) (node (lf 57727649128487) (lf 1099000918718709842) (lf 57727649128487) (lf 57727649128487)) (node (lf 134704470319301) (lf 134156257230956) (lf 134704470319301) (lf 134704470319301)) (lf 8255135803)) (node (node (lf 7379454313395251101828) (lf 1116985074618597416) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1387172460663029780) (lf 828739301008605196) (lf 1387172460663029780) (lf 1387172460663029780)) (lf 794719) (lf 3293453)) (node (node (lf 14161191059) (lf 95665028431918) (lf 14161191059) (lf 14161191059)) (node (lf 1026930679425286276) (lf 8560036937906308562980) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16577781927) (lf 3424599)) (node (node (lf 10537312397) (lf 1062972117002059788) (lf 10537312397) (lf 10537312397)) (node (lf 51132458639373) (lf 1062947375842476080) (lf 51132458639373) (lf 51132458639373)) (lf 7718199347) (lf 917539))) (node (node (node (lf 1409359877) (lf 113260167282716) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160357) (lf 81372987424776) (lf 128105521160357) (lf 128105521160357)) (lf 12618104422856248672278) (lf 141304224719085)) (node (node (lf 1155085) (lf 117659958689846) (lf 1155085) (lf 1155085)) (node (lf 1107986125593821334) (lf 129751768203276) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 942147) (lf 3195173)) (node (node (lf 116558702747794) (lf 963880278936961096) (lf 116558702747794) (lf 116558702747794)) (node (lf 8486466157489704943750) (lf 7453367401470543560740) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 128108474212521) (lf 3342697)) (node (node (lf 1237135) (lf 1004418176631062564) (lf 1237135) (lf 1237135)) (node (lf 6510207049) (lf 13288128560) (lf 6510207049) (lf 6510207049)) (lf 8389566549) (lf 7822122127965194256400))) (node (node (node (lf 11074183301) (lf 954848890426392604) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971431) (lf 9002776794681489833992) (lf 131403384971431) (lf 131403384971431)) (lf 9224371956933029609626) (lf 2056415)) (node (node (lf 9731956875) (lf 136352864600136) (lf 9731956875) (lf 9731956875)) (node (lf 12550824107) (lf 801722100888240148) (lf 12550824107) (lf 12550824107)) (lf 8929278100447367282850) (lf 3375413)) (node (node (lf 10330320810210796666888) (lf 119854284357708) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 110514207752328) (lf 1044926379994775590) (lf 110514207752328) (lf 110514207752328)) (lf 16040943787) (lf 3416479)) (node (node (lf 303139) (lf 122609103093808) (lf 303139) (lf 303139)) (node (lf 1728595) (lf 8117450199120411656248) (lf 1728595) (lf 1728595)) (lf 8121147447) (lf 123154966773776))) (node (node (node (lf 1122313) (lf 138549740404776) (lf 1122313) (lf 1122313)) (node (lf 3959873587) (lf 7231790286609372577804) (lf 3959873587) (lf 3959873587)) (lf 68725718556749) (lf 2105569)) (node (node (lf 3288473609) (lf 123159530176596) (lf 3288473609) (lf 3288473609)) (node (lf 17181376672) (lf 9002902902068126203924) (lf 17181376672) (lf 17181376672)) (lf 15906676933) (lf 3293509)) (node (node (lf 12550627467) (lf 1826879) (lf 12550627467) (lf 12550627467)) (node (lf 6241755211) (lf 8707908129171172032550) (lf 6241755211) (lf 6241755211)) (lf 1957999) (lf 819747502097350696)) (node (node (lf 88859811084653856798556166) (lf 1004418178778546244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8043744303020015894674) (lf 115461874925636) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13872528070710259417144) (lf 1008885488885170192)))) (node (node (node (node (lf 1138823) (lf 123151745384472) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 16376389748) (lf 26940786647049) (lf 26940786647049)) (lf 121510330671253) (lf 16846315739)) (node (node (lf 1138699) (lf 11677564974) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407855638) (lf 1044912086343614476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1827035) (lf 3424537)) (node (node (lf 14161240211) (lf 1116992771199991862) (lf 14161240211) (lf 14161240211)) (node (lf 47834058006599) (lf 93469494558756) (lf 47834058006599) (lf 47834058006599)) (lf 66527500755017) (lf 3408225)) (node (node (lf 8117288054694580748428) (lf 122605479002132) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5302214727) (lf 909828284765110320) (lf 5302214727) (lf 5302214727)) (lf 16577880243) (lf 95668451278894))) (node (node (node (lf 2483134469) (lf 136349911810076) (lf 2483134469) (lf 2483134469)) (node (lf 1044928033423917192) (lf 6125057697579801018376) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 999917328870719638) (lf 16980549853)) (node (node (lf 9887797112474035109892) (lf 138550679928886) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 66524279136281) (lf 6125057704176870785044) (lf 66524279136281) (lf 66524279136281)) (lf 1925349) (lf 3162407)) (node (node (lf 1237015) (lf 981897974504865868) (lf 1237015) (lf 1237015)) (node (lf 40136939708425) (lf 8560199067492894195748) (lf 40136939708425) (lf 40136939708425)) (lf 1117020816129196200) (lf 3285391)) (node (node (lf 1318945) (lf 1099000915631702052) (lf 1318945) (lf 1318945)) (node (lf 7583948817) (lf 1062960569982206000) (lf 7583948817) (lf 7583948817)) (lf 139104933028069) (lf 7600815242275805528080))) (node (node (node (lf 2617319431) (lf 8265123215508996046876) (lf 2617319431) (lf 2617319431)) (node (lf 130853629149326) (lf 9002812823478508863496) (lf 130853629149326) (lf 130853629149326)) (lf 53332555817037) (lf 1153058960071049438)) (node (node (lf 11745222795) (lf 14630469708) (lf 11745222795) (lf 11745222795)) (node (lf 16845856939) (lf 1044916484390125588) (lf 16845856939) (lf 16845856939)) (lf 7047258181) (lf 3359031)) (node (node (lf 10330428900450345582600) (lf 1135030259721961548) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 50033081294923) (lf 101166210285606) (lf 50033081294923) (lf 50033081294923)) (lf 1941613) (lf 3359103)) (node (node (lf 1368227) (lf 129757338239024) (lf 1368227) (lf 1368227)) (node (lf 63228026216531) (lf 115461069619256) (lf 63228026216531) (lf 63228026216531)) (lf 16712130775) (lf 783705505100316688))) (node (node (node (lf 79791760533807327459983364) (lf 900812291967615016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 837769598262853778) (lf 738667307924226060) (lf 837769598262853778) (lf 837769598262853778)) (lf 139103322218715) (lf 3252619)) (node (node (lf 720655664502898824) (lf 123159664394326) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 680003) (lf 120956211920916) (lf 680003) (lf 680003)) (lf 15369543845) (lf 3342663)) (node (node (lf 51129237020685) (lf 122604673695752) (lf 51129237020685) (lf 51129237020685)) (node (lf 59928551710789) (lf 990885382684278826) (lf 59928551710789) (lf 59928551710789)) (lf 16040911055) (lf 92369916395560)) (node (node (lf 6715398561535624495238) (lf 1099000917779185732) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1744981) (lf 134153572876356) (lf 1744981) (lf 1744981)) (lf 141303956283625) (lf 11274616856))))) (node (node (node (node (node (lf 90117) (lf 13825064984) (lf 90117) (lf 90117)) (node (lf 1384489) (lf 14966931530) (lf 1384489) (lf 1384489)) (node (lf 64327135158293) (lf 120959835799626) (lf 64327135158293) (lf 64327135158293)) (lf 9445854497302812360888)) (node (node (lf 110512261111943) (lf 8265069178910537269288) (lf 110512261111943) (lf 110512261111943)) (node (lf 3422855189) (lf 747674507178983436) (lf 3422855189) (lf 3422855189)) (lf 139103322218653) (lf 3383707)) (node (node (lf 1204243) (lf 138553095848026) (lf 1204243) (lf 1204243)) (node (lf 1613893) (lf 9003056024455457079316) (lf 1613893) (lf 1613893)) (lf 16040927463) (lf 3342667)) (node (node (lf 10478164982626875768844) (lf 1062972116733624328) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 6241755205) (lf 9002893906963499352106) (lf 6241755205) (lf 6241755205)) (lf 62129722695729) (lf 1335372))) (node (node (node (lf 1335435) (lf 136347495825432) (lf 1335435) (lf 1335435)) (node (lf 57727649128457) (lf 6051162634893771505672) (lf 57727649128457) (lf 57727649128457)) (lf 1098999269653364884) (lf 68727329366109)) (node (node (lf 10403029131) (lf 11677859886) (lf 10403029131) (lf 10403029131)) (node (lf 135802102669479) (lf 107761535320076) (lf 135802102669479) (lf 135802102669479)) (lf 123709958095008) (lf 3440925)) (node (node (lf 1946361877) (lf 1008916274136842312) (lf 1946361877) (lf 1946361877)) (node (lf 118211393167559) (lf 1044925280483147812) (lf 118211393167559) (lf 118211393167559)) (lf 66527500509225) (lf 3228003)) (node (node (lf 1319067) (lf 1004418175557320724) (lf 1319067) (lf 1319067)) (node (lf 999912930287337614) (lf 1098979471933243440) (lf 999912930287337614) (lf 999912930287337614)) (lf 2007157) (lf 138551552344140))) (node (node (node (lf 9463472261) (lf 927827290380402716) (lf 9463472261) (lf 9463472261)) (node (lf 1053944579064422562) (lf 8560027915313891016712) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 51133398278219) (lf 115457138689183988937637950)) (node (node (lf 79174300680324) (lf 12483166266) (lf 79174300680324) (lf 79174300680324)) (node (lf 12416639145) (lf 7231871355800711905300) (lf 12416639145) (lf 12416639145)) (lf 1990887) (lf 3309867)) (node (node (lf 12282159251) (lf 981901273039798348) (lf 12282159251) (lf 12282159251)) (node (lf 4899512329) (lf 134151425392676) (lf 4899512329) (lf 4899512329)) (lf 8255266859) (lf 3424633)) (node (node (lf 6509830169) (lf 1099000915765919782) (lf 6509830169) (lf 6509830169)) (node (lf 6510190609) (lf 9002902918560800620594) (lf 6510190609) (lf 6510190609)) (lf 1135043461982863588) (lf 102264245534736))) (node (node (node (lf 11208302727) (lf 113260972589096) (lf 11208302727) (lf 11208302727)) (node (lf 62125695639569) (lf 127552476479496) (lf 62125695639569) (lf 62125695639569)) (lf 51133398229021) (lf 8658034785)) (node (node (lf 26939175854093) (lf 116562057658446) (lf 26939175854093) (lf 26939175854093)) (node (lf 2072733) (lf 8560090972305744085012) (lf 2072733) (lf 2072733)) (lf 7852564549) (lf 3440955)) (node (node (lf 6107389979) (lf 1117005965339525198) (lf 6107389979) (lf 6107389979)) (node (lf 129207314768011) (lf 9002893904764476096550) (lf 129207314768011) (lf 129207314768011)) (lf 13429788191944845590604) (lf 13087408144)) (node (node (lf 125905424130181) (lf 1062972119552196658) (lf 125905424130181) (lf 125905424130181)) (node (lf 120410953392339) (lf 8707854095871248138296) (lf 120410953392339) (lf 120410953392339)) (lf 2039929) (lf 981863889644388368)))) (node (node (node (node (lf 155655) (lf 1008901980485435416) (lf 155655) (lf 155655)) (node (lf 57727112241189) (lf 14966997074) (lf 57727112241189) (lf 57727112241189)) (node (lf 12544308438262509879364) (lf 129757136912476) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1153058410180968632)) (node (node (lf 110512261177481) (lf 963862686750916648) (lf 110512261177481) (lf 110512261177481)) (node (lf 7852204069) (lf 8707610877302113878028) (lf 7852204069) (lf 7852204069)) (lf 1135030266232520860) (lf 3326217)) (node (node (lf 10134659219) (lf 16643981424) (lf 10134659219) (lf 10134659219)) (node (lf 97926681115941660810297348) (lf 7231871364596804927524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040911047) (lf 3277139)) (node (node (lf 10805813397) (lf 1004400582834143244) (lf 10805813397) (lf 10805813397)) (node (lf 6241755149) (lf 828760191729549360) (lf 6241755149) (lf 6241755149)) (lf 1990771) (lf 14631329882))) (node (node (node (lf 7158066364012550996100) (lf 100066027552796) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160359) (lf 9002641686692668473352) (lf 128105521160359) (lf 128105521160359)) (lf 1761367) (lf 14020102025498824900700)) (node (node (lf 13624270987) (lf 109963377180726) (lf 13624270987) (lf 13624270987)) (node (lf 1107986675685277862) (lf 8707773006888699510796) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 876647) (lf 3440927)) (node (node (lf 117108525670547) (lf 8265069196502723313736) (lf 117108525670547) (lf 117108525670547)) (node (lf 7896134315035445444742) (lf 8707664933691781955620) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 108807751488355205353373736) (lf 3211625)) (node (node (lf 1269911) (lf 1099000914557960212) (lf 1269911) (lf 1269911)) (node (lf 6510207053) (lf 1044942872669356080) (lf 6510207053) (lf 6510207053)) (lf 68727597867093) (lf 1008885487810838544))) (node (node (node (lf 10000375941) (lf 1008892084881031196) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 8707610875103090622472) (lf 1433647) (lf 1433647)) (lf 9224371956933029675210) (lf 2105567)) (node (node (lf 3154255887) (lf 117661166649416) (lf 3154255887) (lf 3154255887)) (node (lf 1531963) (lf 7231889370199221420052) (lf 1531963) (lf 1531963)) (lf 1925315) (lf 3244337)) (node (node (lf 14429905047) (lf 1008923970718318668) (lf 14429905047) (lf 14429905047)) (node (lf 128106595147913) (lf 882796790993518630) (lf 128106595147913) (lf 128106595147913)) (lf 15906726091) (lf 3219847)) (node (node (lf 1319057) (lf 122607492284464) (lf 1319057) (lf 1319057)) (node (lf 7583899665) (lf 8707908135768241799218) (lf 7583899665) (lf 7583899665)) (lf 1135043461982748884) (lf 116557896908816))) (node (node (node (lf 11208417415) (lf 123156577386536) (lf 11208417415) (lf 11208417415)) (node (lf 1369155862660497424) (lf 9003074032256896827400) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 68725987057741) (lf 2105597)) (node (node (lf 1140957193) (lf 136353267253326) (lf 1140957193) (lf 1140957193)) (node (lf 516143) (lf 107762072190996) (lf 516143) (lf 516143)) (lf 15638241477) (lf 3195205)) (node (node (lf 14698127515) (lf 9150593983432754987092) (lf 14698127515) (lf 14698127515)) (node (lf 1053962173196812426) (lf 129753513033766) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16913375466) (lf 92369915805720)) (node (node (lf 125355399856260) (lf 14966784056) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410819158163) (lf 8117477227315245695044) (lf 120410819158163) (lf 120410819158163)) (lf 113643749955258445950943288) (lf 8265069165716397735952)))) (node (node (node (node (lf 1204357) (lf 109958679560216) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 14967079004) (lf 57728185999399) (lf 57728185999399)) (lf 117112149942421) (lf 16980599027)) (node (node (lf 900812293645844612) (lf 1134999473396514856) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1387172460662915092) (lf 882782497342357516) (lf 1387172460662915092) (lf 1387172460662915092)) (lf 778327) (lf 3326221)) (node (node (lf 12013723795) (lf 1116988373153480750) (lf 12013723795) (lf 12013723795)) (node (lf 8412670170696942895236) (lf 8707610890496253411364) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15503777959) (lf 3539287)) (node (node (lf 121506572181645) (lf 1099000914021089292) (lf 121506572181645) (lf 121506572181645)) (node (lf 59928551661581) (lf 1098976173398310960) (lf 59928551661581) (lf 59928551661581)) (lf 16443662547) (lf 1335408))) (node (node (node (lf 2483101701) (lf 116558702215196) (lf 2483101701) (lf 2483101701)) (node (lf 128104447385737) (lf 8559955857719852957704) (lf 128104447385737) (lf 128104447385737)) (lf 12618104422856248573974) (lf 17249050861)) (node (node (lf 9887580933094851559428) (lf 123157516910646) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1515577) (lf 134149814779916) (lf 1515577) (lf 1515577)) (lf 942115) (lf 3227941)) (node (node (lf 116558232961156) (lf 981894677446475848) (lf 116558232961156) (lf 116558232961156)) (node (lf 1646665) (lf 107763145932836) (lf 1646665) (lf 1646665)) (lf 136904835670185) (lf 3178861)) (node (node (lf 1826967) (lf 11006369828) (lf 1826967) (lf 1826967)) (node (lf 7583948873) (lf 990900775847247920) (lf 7583948873) (lf 7583948873)) (lf 112434676557187077582389332) (lf 92368640737296))) (node (node (node (lf 13221666949) (lf 9150539909450900865052) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 9127198728) (lf 131403384938639) (lf 131403384938639)) (lf 9224371956382669815962) (lf 2023663)) (node (node (lf 9731956871) (lf 13825065036) (lf 9731956871) (lf 9731956871)) (node (lf 12550824091) (lf 828743699055116308) (lf 12550824091) (lf 12550824091)) (lf 1876069) (lf 3391797)) (node (node (lf 10330428900450345598996) (lf 1135026961187029068) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1044945627757707400) (lf 97867675353126) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16846250187) (lf 3441021)) (node (node (lf 319523) (lf 122609640030256) (lf 319523) (lf 319523)) (node (lf 50033618231379) (lf 8707746009480191049784) (lf 50033618231379) (lf 50033618231379)) (lf 7986667575) (lf 9664593936))) (node (node (node (lf 22541666230281) (lf 819747498674798632) (lf 22541666230281) (lf 22541666230281)) (node (lf 7717969971) (lf 81373255860236) (lf 7717969971) (lf 7717969971)) (lf 51132995575837) (lf 3162371)) (node (node (lf 3288604689) (lf 14227996756) (lf 3288604689) (lf 3288604689)) (node (lf 565315) (lf 111060607123476) (lf 565315) (lf 565315)) (lf 15906676901) (lf 3342661)) (node (node (lf 14698111115) (lf 129757338239039) (lf 14698111115) (lf 14698111115)) (node (lf 7315497035) (lf 9003056034351061729318) (lf 7315497035) (lf 7315497035)) (lf 7584211023) (lf 92369916100648)) (node (node (lf 88859811120682653817520134) (lf 14966882372) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8929188018558074372242) (lf 120959433146436) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 13872528070710125199416) (lf 9150593946049359642640)))) (node (node (node (node (lf 1204359) (lf 7516815384) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 1062972122370768988) (lf 57727649128485) (lf 57727649128485)) (lf 134705007206549) (lf 16846315707)) (node (node (lf 2885787659) (lf 116559910174766) (lf 2885787659) (lf 2885787659)) (node (lf 93696104730989123407757334) (lf 1062926485121531916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1827031) (lf 3490073)) (node (node (lf 14161436819) (lf 1008908577555447866) (lf 14161436819) (lf 14161436819)) (node (lf 56630151028807) (lf 801730896981262372) (lf 56630151028807) (lf 56630151028807)) (lf 66527500754985) (lf 3440993)) (node (node (lf 270363) (lf 1004400583371014164) (lf 270363) (lf 270363)) (node (lf 5302181903) (lf 12348489776) (lf 5302181903) (lf 5302181903)) (lf 16846315731) (lf 123156241842252))) (node (node (node (lf 4630618117) (lf 138548935098396) (lf 4630618117) (lf 4630618117)) (node (lf 1044936279962452104) (lf 6272631650169745866760) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1108007568553951382) (lf 16980484317)) (node (node (lf 86321394720907) (lf 116560715481146) (lf 86321394720907) (lf 86321394720907)) (node (lf 3825541145) (lf 738671705970737172) (lf 3825541145) (lf 3825541145)) (lf 1990885) (lf 3211559)) (node (node (lf 3691192343) (lf 1008919572671742028) (lf 3691192343) (lf 3691192343)) (node (lf 7047028807) (lf 8707773020082839044132) (lf 7047028807) (lf 7047028807)) (lf 1117020815994978472) (lf 3277173)) (node (node (lf 2214830105) (lf 1004410480183771174) (lf 2214830105) (lf 2214830105)) (node (lf 6510190665) (lf 15570108464) (lf 6510190665) (lf 6510190665)) (lf 139104933028053) (lf 8264898028930557345808))) (node (node (node (lf 4764803079) (lf 1116978477548830748) (lf 4764803079) (lf 4764803079)) (node (lf 130853629116558) (lf 101164197019656) (lf 130853629116558) (lf 130853629116558)) (lf 68725987057755) (lf 8658067577)) (node (node (lf 13892706443) (lf 15033172044) (lf 13892706443) (lf 13892706443)) (node (lf 1126002723126591642) (lf 1062930883168043028) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7047258149) (lf 3424567)) (node (node (lf 1269787) (lf 136347495825484) (lf 1269787) (lf 1269787)) (node (lf 58829174300683) (lf 8560118003799113007142) (lf 58829174300683) (lf 58829174300683)) (lf 68727060930637) (lf 3383707)) (node (node (lf 1400995) (lf 134155384815664) (lf 1400995) (lf 1400995)) (node (lf 50033618214931) (lf 120958627840056) (lf 50033618214931) (lf 50033618214931)) (lf 16712130743) (lf 819734304535265296))) (node (node (node (lf 79791760605864921497911300) (lf 927833887450169384) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1089973376620322978) (lf 7231862344203410636812) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 139103053766869) (lf 3285391)) (node (node (lf 720655664502898824) (lf 14362214486) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1614019) (lf 127553281785876) (lf 1614019) (lf 1614019)) (lf 9003074085041038983332) (lf 3162443)) (node (node (lf 10477894764999764770828) (lf 1004400582565707784) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 42336231399437) (lf 101166478721066) (lf 42336231399437) (lf 42336231399437)) (lf 16040911023) (lf 1116985077504344104)) (node (node (lf 8486322024707362447522) (lf 14966898758) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51132995625029) (lf 8707854102468317904964) (lf 51132995625029) (lf 51132995625029)) (lf 141303956283577) (lf 92366493253656))))) (node (node (node (node (node (lf 286725) (lf 14227767320) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 1004423676739420234) (lf 26940786663461) (lf 26940786663461)) (node (lf 64327672045637) (lf 129755928952906) (lf 64327672045637) (lf 64327672045637)) (lf 1153058410315284664)) (node (node (lf 92918464454789) (lf 927833889731887144) (lf 92918464454789) (lf 92918464454789)) (node (lf 7852154917) (lf 7231871351402665394188) (lf 7852154917) (lf 7852154917)) (lf 1135030266232520916) (lf 3178761)) (node (node (lf 5570207763) (lf 15033303136) (lf 5570207763) (lf 5570207763)) (node (lf 97926681115943860034904130) (lf 747687701318516772) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16577798375) (lf 3211601)) (node (node (lf 10537361557) (lf 1099000913752653832) (lf 10537361557) (lf 10537361557)) (node (lf 7315497029) (lf 120957688315946) (lf 7315497029) (lf 7315497029)) (lf 7584194609) (lf 1597516))) (node (node (node (lf 1597579) (lf 92369446043676) (lf 1597579) (lf 1597579)) (node (lf 101716168335525) (lf 7231754255613330292744) (lf 101716168335525) (lf 101716168335525)) (lf 1098995421161226388) (lf 14020102025499227619436)) (node (node (lf 11476770955) (lf 136351119769646) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669463) (lf 8560172032700990390284) (lf 135802102669463) (lf 135802102669463)) (lf 1153045214564941984) (lf 3490077)) (node (node (lf 46731190542357) (lf 109958679593032) (lf 46731190542357) (lf 46731190542357)) (node (lf 113812943986823) (lf 1098968476816900132) (lf 113812943986823) (lf 113812943986823)) (lf 108807751488355205487820872) (lf 3309923)) (node (node (lf 1319063) (lf 14966489108) (lf 1319063) (lf 1319063)) (node (lf 1071978770998050958) (lf 909834881834975280) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 68727597867123) (lf 113257214492707))) (node (node (node (lf 10000343173) (lf 954848888547278876) (lf 10000343173) (lf 10000343173)) (node (lf 1053937981793255562) (lf 8707601867903835865096) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 67626206978075) (lf 2105595)) (node (node (lf 85771571798154) (lf 136351925076026) (lf 85771571798154) (lf 85771571798154)) (node (lf 16711622839) (lf 91269397528596) (lf 16711622839) (lf 16711622839)) (lf 1892547) (lf 3326251)) (node (node (lf 14429642899) (lf 1008922871206674508) (lf 14429642899) (lf 14429642899)) (node (lf 57729259970569) (lf 8707908128071660404772) (lf 57729259970569) (lf 57729259970569)) (lf 7181262891) (lf 3449251)) (node (node (lf 10805813393) (lf 122606955397162) (lf 10805813393) (lf 10805813393)) (node (lf 7583932433) (lf 127555295051826) (lf 7583932433) (lf 7583932433)) (lf 1135043461982863572) (lf 109960827043856))) (node (node (node (lf 13355786375) (lf 116559507521576) (lf 13355786375) (lf 13355786375)) (node (lf 1369121227842846736) (lf 134149546344456) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 68725718605853) (lf 8657969249)) (node (node (lf 26939175854089) (lf 117661569302606) (lf 26939175854089) (lf 26939175854089)) (node (lf 16912957596) (lf 9002812830075578630164) (lf 16912957596) (lf 16912957596)) (lf 6778560549) (lf 3350935)) (node (node (lf 10537361555) (lf 963886876006727764) (lf 10537361555) (lf 10537361555)) (node (lf 1053962173398212802) (lf 8560199068592405823526) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 138554371817700) (lf 89619861962768)) (node (node (lf 92370051022980) (lf 1098976173398679602) (lf 92370051022980) (lf 92370051022980)) (node (lf 133605092925651) (lf 8707908139066776682552) (lf 133605092925651) (lf 133605092925651)) (lf 70926621122665) (lf 1008885487811264528)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100063074762776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061863) (lf 1004423677276291154) (lf 31339370061863) (lf 31339370061863)) (node (lf 134705007206611) (lf 129757942218856) (lf 134705007206611) (lf 134705007206611)) (lf 8389615707)) (node (node (lf 756683911430455428) (lf 981877085260431400) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7852204053) (lf 7231889365801174908940) (lf 7852204053) (lf 7852204053)) (lf 1135030266232471708) (lf 3178765)) (node (node (lf 10403094675) (lf 16912449648) (lf 10403094675) (lf 10403094675)) (node (lf 97926681115943859833552900) (lf 7453232293481722200100) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040911015) (lf 3490133)) (node (node (lf 121506840682645) (lf 14966423564) (lf 121506840682645) (lf 121506840682645)) (node (lf 7315496973) (lf 11945787440) (lf 7315496973) (lf 7315496973)) (lf 7852679251) (lf 15033720928))) (node (node (node (lf 1089541) (lf 109961632350236) (lf 1089541) (lf 1089541)) (node (lf 128104447402121) (lf 6051198663690790535176) (lf 128104447402121) (lf 128104447402121)) (lf 47834326425623) (lf 16980599029)) (node (node (lf 11476885643) (lf 12214435894) (lf 11476885643) (lf 11476885643)) (node (lf 1107986675685277846) (lf 120955675049996) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 942183) (lf 3490079)) (node (node (lf 85771907383428) (lf 927851481917931592) (lf 85771907383428) (lf 85771907383428)) (node (lf 8486430125394151096454) (lf 101166076067876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136904835915977) (lf 3228009)) (node (node (lf 1269903) (lf 1004400584444756004) (lf 1269903) (lf 1269903)) (node (lf 7583948877) (lf 1062957271447273520) (lf 7583948877) (lf 7583948877)) (lf 8389599349) (lf 79172353589264))) (node (node (node (lf 11074117765) (lf 85769423781916) (lf 11074117765) (lf 11074117765)) (node (lf 26941189349415) (lf 9002758780282980319240) (lf 26941189349415) (lf 26941189349415)) (lf 8191345281055680184474) (lf 2056439)) (node (node (lf 5301739535) (lf 123158724870216) (lf 5301739535) (lf 5301739535)) (node (lf 11585104751532957909034) (lf 93468420816916) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1990851) (lf 3309873)) (node (node (lf 963870385950048390) (lf 117655261069388) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 128106595131529) (lf 11140464678) (lf 128106595131529) (lf 128106595131529)) (lf 15906726059) (lf 3375485)) (node (node (lf 15100813457) (lf 122608700391472) (lf 15100813457) (lf 15100813457)) (node (lf 7584096273) (lf 9003056040948131495986) (lf 7584096273) (lf 7584096273)) (lf 2023543) (lf 117657408552976))) (node (node (node (lf 13355901063) (lf 11275206696) (lf 13355901063) (lf 13355901063)) (node (lf 1369155862660448272) (lf 6051198665889813790732) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 53332555702301) (lf 17249018081)) (node (node (lf 2214731789) (lf 138552290541646) (lf 2214731789) (lf 2214731789)) (node (lf 1515681) (lf 8560172037099036901396) (lf 1515681) (lf 1515681)) (lf 15638241445) (lf 3227973)) (node (node (lf 12550627475) (lf 9298276022413756923988) (lf 12550627475) (lf 12550627475)) (node (lf 8634058124478159274122) (lf 134151559610406) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 138554371817700) (lf 11275624488)) (node (node (lf 1368103) (lf 1004411581708681284) (lf 1368103) (lf 1368103)) (node (lf 133605092909203) (lf 8560199085085080240196) (lf 133605092909203) (lf 133605092909203)) (lf 13872528070710259515448) (lf 9150512881256066826256)))) (node (node (node (node (lf 1335429) (lf 113254932774936) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 15571083368) (lf 57727112241161) (lf 57727112241161)) (lf 134704470319253) (lf 16980599019)) (node (node (lf 900812294115631238) (lf 100067235512366) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1499191) (lf 909804095509233676) (lf 1499191) (lf 1499191)) (lf 778319) (lf 3375385)) (node (node (lf 14161207443) (lf 1008906378532192310) (lf 14161207443) (lf 14161207443)) (node (lf 1026937276495052932) (lf 6567806592340562624548) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9076870068535266164902) (lf 3318163)) (node (node (lf 14832345237) (lf 1004393986301149204) (lf 14832345237) (lf 14832345237)) (node (lf 59929625468941) (lf 882806686598234160) (lf 59929625468941) (lf 59929625468941)) (lf 16443662515) (lf 917571))) (node (node (node (lf 4630585349) (lf 123155772080156) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160329) (lf 8707529810309797806088) (lf 128105521160329) (lf 128105521160329)) (lf 118211661586583) (lf 139104664527069)) (node (node (lf 81000833945388945089052676) (lf 12214730806) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3825655833) (lf 8707908114877520871436) (lf 3825655833) (lf 3825655833)) (lf 106994141370981130044981282) (lf 3309861)) (node (node (lf 954848892909928580) (lf 1008916275210747976) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4899528773) (lf 8560172045895129923620) (lf 4899528773) (lf 4899528773)) (lf 1117020816129425576) (lf 3244397)) (node (node (lf 1826959) (lf 14966620196) (lf 1826959) (lf 1826959)) (node (lf 7584096335) (lf 13556596784) (lf 7584096335) (lf 7584096335)) (lf 136905641320661) (lf 7379454313390888255504))) (node (node (node (lf 13221798021) (lf 8043744272225569259548) (lf 13221798021) (lf 13221798021)) (node (lf 96218677297294) (lf 8560090965708674318344) (lf 96218677297294) (lf 96218677297294)) (lf 1810525) (lf 2023647)) (node (node (lf 11745239183) (lf 14227767372) (lf 11745239183) (lf 11745239183)) (node (lf 16845856947) (lf 882786895388868628) (lf 16845856947) (lf 16845856947)) (lf 7315726437) (lf 3424565)) (node (node (lf 10330428896601853558792) (lf 123152819290188) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 127556839325832) (lf 8560090982201348735014) (lf 127556839325832) (lf 127556839325832)) (lf 16846250155) (lf 3506557)) (node (node (lf 352291) (lf 1826864) (lf 352291) (lf 352291)) (node (lf 63227757764691) (lf 108863999754296) (lf 63227757764691) (lf 63227757764691)) (lf 16712130803) (lf 136349106503696))) (node (node (node (lf 40133852274697) (lf 7600959370658021179432) (lf 40133852274697) (lf 40133852274697)) (node (lf 7718002739) (lf 8559955859918876213260) (lf 7718002739) (lf 7718002739)) (lf 68725718556701) (lf 3187075)) (node (node (lf 79724190736521) (lf 136353669906516) (lf 79724190736521) (lf 79724190736521)) (node (lf 581699) (lf 115458653700116) (lf 581699) (lf 581699)) (lf 16443547845) (lf 3162439)) (node (node (lf 14698373275) (lf 1004384089891045384) (lf 14698373275) (lf 14698373275)) (node (lf 5167996941) (lf 828755793683021866) (lf 5167996941) (lf 5167996941)) (lf 16040943823) (lf 963862690173468712)) (node (node (lf 100617059377319) (lf 1004423676336767044) (lf 100617059377319) (lf 100617059377319)) (node (lf 8929206032956583854226) (lf 127556503011396) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 136905775554745) (lf 1116971880479064080)))) (node (node (node (node (lf 1335431) (lf 1008919572671741976) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 1099000919389798492) (lf 57728185999397) (lf 57728185999397)) (lf 134704470204565) (lf 16846250203)) (node (node (lf 5033271307) (lf 117659421818926) (lf 5033271307) (lf 5033271307)) (node (lf 101717107957927) (lf 8560090967907697573900) (lf 101717107957927) (lf 101717107957927)) (lf 1827023) (lf 3522841)) (node (node (lf 7748434236364146507923) (lf 927851479636213832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 47834057990151) (lf 828752495148138532) (lf 47834057990151) (lf 47834057990151)) (lf 66528037642313) (lf 3514795)) (node (node (lf 270359) (lf 1004410478975811604) (lf 270359) (lf 270359)) (node (lf 131405532717255) (lf 990893079265738800) (lf 131405532717255) (lf 131405532717255)) (lf 16846315699) (lf 10939662412))) (node (node (node (lf 2483200005) (lf 819740901605031964) (lf 2483200005) (lf 2483200005)) (node (lf 10994736881380318601250) (lf 6567779555349635563528) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1108007568553853078) (lf 9445872513900345131228)) (node (node (lf 86321394720901) (lf 117660227125306) (lf 86321394720901) (lf 86321394720901)) (node (lf 8120639529) (lf 90169885884436) (lf 8120639529) (lf 8120639529)) (lf 1876163) (lf 3227943)) (node (node (lf 5838675991) (lf 113257214492748) (lf 5838675991) (lf 5838675991)) (node (lf 4899528713) (lf 115459727441956) (lf 4899528713) (lf 4899528713)) (lf 1925227) (lf 3252619)) (node (node (lf 2214830097) (lf 14966636582) (lf 2214830097) (lf 2214830097)) (node (lf 7583932489) (lf 15838576688) (lf 7583932489) (lf 7583932489)) (lf 136905641205973) (lf 756683909751963664))) (node (node (node (lf 4765048839) (lf 95668786282536) (lf 4765048839) (lf 4765048839)) (node (lf 26941189333009) (lf 107761266884616) (lf 26941189333009) (lf 26941189333009)) (lf 53332555816989) (lf 8658067569)) (node (node (lf 11745222791) (lf 917580) (lf 11745222791) (lf 11745222791)) (node (lf 1532061) (lf 1098959680723877908) (lf 1532061) (lf 1532061)) (lf 7852630117) (lf 3506487)) (node (node (lf 3959660571) (lf 138546787516492) (lf 3959660571) (lf 3959660571)) (node (lf 99740291179273090748661770) (lf 107763280150566) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 110016824881924623630630988) (lf 3441023)) (node (node (lf 1466531) (lf 1004410480989077554) (lf 1466531) (lf 1466531)) (node (lf 102158438020456222141603906) (lf 127555697705016) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16577880279) (lf 900799095412162576))) (node (node (node (lf 79791760605869319544422404) (lf 1008898681950797864) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1089971177395601554) (lf 7453223273088327909388) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 121510733455517) (lf 3293443)) (node (node (lf 87970662170764) (lf 136353804124246) (lf 87970662170764) (lf 87970662170764)) (node (lf 1630403) (lf 129752305074196) (lf 1630403) (lf 1630403)) (lf 7047274567) (lf 3195211)) (node (node (lf 10478164982626875818004) (lf 1004410478170505224) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 59929625469003) (lf 7453367404769078444074) (lf 59929625469003) (lf 59929625469003)) (lf 16040714415) (lf 11678277678)) (node (node (lf 8486285992611741450374) (lf 1004423676470984774) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132995624981) (lf 8707908145663846449220) (lf 51132995624981) (lf 51132995624981)) (lf 136905641238713) (lf 11677319192))))) (node (node (node (node (node (lf 548869) (lf 15033171992) (lf 548869) (lf 548869)) (node (lf 31338833174565) (lf 1062972121162809418) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327672045589) (lf 8707908148962381332554) (lf 64327672045589) (lf 64327672045589)) (lf 1121531563521933496)) (node (node (lf 110510650499205) (lf 8265096200508301541416) (lf 110510650499205) (lf 110510650499205)) (node (lf 7852154901) (lf 91268860657676) (lf 7852154901) (lf 7852154901)) (lf 1008927827197329564) (lf 3211529)) (node (node (lf 5570256915) (lf 136354475212896) (lf 5570256915) (lf 5570256915)) (node (lf 97926090784102505085681668) (lf 6567788577942053109796) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15638257863) (lf 3293521)) (node (node (lf 10537361549) (lf 1004384090159480844) (lf 10537361549) (lf 10537361549)) (node (lf 5167947789) (lf 127554758180906) (lf 5167947789) (lf 5167947789)) (lf 7584161841) (lf 14228414548))) (node (node (node (lf 1335443) (lf 756690506821730332) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 8559919828922833928200) (lf 92919941079177) (lf 92919941079177)) (lf 9003002017000365523092) (lf 14020102025499227619420)) (node (node (lf 13624254603) (lf 138550143057966) (lf 13624254603) (lf 13624254603)) (node (lf 100617327796375) (lf 8707745985290935238668) (lf 100617327796375) (lf 100617327796375)) (lf 1153045214564941984) (lf 3522845)) (node (node (lf 5704458261) (lf 1135017065582264392) (lf 5704458261) (lf 5704458261)) (node (lf 127008023060679) (lf 97867541135396) (lf 127008023060679) (lf 127008023060679)) (lf 108807456308923179341512744) (lf 3342691)) (node (node (lf 1319055) (lf 1004423673115541524) (lf 1319055) (lf 1319055)) (node (lf 1071978770998018190) (lf 13153894448) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 66528306159701) (lf 123156241973344))) (node (node (node (lf 11074084997) (lf 963856087936237596) (lf 11074084997) (lf 11074084997)) (node (lf 1053944578863022218) (lf 9002749773083725561864) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 121510733439179) (lf 2105591)) (node (node (lf 85771370446980) (lf 13422395464) (lf 85771370446980) (lf 85771370446980)) (node (lf 16711622825) (lf 8560036929110215540756) (lf 16711622825) (lf 16711622825)) (lf 1892515) (lf 3178801)) (node (node (lf 12282159239) (lf 116555749425228) (lf 12282159239) (lf 12282159239)) (node (lf 7047028745) (lf 9003056033251550101540) (lf 7047028745) (lf 7047028745)) (lf 16040960235) (lf 3506553)) (node (node (lf 1319069) (lf 14966669354) (lf 1319069) (lf 1319069)) (node (lf 7584096329) (lf 129754318340146) (lf 7584096329) (lf 7584096329)) (lf 1117027414004498644) (lf 9664299024))) (node (node (node (lf 11208351879) (lf 117659019165736) (lf 11208351879) (lf 11208351879)) (node (lf 1369155862660497448) (lf 8707908112678497615880) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 68725987057749) (lf 17249050873)) (node (node (lf 1140973577) (lf 123159127523406) (lf 1140973577) (lf 1140973577)) (node (lf 516155) (lf 101165002326036) (lf 516155) (lf 516155)) (lf 15906709733) (lf 3547567)) (node (node (lf 10537361547) (lf 8265123246295321624660) (lf 10537361547) (lf 10537361547)) (node (lf 981897982089117834) (lf 120957419880486) (lf 981897982089117834) (lf 981897982089117834)) (lf 138554371817700) (lf 1008895936393117712)) (node (node (lf 125355601207458) (lf 12348547128) (lf 125355601207458) (lf 125355601207458)) (node (lf 118211795902611) (lf 108864805060676) (lf 118211795902611) (lf 118211795902611)) (lf 66528306077753) (lf 79172354015248)))) (node (node (node (node (lf 1106053) (lf 927851479636181016) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 1062972121699680338) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510330785941) (lf 134155988795496) (lf 121510330785941) (lf 121510330785941)) (lf 8389615675)) (node (node (lf 900799099506311300) (lf 1008898683024703528) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7852040213) (lf 8707628891700623392780) (lf 7852040213) (lf 7852040213)) (lf 1826911) (lf 3244301)) (node (node (lf 12013707411) (lf 138555109113976) (lf 12013707411) (lf 12013707411)) (node (lf 125908377215173) (lf 91270471270436) (lf 125908377215173) (lf 125908377215173)) (lf 16577781959) (lf 3359063)) (node (node (lf 10805813389) (lf 1004423672578670604) (lf 10805813389) (lf 10805813389)) (node (lf 59929625468997) (lf 1044932977064558640) (lf 59929625468997) (lf 59929625468997)) (lf 7852679219) (lf 15033983072))) (node (node (node (lf 872488965) (lf 10469605404) (lf 872488965) (lf 872488965)) (node (lf 101716168319113) (lf 6567707497755597504520) (lf 101716168319113) (lf 101716168319113)) (lf 12617996332616565440534) (lf 16980599021)) (node (node (lf 13624500363) (lf 116560447045686) (lf 13624500363) (lf 13624500363)) (node (lf 1107986675685179542) (lf 127552744914956) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 942187) (lf 3178789)) (node (node (lf 954848892909928580) (lf 8265105225299742343240) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8486466154191170060422) (lf 8560118002699601379364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 136904835899593) (lf 3309929)) (node (node (lf 1826971) (lf 1004403882979688484) (lf 1826971) (lf 1826971)) (node (lf 5302231057) (lf 1098986069003108400) (lf 5302231057) (lf 5302231057)) (lf 8121131093) (lf 85771570872336))) (node (node (node (lf 13221601413) (lf 8265096193911231774748) (lf 13221601413) (lf 13221601413)) (node (lf 26941189316623) (lf 7453250292487068925960) (lf 26941189316623) (lf 26941189316623)) (lf 9224371956933029675162) (lf 2056431)) (node (node (lf 5301985295) (lf 13422690376) (lf 5301985295) (lf 5301985295)) (node (lf 11585104751532957909018) (lf 8707628896098669903892) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1990819) (lf 3326257)) (node (node (lf 84626873552489231146975240) (lf 1008926169741606988) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 127556839325892) (lf 990883183661023270) (lf 127556839325892) (lf 127556839325892)) (lf 16040943819) (lf 3391869)) (node (node (lf 1843361) (lf 122608834625584) (lf 1843361) (lf 1843361)) (node (lf 12396716463577138528272) (lf 107764488110136) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 8121147479) (lf 119856431841296))) (node (node (node (lf 13356032135) (lf 136350717116456) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 666609713886167052) (lf 1466419) (lf 1466419)) (lf 68725987057693) (lf 2105593)) (node (node (lf 3288473613) (lf 119860995244116) (lf 3288473613) (lf 3288473613)) (node (lf 2105529) (lf 8707745989688981749780) (lf 2105529) (lf 2105529)) (lf 16443613413) (lf 3260741)) (node (node (lf 14698111123) (lf 1117015860944175200) (lf 14698111123) (lf 14698111123)) (node (lf 5167996997) (lf 9003001991155533185062) (lf 5167996997) (lf 5167996997)) (lf 16913375460) (lf 13087604776)) (node (node (lf 30239724216359) (lf 1004413780731969604) (lf 30239724216359) (lf 30239724216359)) (node (lf 8929206034056162730178) (lf 8707773037675025088580) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 13872496543863466164280) (lf 954842293356625936)))) (node (node (node (node (lf 1597573) (lf 119852807847960) (lf 1597573) (lf 1597573)) (node (lf 31339370061861) (lf 15839518828) (lf 31339370061861) (lf 31339370061861)) (lf 134705007206597) (lf 16980599003)) (node (node (lf 900812294115631236) (lf 109962840309806) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 93694038668630720082395158) (lf 9395634188) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1843423) (lf 3408153)) (node (node (lf 12013756563) (lf 963870383332311094) (lf 12013756563) (lf 12013756563)) (node (lf 1630279) (lf 7231889378995314442276) (lf 1630279) (lf 1630279)) (lf 1908841) (lf 3375457)) (node (node (lf 14832345229) (lf 1004396185324437524) (lf 14832345229) (lf 14832345229)) (node (lf 1695823) (lf 891813885987192880) (lf 1695823) (lf 1695823)) (lf 16577880275) (lf 1597552))) (node (node (node (lf 1409392645) (lf 10469900316) (lf 1409392645) (lf 1409392645)) (node (lf 1044936279962468516) (lf 9002677715489687502856) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1108007568553951430) (lf 16980549869)) (node (node (lf 9887797105876965343236) (lf 136351656640566) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8120639543) (lf 9003056020057410568204) (lf 8120639543) (lf 8120639543)) (lf 1892581) (lf 3326245)) (node (node (lf 116558702747780) (lf 1117002666804641864) (lf 116558702747780) (lf 116558702747780)) (node (lf 57729259987013) (lf 8707745998485074772004) (lf 57729259987013) (lf 57729259987013)) (lf 1049465172316979368) (lf 3342701)) (node (node (lf 999887088542466190) (lf 1062972118612672548) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 6510206993) (lf 990902974870536240) (lf 6510206993) (lf 6510206993)) (lf 139104664576213) (lf 756683907336044560))) (node (node (node (lf 1105927) (lf 8265105201110486532124) (lf 1105927) (lf 1105927)) (node (lf 130853629149350) (lf 8707664918298619166728) (lf 130853629149350) (lf 130853629149350)) (lf 53332555817045) (lf 1958111)) (node (node (lf 13892722831) (lf 14362001484) (lf 13892722831) (lf 13892722831)) (node (lf 12550758555) (lf 9932505108) (lf 12550758555) (lf 12550758555)) (lf 7852597349) (lf 3506485)) (node (node (lf 10330428900450345598984) (lf 1117015860944044108) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 127556839309448) (lf 9002812839971183280166) (lf 127556839309448) (lf 127556839309448)) (lf 15772246187) (lf 3539325)) (node (node (lf 1351843) (lf 122610311200816) (lf 1351843) (lf 1351843)) (node (lf 63228026200147) (lf 111063023042616) (lf 63228026200147) (lf 63228026200147)) (lf 16712130791) (lf 138548129792016))) (node (node (node (lf 40134926082057) (lf 8265042157312772997160) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816619585683) (lf 6125057699778824273932) (lf 102816619585683) (lf 102816619585683)) (lf 123709890978005) (lf 3219847)) (node (node (lf 88520417976457) (lf 138552693194836) (lf 88520417976457) (lf 88520417976457)) (node (lf 614467) (lf 8117513229723985657876) (lf 614467) (lf 614467)) (lf 16443547813) (lf 3211591)) (node (node (lf 1286173) (lf 738665112055087112) (lf 1286173) (lf 1286173)) (node (lf 51132458688581) (lf 11408900138) (lf 51132458688581) (lf 51132458688581)) (lf 16040943791) (lf 1008898686447255592)) (node (node (lf 100617059360903) (lf 1062972120760156228) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206034056095482002) (lf 129755526299716) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 136905775456441) (lf 85769423388696)))) (node (node (node (node (lf 1597575) (lf 113257214492696) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 1099008066416705644) (lf 57727112224777) (lf 57727112224777)) (lf 1098999269653364932) (lf 16846250171)) (node (node (lf 5033517067) (lf 119858445107246) (lf 5033517067) (lf 5033517067)) (node (lf 101717107957911) (lf 101164465455116) (lf 101717107957911) (lf 101717107957911)) (lf 12987084341976450695200) (lf 3375389)) (node (node (lf 1220629) (lf 954873077803089992) (lf 1220629) (lf 1220629)) (node (lf 98531217785703672605851654) (lf 882795691481890852) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66528037642281) (lf 3539297)) (node (node (lf 221207) (lf 1004411578487455764) (lf 221207) (lf 221207)) (node (lf 113813078204559) (lf 1044936275599491120) (lf 113813078204559) (lf 113813078204559)) (lf 16309182643) (lf 7516815427))) (node (node (node (lf 4630683653) (lf 900805692481929244) (lf 4630683653) (lf 4630683653)) (node (lf 10994736874783047434250) (lf 7305649318299359805448) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 9076798001593970114710) (lf 1056887)) (node (node (lf 702640716170477700) (lf 119859250413626) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8120639513) (lf 8560027921910960783380) (lf 8120639513) (lf 8120639513)) (lf 1876131) (lf 3162411)) (node (node (lf 5838659603) (lf 1117005965339246668) (lf 5838659603) (lf 5838659603)) (node (lf 57729259986953) (lf 127554355527716) (lf 57729259986953) (lf 57729259986953)) (lf 7315742795) (lf 3375481)) (node (node (lf 6509830173) (lf 1004423674323501094) (lf 6509830173) (lf 6509830173)) (node (lf 5167980561) (lf 16375513136) (lf 5167980561) (lf 5167980561)) (lf 139104664461525) (lf 95667175669776))) (node (node (node (lf 9597689991) (lf 109962437656616) (lf 9597689991) (lf 9597689991)) (node (lf 62125695688745) (lf 9002893888271801679880) (lf 62125695688745) (lf 62125695688745)) (lf 51133398294605) (lf 8658067553)) (node (node (lf 13892968591) (lf 16643981388) (lf 13892968591) (lf 13892968591)) (node (lf 2072763) (lf 7305712375291212873748) (lf 2072763) (lf 2072763)) (lf 7315693637) (lf 3522871)) (node (node (lf 6107144219) (lf 1008919573745631310) (lf 6107144219) (lf 6107144219)) (node (lf 99740291233316286277107722) (lf 8560172046994641551398) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 13429788193594314408036) (lf 3539327)) (node (node (lf 1351717) (lf 1004418177570586674) (lf 1351717) (lf 1351717)) (node (lf 102158438002440724053245970) (lf 129754720993336) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577781975) (lf 900799097828081680))) (node (node (node (lf 92918464454791) (lf 92366493548584) (lf 92918464454791) (lf 92918464454791)) (node (lf 1089973376418857106) (lf 90169349013516) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 139103322218709) (lf 3318163)) (node (node (lf 87970662170760) (lf 14630649946) (lf 87970662170760) (lf 87970662170760)) (node (lf 1663171) (lf 134150351650836) (lf 1663171) (lf 1663171)) (lf 7047274535) (lf 3260747)) (node (node (lf 10478164982626875817996) (lf 1004418174752014344) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 51132458688525) (lf 107763548586026) (lf 51132458688525) (lf 51132458688525)) (lf 1076488969238724782) (lf 13423108168)) (node (node (lf 8486322021408760414342) (lf 1062972120894373958) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 64327135158341) (lf 127556637229126) (lf 64327135158341) (lf 64327135158341)) (lf 141303956185273) (lf 13422362648))))))
set_option maxRecDepth 524288 in
private def p19503 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f7a633c6770e56318e35d81e483c301fc25f84bd008e00ac27c8bcf05e613cc5ef817317c2134c4f5818f03c22b9c6318165032e2f6c1c78c490dd619dc395828703ca2f04101822702262d645cd81b709fe160c07a8527011f0ccc0474c63808e031a35dc203044e149c27f8b5883c3063c0c88c3101ea02fa03fc4bf097a003c00d81e10d7613e45e7803b007e2a7c5738191017e01fc0f246bb83c212fc25c89eb165a00e454f86bb18c62dea35dc1e1165a018c5ac820b18ca2f7c0e9806517aa13f402b8b9b049a1aec3854c6589e613c45968041179d078625f84b913d6319c5bd81e1153e318e123806100be003c0c782d7036d07866338b7b18c6018c5ac8c65179e078459684f317be01945ea833709fa0bd402b801b09a60e4c18486e90cea1bd418f839709e62f7c1c981d302e62f8425e84b901b614fc1b48bd681b7134c18486e90cea1c8425a858f01b62f02637c6ed18db1cf439a4c6798c6018c5ac8c65179e078459684f317be15040328bd5066e074c17a84d318da2a7c1c9809b06121ba433a86bf18ce08fa636c06316b2018402f801b001e12fc25e89eb031e06dc0c380bf00fe02045cd821110bd063e0c780f7017d31ae0c381b683c3018c5ac81d309a60782632c1d309a613e459681e184160782631c06517aa015c00d8c65179e318c634c4f91659318e02b806517aa1abc33a86b900c62d640e984fd041607c46318b7b18cf09345cd4c658d6a19fc37886af0cea1bd427e82f502e62f8426984bd09760cdc190830b08560fe41ff83f317b1318e0328bd509fa018c5ac86af0cea1ae402b81d3041607c412584bf097209122d4c27d178105ce2778bdf02e613dc59684f5179e010426985a898bb317435f40918666024262dc6f10cfe1ad42d4cb9104362e6a21ac37907260d865eb80a7153d05ce35a867f0de213dc59684f5179e010417984d302e60e14184417389ea2f3c274817286372f6c2238bd8831713ac5ee84d3097e12f425d84b713d60a3c5c88ae70406087c1058053021e296c5ac827f04fa018c15381fd05a600ac06c81b7031604b20c6cb2d0ab200e45f081d109a612fc25d82f306060e4c27d818d051e2f04573810f04fe0b2c1688b7b0136150412086bf0cea1ba4399830d0b62158a0c6c4ed09d22cb41428be081b712fc25d82d104fd02460488bd706c21bb433c868f014e2a7c0c6809918b602da048c18d05e6134c25b8099004a006406d86e90dda19d433c86fb0e421cd40488bdd09da139c2748b2d17be2f840e8853f0ac60d742d48397096a0cb418d8bd48123063406d86e90cea1bec17984b70132009400c833717aa0cb41cb835d0a8a2dec0528a9f0dda19e434782f309a6026404880b6831b010459684ed02e70d045ee40db85e6134c25b8099004a006406d8be109de13a427b8bdf17ba2cb429f833717aa0cb41cb835d0df619d43578733172214842b040db85e6134c18683f9189210141ff8ae717b62f6406d833517a9036e01284bb00420fd40b983f3096e006400889eb065a10d406d81b7031a04d21b0c2f309a612ec0128021014e2a7c01d830d07f20d845ea833717ba13a45f0840507fe2f6c630cbd9088e0fd21b0c3f9097612dc012802100320cb41b083f506822f645ee83ff09d22f8262fc6fb18bb1d243744c5389da2f7427c8bcf068213cc5ef854109f22f3c17984ed17ba0c2437686790e6a314a048c6f10cfe1ad437686790e6a1ba433a86fb0132024459684f317be14fc2b083b906b90246070801900222e44101809114b603a45cd4c5b814e2a7c0778b9a98b312ec011802109ea13e45f08b2d050a09fc5e04c5789e22f7c2758bdd09a612dc04c82f70b0231542b08c1506b931560128019072e0e641968bd498a71584628c5831735313e00c8011011d313601d81d509ca0782625c2f318922b9c0108011060a0c24202803b17b62a7c0c9812e9893138c01f84090619311e2f0814b08751c5e0df81a1093e1aa43ad8716820b11042238bd905f2163408283e0988b04f42e78c4382ae31062f88c3f8d361c743a34c3d834e069412d8653055d04de174813b0ba20a6c2f886d90eb61cfa098c4ed03cd025e09b80130261025604b800f012930ee24b84a898670bfc6194c398a1208ac150806b03fd30de618812c986b14fc1be85629867155c05783689863043408581b6985f075c11281e4983b307435c4c2d8afa0e92615c49d074930a60c880c8984f1d2437d4c258cea1bd2611c1d703d13086002800109fe07c260fc6f5183b1d24394470185f61c0237ec7490d7d1bde37b86fc8e1700140018541047d19ee33d870a983713f418f4c198cee1caa37bc6770ded305e27c856e982b1bec3a487328d771aec0f8470189ea107418a46c18cfe1c0235dc6bb0e961b025f2c7490d7115be0eb81ea8ad705140a4802a828f15bc25c856a8287051c0a1802a8b9701bc0ff4085821e09f203fc07f010a00aa2e2c5cb097617125e5c5870b0a2f925c8c1d103c11f7e3ef8b910b0e2f2a3efc5850b022e3a3eec7df1256304c49183cd0fb9304e1e383b312751f7e3ef89550fce0f2449247df982624d41e187de98270eec1df83a90fd524ae1de83c1075a24aa536c04f062928866098a21005e00cc5364a21982628b401c8a20982700c401b803d1445302e55883911815) (ReplayFast.packedGroup 6 0x157c2d585a510ca31c4187851910bd023e03f8a5b00da2cb410f817317c212fc25d8bcf011e0a3c1428ae71782043c13f82d116f6313454f81058096040e0c8812c811f01fc52d8bcf068a05cc03c800b17ae0bdc5f084d30d6a19fc378830906160dec1bb83f90812023c54f8bdb15ce01bc0258193020604ba047c07f14b62f3c1a2806d165a087c03c800b17ae0bdc0b98be109a62f5427e80e70cea023a073c6e90e520c2c2d78528811f01fc52d8bd500b62f3c1a2807900162f5c17b86f50732306a036c07f14b601b404740db8c16191c303408f89e62f7c0b98be100fe296c27c8bcf068a01e40058bd706f214fc17b84d306121bac33b872b0dda19e439a8c5109a614ac2d6855c80f300d40198c69179d002e04784bd0972002c17982f9179e2f642788bdf06d6111c5ed83890b021e7a005c08f00fe296c0b98be109a612f425c800b179e13e42788b2d17be0da403c8a9f009e0a3c063819115cd01e61cb821f17221ac433b8705068e0e3418d400b811e12f425c800b06d501b61118b9a80af1c3c3ad86948017002c5ed817317c20784047807f14b60d141818517097a12e425b836906ae0e0c48f841f08520f4422483e3023e2484036805700b61aea036c517060601fc0b98be1011e296c1a280db0dd219d437a8357072e1bac33b8687097a12dc60d8bd500da0cbc09e806f00fa08545ac406d80fe296c25e84b713d627a45ea842f065e0e7c387806d00de1a0c0db8b590d2a06e410a815300f9002e0b98be103c2023c03f8a5b068a036c37586770d0e1ba433a87090606145c4f389e906c21104223810517b22b9c2c683e107ba002c09f810706ae01e41c38385153e2f7c0258193018213cc0708b2d043e01ea03cc455123e11f423d8477107e249c49181bf0cbe127c38b871b01ce1a0403c869902a50d8604784bd09720daa18dc0eb0b020f3a0f0c409080a0ffc5738bdb17b2044437d40db89a612f425c830b080a0ffc18d836a811f01fc52d817317c2134c01080a7153e00bc06d8bcf05e60d14047842b06160d8437d8bda811f01fc52d80a7153e00bc26986f10cfe1ad40478bdf09e62cb40c5c21f1721023e37686790d1e01fc52d80a7153e026404740db80fe296c0538a9f005e026426984f909e22cb45ef821f17221acc33c868f011d024631183950ac5023e017838d01d602da03fc17317c201fc0f0858f178202445e784f909e22cb45ef80db17ae029c54f803903161abc33a86bf011d036e03f8091179e13c45ef817317c207842c68bd9096212bc04c802109a612f425d8c57061e0fd422083730b020d7c60a8560812305cc5f081e1096201fc26983df17b610141b08091060a1ba433a86bf01b62a7c05284ad16f5036e0f084b102e62f841ef8bdb080a134c03f836101220c1437486750d7e036c5eb84ad015e2dea1efc17317c2078425884af00fe008426984b317ae029c37d8a9f070e0d041ef830517be1bb42c086790e6a15822accc250dd112ce1b7807f01b62a7c0528b7b02e62f84269809108561ba433a86bf095b05cc5f081e10b1e2f0425984af00fe026401084bf0976156206dc17317c207842c78bc1096612c425784ad00fe026401084d3097e12ec1bd809108561ba433a86bf01b62dec2acc241059609fa06dc03b01b50d861c8837706c107860f08bdf0ab213c45e7807f18962f5c0538387153d312e0f08bdf0ab213c41b78bce8df712f425d83f907fe31822acc1e117be13c45e784f3165a319403f817317c2134c0488c5b085510d610d8b9087bf134c0b98be100fe13c45e7809108561bb433c868f09e62cb463280990042004405c828f02ee04b457341e180fe134c0f08b2d09f22f3c21a83df17ae02bc0538b7b153e00ec629442b85e60c141fc8c4a87bf14fc03f81e1165a13e45e7843505e6026428b84b70682160421586750df60f7c1ae834f18a910ae03f801109a612fc3948c6287bf05cc5f084d30a7e160403f81e1165a13e45e7843506820bcc04c80210032004425f84bd097612dc37d870906be0d74220839706620f7c1fa83f9060a319c37543df885613e45e782f3097e12ec4f58bd9188e0ffc1ef81090b5107862ac807f02e6145c26981d103be13ec0f082f70a7e315c1a48bd506e6160427e8561096a316639987490e41315e29f837318ad078628b855902e6077c27d807f17c22f5c0538a9f0072023c35f86750d5e062c1428bc0811f01fc5eb80af16f6150428b855902e6077c27d81d1013209041658c5880ff05cc5f0807f011e07845964c7185ee14fc25a4c498b1a163c5ec811b1781078625f84bd051e0a145738bc1008a043c015410382061ad433f86f10d5e19d438482f302e62f84269810f02222f045ec858f07fe0f7c185842b18e5023e03f84bf097a011c01584f317be13e45e7817317c2134c25c81e1153e0e4c01d8c71011e038462486eb0cee07943648203044e2d645cd8269049609341228b7a98930bcc624830d15ce0ffc0888bd8811f13e45e7803b09e62f7c1c9810305e6011c0b98be109a612fc0478ae7021e04445e08bd90b1e0ffc18686e90dd619d433b87090e560f7c2158c6318e712f425b8333066e1aee1978bd4811f13e45e784f317be0e4c179804702e62f8426984bf18921bac33b872b18e6023c35d4c73808e0792638c4f318a2)) (q (ReplayFast.packedGroup 6 0xb6a624c50903f9311e27981e6987306b407d47e181aa0962241c4830e911d7e0238c228ebb029c063475b870a2a4a3acc0470a311d4621586968e9f0acc178474b839a30ea3a4c1c9094d1d162be82588e7b1ce438c473b8cf21aaa395c05f00c206da006c00d0d551c7627385348e2f00640464715808e07922cfc11b0b3e09fa386c0b102011b9e24887168a1b076428646bf867e1caa26ec1d90fc1127e331849e812313740484137857204da252c49709491a0e1c086828d030e4c34044b3806a1afa21ac2f30965063e021818e865f0bfc197432189b610d211ec1d5047908fe0ea823e85370bd419041f185d20a6a0e9c1d303e10d7617b835c852f0ba414b42cd85ce0b32184c2f306110c161798304861b0bcc186431f85ea0c7a36fc6e70dbd1a76373869c83431c740d046e58e3a1c32352c71d0d491a6e38e869a8d9f1b9436746b78dca1ada349c6e50d251a2e372868a801b1c5400647078e2a1c1a348c7150d211b563a286d48e231d1438847398ea21d3a369c7510da51c8e3ad87228cfb1d6c33e470f8eb61c3a370c75b0dc11b663ad86d88e4f1ce439d46cb8e7a1b2a347c73d0d1d1b263a586c88e431d2439046738e9219ca321c75f0c851c963ae86428e471d6432144b58e4612d2390c72109691ab639384b48d571c9425a41a18d5a0682354c6ab034119f635481a0801b19f400646738ce60032029c05308320c52218c493086110ce249843298270ef4609435f85ee0d7a1f0c2f907c130be248849e97830bec5e04c2d839e1bc239ac1d90e6929b617d8a6c907f0bec41f491f83b6247a257c513095d19d60eb86748c17072c305444985fe1122295c59f0a550a5617f8294827f072409f416385ce058a098c1d702610f7617f83dc83c312640f04c1b80a230ba0f2c1d703c9079e0eb81e6848b076c122424383b6090a189c2fb06250c4617d831088971264225431585f60c521b6c2ff06d90d9e17f836686cb0bfc1b2408583ba02121d1c49d07450e8624e83a0874f12741d341ff83b207fa0fdc1d903f508060ec8200848f076c123427983ba09e213ec1dd04f90fde18083f687e30c041f841f983b207e221fc49b087d10f624d843c8877126c21d427b83ba09ea13fc1dd04fd09260ed824886630bf4198432d85fa0cb2194c2fd06510cae17e832a86d30bfc1b4436b85fe0daa1fac30107e910de24d84368873126c21c44538932114a227c499089d113624c844c88a3126422844a3892e128a250c4970941129e24b84a695eb0bf457a43ef86020fba60ac49b188d039e0ee80e697f7076461c470180a61c025f8c4e90b852f860e582f097b7054c5ecc71b0d331d1434c450d83f207fc286825897af095406e80d501192f5626185c28db71d1436d4bc189e20c525bdc65904a606da57ac06f0a260cc2573c0dd01b200aa185c2f30615129623f84a4885f0f042174a5b94b6100c1ff8aea94b72bd42048bf08e3f1c7c0be86a78dce1a9a4f4c1650055279e38d87438e8a1d0a4aec491037e11a424f49278a1214d2490c063008a0232309c4f90c25247e17f855709a11b1637286c4907f015418a47e18a221cd23cfc01b01191cd603181fe87df126424d83ee8a231444286865887e70c041f9472b89fa016c294807d0d131cbc38a86888e13076428481fa8e0b196c2d6862683d7075c27b81ea8df7095c37ac57b0aee1342183c2f3060d09060ea809b04811bc633882f08d7f0d1426c830a8d77014409646b98c9a191430446a192a2257422d89548d0f1974313468386fe0dec5fd468180761a0230ac1d70c291a0626f830c8cff0e4c26f854105e6075404d803b0482317418646798e2a1bc233bc4f70b8519d602681e48c2b01340f5461380aa308a1d2c51307491846094817c8c17035407e460785e60e1426f830887d30fa433386588bff0bf424e849b0661172e0e680c8895319c425445a98bee17fc32c45a591b6156c48441e983ae01440f444a9892e073c254456381ae03ea295c11b07ed0a66174829880f301e4375451989da308a259c035061112c617e806901be0cc2257c29d074912b6276804d1845112605383668883126c2b5802b02ca06da217c3cd076a1f82215c7510d410fa630a861309a10f7e0e580c981aa03fa062c0c5002203220fec1d903f90f760538368874b07642e543618cde0b14178432f8aa60da41b280230c32134218dc4e90bfa14d2080c1cb02010b3e24e80df18590a56053836a83e70bf412d83a500de0cc20f0c61907d2113a0dcc4e70a9615a20c6c1cb01fd05ce0258c310055058e3088163059d04fe24b84810949039e2cf811b04f9023e06a81cb01f101fe25a8c590ac501e63a5868680db012c096400b80162f742758bcf09da13a42738bdf031a2a7c5968be1051e0a145738bc1021e0412005c4d3097e12ec0b98be100fe296c03c800b17ae0bdc0368b2d03a2087c0478b5909fe016409f8bcf068a039c33a86b903e60a54147828515ce02145e0413f89e22f7c03f8a5b011e2d6402c84ff00da2cb410f81d102e601e40058bd717c2134c25f84bb17221abc33a86b90e4207cc63882950b1e31242d44107839a19c461d408f80fe296c0368b2d043e01e4269808f09e22f7c5c886b30cf21cd435786750e42002c5eb853f03a2145c0b980db17c22e6c11d858310de) (ReplayFast.packedGroup 6 0x1bfc1a982291242038405b46ff8d8a26f450186c113020e6467946ef84462752362c49b093a26f457a89fa8d8301141148063012519ee2028a1885c30b8450c45b38936126468642e18076136424b8499080a343c37787270cf6107c4b4896b08b611742d9896d10a6162c2c7858d05c230d44ef467b89361264180852b02220fdc25d8c61136a0a144f0444b8936127427f84fd137e2bd44fe4109821226943808a130cf61944360844b0d85105624b849908c21052361cd0b1415112e1fd844a8d830dfc685849913e21a0e22188d88cf7342c5008a0513de0fec1c888d4882b11a44a74109934a0fe450a841d082a24bc4e386c5142e15040848c9f0596090433f86c313e227bc4fa86c1145d04262a084d5082a10741fc868314061c0c4f88443145e1bfc33d810913b91c0e1ca803b061a1ba437986ed184e1a4c63689308d0728144fa8683007633842c189d68d8b284c50a83f9083a105449789c71406151468089f1088628bc38186ff0d8a19ec08489dd193e0b2c1204d018a8a0dfc26c803b061a1ba43798c270d6e28bc68089b10642274a64fc595186b043c13f492f883a0fe44978a1713e6284c17986810dda31b437986930dd2309c1c9803b142a13545018931813a14fc1af809d186924be2778637193d17a624c849d089114062f487430e49121624b849b125e0ed4498431f8c72121202ec05d0a020c7a690c4970932065c2434d1f8822342a195c49b093a01941a4832a9a3b13c40294d1b86f60c32209c4131a11346624d8499093a0d9c1b2802109920fda1b6c499093a02bc2ab836c891318e42444d17893212741b38365002212e418a4d1587560ed440d4815902a0f0440f4d1389ee1852688c49b0932341a687c391061907ae02881ea86230ccc24d849d142a26041a2833f13e627ec1958329001e12dc1884d0d82220fda684c49b09323422685c59307dd342608883f09a0f0c042954d0589e61d7a681c63b032a1222674c52719d201ea680c4f318c133fe24c849d0a960d9267ec0650655338629f84df19c1279e23585ed13ce30ba24fc1d903ae08da233c49108ce16ac24f89e70bd933161118cc49873068c61c4cdb8a1233c2517c09d06fe336a516ca2f050a0a1c5164a2f945e0a3c51e4cfb8a0e0cb2225c3d108aa112c221837f128533e62a6856899ef152c1b44cd98aae0daa62ec4d519b231745c84cf5871a16042b04cc38a7e16046614cef813a14fc6774cf389fa0cfc02d831e99e30a740ff4cef87020d7221fc5e1087d33b6194833100ca0d5a35ec1d304d21b2c35e4ceb809604d41f0c021018d0426084859107c118d631a84ef0b9133a613081d299cf15042b04ce58026338e01080c099c30c3466fcc6f0ac1337631d856c812315040484cdb88860d7a1a3c34709fa016c293807b07720c7a66cc4fd0b02336261ac0b908ca30d266cc33b0a4d1a2603d86890a4d335e2c385268def1bdc1ae4cd58322031a669c035061601e403d4cd1896e1852667c13d12c2333661f815280fb016c03e4ccb8992170a664cc751955331e04d80b68493155c0578248998b160c2934cc386e61582660cc5d0a4d32fe2a08720997b08940f44cbb80260c52067c495019e068265cc51300de080265bc447052932d627a841714d932ce2a5856499631354657c5830ac132b627986149957026c05c4ca989d2171a653c049069a0c42652c0490629328e02384f7184507e603181f885cf0b9c307872298af315c5c84acb808200f4565459d83b6076412b45998b3a1662650c6491875327e2a685648e93173c09e84328c43011c015417582ea1884227473d8cbe1cf2069c0d101a600aa240c4810cda1d22251c1cf094532763368c3a9937174c0a081f09933072c64ac2c71929325e16e8c588dc71b6c3714c958cde0bc20b9c0a503b605ca2d2c5a51209324e15c813b0ba207c2648c8cd100e2414459851d026d31f610e8bba887f052c21f496f8386055a4b0c5cf0bd922c609d813d1161046608c8115036d156e2ad890e8fe70f8c21b416982d206da33ec67d12dd1fb63f6896f0fea0edc4b147ed8fda0f341dc89608fdb1fcc1da87ec81bf15f406f83a692b7050463e46a9811603fa33ec95b0756258a29dc53b0fe61fd41e087e88a7714ec1e183cd12b514ee4b783c512ad14e629c84b70a75039602180be81c7057417381bd01ca05ec07180e90d521a640a740e58d461a7c34c867d01ca053a63fc57d18fd15562aa8246991f18343144c8d8d361b720b1c27102c5322e23381c30e79124e0a0849299130a443698696990f052c21e4c8584c22292641c26310dd1cf6617873d0c4d124e24982e70ba609c414c86438dbe190a640c30105fe113263fc0df04b531f62e9829898f7006c09647518ea205ea63cc2c305e2191c32481f504b606c4157474581be1d1263bc309016e31d634986f298e714a460c86ea98e30114634c72b0119319e0d680fe97b306fc0928bd912b931960a182c8890719a42414441817a1102631c16502ce00aa5eccbd902b116662cc865898c301442b74c5d98321ac2355c6c10d55072633881c9094e065c3054c5b83da08e262cc25504b615dc12344a18c7619a42504c578d6e1bca62ac143055d314e04581008553050c1544757828210ca353c6a70ead314606b80fe989b018c0fe4c4b848a))) (q (q (ReplayFast.packedGroup 6 0x26d402d833f08aa0bd404d81d109b6087c093807d0d7e1a143458c250e6233cc14d85270b9e19841478289024217b433987470dca102c1ea872106b6280a195c32b143a100c506432b880e0ff4508431d87f20c746858a13080e286218eca1307fa282a17cc3f9107d0bde1138ca28597125c24c886910d61174412424184521cd20f5cbe50d09062e0528244816f2694001898d0096064405b40fb8936127467e409189b6086c66b400d812232b400640b7816e031a006c00d0122064c24b8499090e00342ae8a0b001a024407d818b03d503ee0c9804d01f6185406384b7003217fa0f5c49b093a27ec668832883171954006841b0c96180420c80910326115450a831701f604240c5842d1432285c0f585810bca24da0f5ca1712e2285424b8499093a1604420892d126a24cc0af839b0dcd062e24d849d090a24a2084c33713e503ee20c834e8123000c4c6407f83aa135465f400d80061944325800d00fe18f427b8615131901fe048800d000601fc05980fb0cae19440da81af0322185433a8c1b04b60b9425c84bb05861aec0428021189503ee4c789910c4607ac4c940eb84fa0b6a03fc091001a01fc50a40b38352192c178407f98c212e425d85b300fe286c4eb8583121901fe24b8499093a0d9403f8903016616942c184590d4102ce5038443141d01fe24c89d113b2274c1be807e812300340018a150ca2192c24d8499093a261c07589a9134e135404889ab0c7a188c22489a105ee14fc1be87a10f46254c22189a30a56266c2c784b518da03ea048c0031a26261a006c003001901fe2218952801b32b44c64003800633fc00689a480a71034685400d801a26d450a8a170006014c03f855d0122282c2c68489143102464f9836d138e0bcc2ae84d503aa1504505848914320ffc34086e901361c8203fc36d138e014c50a807f0b1616cc0488a1913e6162c2d98a0b0b22278464f8a1307f60b2c33f407f80a628544f9807f013713fc27e86c480ff1354509839300760bcc2a081d5096a1c8403f868f0dd232ac23a8680812315040ea84d501360bcc048844b141a0ffc2c6873b0d01026e2a081d509aa27c408489f505f20e54311858d00fd02461798405012231bc340405380a628641b689c700a6345c20c84f9082602c450a80b30136282a059c65500a6192c30081b5092e06a424e80fd0fd9026e2c682f90a82075426a841f142632f41ca8623137a13fc03f4053883a345a006c003142a0cac1af800d1352026c0298d19141d026e24d849d09fe13f434940538136136c0e88499093a014c29e83648137026c01c84db0932127434686af1722062c101820b13062704022892101c202cc0bb8367016f0084096405385f21bf439082410b22163416589e3193e287a006c0b713320d7c2a0809b000602dc01c8a1509b6074424c849d1a320d9c1b289d30032130425c85ff139e13f400683950726275c02989cc801b0be424d8499093a236446988d707b60c741ec800c86bf000c1b680b713890cae67f8002864333045c840b7800633fc50a80070d6631b426d800306da02dc4cb89a90a8233d205bca15016e0c8468480070d6631b435a86790072136c24c849d1a2e0d9429e832b1436283c4fb83fb1a1d0cae6578393072a27d2190c0070d6631b4357803909b6074424d8499093a34641b383650132006429e84c10bfe0c842c18caf11f623fc4748795072a283418889fc86430fe435a86790d6e00e426d81d11436283c4ff8d0f05f213f44fb86ad083a163450f40b7942a02dc20c8499093a0d9c1b28019098217fc05881b5092e06a424e80fd069e1f7205bc0070d6a1a4401c8497093212741b38487013205dc07780b28007285405b89a50006136c01c8321000e214c35a86790aba106420d832a864302dc4d28003064200e44e889d90a7e0654393809686430c8424b84991a050c8650a841b1a3a00e426d855d06561bcc35b89d5000f00e41904003816e26943f1803b1262285401d802d0aba25ac00189b112da27c2001c02d0006106449789b48007135401d80070006001424d89ef139a042429f83810b0632bc3998c270e420d7c2c683d907ae27e420d896492d726544db47e38fc625ac50b499593ee25b620c892e92d702dc4d284970932065431d848a92d30e6402e49319a3a27ca497c4f906291f8e3f189a5016e214e24b8499032a121a3f1c7270a7e280a393c0b7134a10641fc8a1509aa15743938a0113a227bc17c85830726337c3404727816e269420c83f9142a0e044f9858119c11c0e3998c2719dd1c061a284348dff13fc02c821503a5062e26d818a8d2727fc57a89c08913065424b84990836122233dc54d048d15762078d08865727cc5018a1914160ffc68d431f892e126420b831e81f715742c18998816f02dc4d240eb8936127427f84fd132a2bd44cf40b7942602dc501837f0826282c2218499093a24e41cc89fb016206d40d484990656260407d80eb0fc5107e50c85e713d50c461ed831d0ce50b8634a870f0865042624d849d09fe13f44dd8af513d902de4f986550212192c3008a13142a136401d83910cf6343c37486f3184a1a4c50c82e10bce27ac05b841f1302085402c831101d6334a20fc0450dfe26d414289e11a22043c20f81328dff011411781e4816f280c04e803b142a126c24e89bd15ea) (ReplayFast.packedGroup 6 0x2cfa243c7a904c21ff217ac89504c21f020f2c7c504c2225a07cc1cd097212dc2e5862280f70b5c0568c5880a3192432984f709da01ec24380510c06242c40482bf17b9014627b84ed097212dc1768051121603e4117868d0d5903e627b84ed05da014448581e50cea011c07c86ac80a313b427b84bb058e0b1402881e50cea003c009804701f20bd2356c7d301de03c453485e5144d1a4e32786490d251aae3d482630ff1121e2c284868b67195c13e827b05a6044c0db4593981e2bec1438bc48abf065404b44b3814a0952202c19708510e3e16f827e85eb09f417a8a5514d20a1c519430d99061f5217ac4bb096e07fc13e82f501d21ecc10784b3158e0a1c5aa42f5956e29d41438a9c80f7121c03d85830c9230b45f08295920a078e3e981938786237203dc4870b0613dc27c84b909a6193c324830d0406089411781e305da0b1c161890b101201ec07080f904da1b3c39b819314ca16bc2d688f3121a157c31e82df0a7e150423d82f5052a293a0c9c58304da1b3c39b87310d9a19e425c84d30c9e19240c985af0b5a23cc1ff890d0abe18f416f853f0a8211ec17a829516f9064e2c184b909a610141a283ef07fe149c1c783f9024e13fc5b78193159101ee2c184f709f21f4c2d9859301de01ec51246938b5e16b447986811219164e45a8809097617946148593146e296409182710d1f20dc16e88c28b67160c3e9880900ea233c27684f906ad10165b184ff00b21af4125824d03162e0a186c58309ee13e4028886d03ca19d41088223005a011c2d9890b05da03e440487d304ba228c2be88e9061a16bc2d688f3121a10142aec3b712090c362698a2b149a297c51b8393087a049c091830d19922942243c55d090d1a1615f880885830b0440445e58c9e19242d685e5121919fe32b8191186d164e13d827d05ba338a2aec5870b2613dc27686530c92180c33f890a81f315740d880f88b27161c34284b709ee164c11784b905da1a361ef86228d17035c2bf4685896e13dc2c9822f0fa61a1407780f114511a1625b84f70b2620242d9890b0fa6078c1178c2901e229ac51a85ad0246243417188368d0311fc31e459380a221b40f282110446003c0238a6b1496164c51a467f8016179c6084673990a1f52334c8a704c21f5a311cc510afd17a647b85ad11e9179631e8197018916ce27b84ed0b4f192432986008b270a1c6788a568b1f049c419458d84c61eba2aec4b9096e30e407c833701aa15fa295c5d10be101e601a80788a0b0d2c0328cfa896b0edc474407b870a237203cc07b00f210d2259cb73041e29a2258c87104c61f5a243c4ed1819121606a825487031214598838114f512161c9837914f9119e1c2838d14f5064e0c98cea83d700d41a280590dfe07ac03d4461895632c2225c4ff0682149c394872f17ca19e46108308887b12e425b843c80a301440f244478e7e17b2221c0590dd21bcc3758be50d163064674443d84a207f400c8244885b097c46741f3896207ca20fc03918b9107632d84668837135466244158cbe322a1b6c50306d9104e01c8b90881b135466140cf85d6033a205c663026d0ff627283fc880f11cc20a44058cd21292201c2f30d010ffe17984b2801b047c00643fd80820c221fdc1a3035a03f21f8c0ef01e2288a1f7c4d90e01013e027875c87b7150411f43d9888e0daa1ebc5e1190d0f5628185050cb10f4e2758ca686fb11f41be43bf8ba20a621cdc0a5014209621bec3e302d6113a19ec37d06860cf45f3437d94c20cd452e436d8a8e139c26841498a160cb2034c6530936052421e8069036d0d961b283c9078e0eec3f3436586ca1fc41de87e486cb0f2c1df895483a713fc0e9435f86be0a141418af086bf2b7c1478bc286b70d6c5e6828f15c50d6e1428283160508ce1198758868f166413f4337893a035c0db432b88d22be218ec3d308c22bda148c27105210c462ba84d085eb029412341d58c92193c31e41d18cce18020bfc1bf02f905e60df817e81730dcc1cc893c813328241b689c880fb089462340378d8a0bd40d481af0932127428b807d1a3e07444c68a0b000600dc08f831f0332284c0bc831d0656280c1b6836719fe271c04c8a1703aa0e5405c884910860c44346432b88860dfc424431d892e126c24c884710aa116442b41d180fa32d450985e91406347c50584430d8a126424e839903a102de2248a0280fb145c03e80b685f3126c24c82f78b260fda03ec2f913e601f4362810909b200fc18586eb183226f418e809b0a4e0bdc4da821b13a90c762c389d485f31b144f9807d0212136401f830b0dd63064379868b0dd2309401f84d90d8a26043778346853716542e1421f9102221c1da888883a30dc449c41218802282a03ec07d024227cc2048a18824304841fc86c2824301f420089f280fb0fe403e84bb09ea13e41f781211372100c4d841218d8a01f41fc84bb07de13d419584f11a42345c0e8407d87f21b1403e8049178229b468b8121136a074626d8a03131a285c1cc87031985048603e812105ee26f2090c07d07f2192c28b80491782345c53686c505ea026c32a849d0c02048426b8a03131a285c1cc85810a7e33bc4b185a70f4a1aaa090c9c3044e184a03ec3f90d8a126c24c82f9063a29b403e8cbb07e101f603e897f08060c7c4c2407d823e28841fc8d170606)) (q (ReplayFast.packedGroup 6 0x734650419b8c9e192422a84690c7a16fc4794183875623720b4c169095221aa0c0c1810336060a0bac5ad0cba1a8c35287430eaa1c1431586410bd505a6380886c82cb0ed443140e38cae050c0b481b718b205940fb802a819b01440ba81490afa1f4c47480cd185a1572066c1750de60864102821b042e033441b87d3029215f447483b7120a1254404812301c6242c0ce81bd0c7e055461f85ee837b05640cec5a30d25038e09181bd058a22d409d814f01c61a5434b88c30db21ce416f81f1052e243431f8641050a11d431340cd8292086410d821705ba0b8c486880911861f4c32481c1019a067448585ad0cb604fc479812702b106761628481116a23cc09d82710b62049c644814e819b03343e941758de605242be819d02ea30b4377417588ca168c13184350432081410d82170d56048c0ba87c1058a0c34330815888eb1154251446584c6086c10284350432085c355812302ea1f0416286ef061a19840ac85ad0b5e12c414987ca82eb06ec091813b029e1a5434b86d90e720a5c64d81f1050a09c43e686410f860b7c258868708aa119423a87cf0f960f8c0ba419d8de605242be82630f920864102821b0976192416e82e3038e0bc40ce84e9076a1f4436782c50e051b3e3e1864f0cae19243e0827b04e22d5426e8a54833b1bcc17184b10cba098c32481c705e20b7410c82050436085c25d86ab0d9e1cc418685ad0e7605662f987470d3605560ac819d02a91cee093813f0f951cc63e182c509021f0413d87cb04e216c40938a5916ae248457246cf829215f43674727833e05f2381c13f0b891c061e08860881f103c21d46ff8c9e195c324865307b62dea379c86d029215f42c645eb8b0617aa377c2630d9f1f44366c3b50f9116363d983b910c510d62c68824829310d443687d304ba228a06ec7fb1116209c44680dd111101be0fe806f0afa052235fcc4f0fba15f412246bd8442083458846ad8ff60afc44842b78d5a0afc15b880c8d5b246415a88228d171ef43dc8681876a1eea2f2c06b03fd149625c84b70c161a2c07e44b381461af2139c59f0561059e0b3817105c9032632b865301260b2400d872b04e6032221ec0430d75100e117871487e3035c0c641fd80de07f21edc06b0d7d0e0632786570c92194c5fd8b7a86af1b3c520432981b212ca18ec4ff0dfe0b0660e85268527193c324868084eb16bc0938afe80f706b403d825484e70b4c13f40dd82460c72034c57d00d101fe2c38585160101ce09385af0525014602880dd00e601fc13a827312161a1459642738a6209ca13ac649119e30b45f0890507921f4a03fc86d00fe242c160800a80ff1924329807f04e71924329860880ff13a4302407381ba0acc039807100fe0b0c163880904a722d4485813b0c9205840ab815512de06ec0938905106e04fc4794189892623ea0b0c5d10d2a1a6c36c8747053209c446182df121a196c2d685ec80ff01cc03880dd00a2058403f85170a720d2c25489051216198c15988090386311447d80cb87ae0b2203fc05101ba01cc0c4816105da12f425c84b71012094c043808100fe15fc62680d701fa0b2433f823d0176032a11ec65318ca00ac1588117066d01fe02880dd00e60624070816110da092c13582c90d8e07ec37e824b121621b43ca843d053a2cfc5a08b19164e146c2a0823d04ea01fa129c161121621b44678523167d06263e9886d04ba05840fd88a30afa23a43e9880905920bb425c865700c624841508253011a06dc008804900860edc48284a311ba0da40c48381106e048c560416185da21b432786570c920b1426e880904e613ac2978095168203840b0824b01aa09ac35686cd0086011433c8a7f157a2ccc093840284e7193c3248657058a137443681fb967e08445874161901222d425d84b9096e195c2bf88a301ae07bc2d98b0704e2230c16e883702462ae40228c3681970ca441b40c980c60184158407381ba014417680c909d201cc163890b05ae0582039c0c905da21b4065890b00e620220b0c7d307e217940788a4680e713a416b87d300e6097452388a30d2603362be84b51209032e436852f0de62022064c2ed0192080c16182c70472202445a890b03da324c36e82d7116a04ec17484bb096e195c3e981c1019a228c10080cb001e00640358067036e056c35e81a1131203a44bb40cd916a0ba4327824b0afa094c128826711d216cc3638495019a1bf40d0815b05b6230c138816116560f6c58a40c985da07ec404886d097212dc064857f1146097462887d281930324436890b0dde233c3e9807304e613d41ab427389f6291c18785af11e507ee43682ed096e0b1445a880904e6228c0fd81ef1622088c51c4273819222d42f1886d0f2a12ec26987d300e629145218211147210f41d2825314761c0451f85b3066613f451e852504e601fc3944701919e1f4c03a8a408de7233c03b8a408ddf01dc2918a428dd319cc373c2bf090d1b963e8826310d5156e2ad88de8d9f083c58746c381e21f241d687c68d7b061c05f44358d7a097c13187be86f30de421a468d8ffa097c3fc432982462af206ec05101b90b5e25c84b70d1903762c28b4080d30524194801901ba01a462c82d704a91ab6049865700321cac35684848d7f0a840ff46bd8f66098442e46bb8146061c06346ad85ae3162311cb410b06) (q (ReplayFast.packedGroup 6 0x114413f814b07ee109c06e8593043607ea100c1cb00a20804133c08b05ad0806324803309ce13bc3298601040103362c3835b019a099c5a342018c92072c5f080510066139c27784b9096e195c164806f0afe035c16b8525010e00e435d81b7053e161c2c9406f87be035401981cb028e0b8c25b843501f901a6037806882c3242c45a8837027605840dd8200848b18ec2144235824620f2028c033046a014205fc6010591014602888cf00a224141dd88dc80a300cc11a8051017e09140a440518066139c27786530c92180402842018246054a028c0510066234411a8051040109b603283a284cf0a1c1478b28819316b448440518c922f842f181cb017e12ec02880c900861492132c6490ca60b1c30140bf817e0d94129c235006509162be87dc84770f1c0f242398fa2098445040bf806602fc11ac4a1028d02fe64c80bf11a2326405f820083db04ec330896f0b0e039634d87470a5502fe330864917c20b0c15980bf00e207b446688ab0386161c07241ed878e0ef446d40bf817e073c65040bf80a200cc27984e7047207b411d82c7058602fc468803309e6139c11d82c700a20b0c11c81ed017e08061e38906817f02fc33087c5079a324205fc0bf07961f0202bc05702ad077e04b8274837b04f40de40c38276048c06141bd8632173c21940cd86b62afa061c1bb0ea2054a05fc51d017d00e6025867e806712fc06680390066022c028c1cb05ad00ce25f8039019a00cc03880511012030c1598c990586094a0cec143055a03e608b81b680a312fc0668039006601443ff80c3056601c464c82c311a222ac33085d1027603e4466896f0327161c62040f9897e067401c40e58ba204ec6214051897e033406182c7097e00e40ce84bf007200cc06181cb019a0b0c11a82b300e2014425d80f901aa039207cc033097e03340618235056600e40388051097612e425b857f01ae03962d980e5078e201a072c5870b120f1c3ef890705060a140ac40758b0a2dc41268b88806701d401980c3097e0394066403380ea12fc01c80e1019a080c02884d300662e44078c6b30d9609b2061c4bf0072020e3248be080eb12fc01c80f900ea0ecc1e383f111cd01d646683b507e2232201cc0cd00ea0144041803903be1f4c0788809038203bc0618c2d03262412061c80900e214c415982c3058e22d4485813b0ba2030c27d830f11e616bc55940c39216168c06181398cc6055c61f85ec81e30144066808300721f4c03a853103be08e411d81ed05660b0c1638809116a242c0e0813b19261b7434d80f102ad01d602880cd010600e403a40c582960aba02ec6b30d96099a01cc0c50a6206f401c857d1796192432986e70c1219ca01cc57d040214c410182290b0a0e5c19984d3027200e45c886af184a161c0778b710f8e01741c38c0106922ff2100c3970a62080c0ef84bb09a612dc11d823905860804007801b064a09f41a9830f048a04cc37c8a210d6e2e42122c4f5061e04cc232835b19e60d7a0dec585097212dc2bf824b0406134c558803917221acc36580ef04c904e62c38ab4818b161406281bd046a08b461684b9048a04e42be81e501de0f1c3e84245951604e435f857d151e079412683cb0f7d06f606284eb037a03bc3e283bd0f8d06f65148aa7068603c43e240c58b0a031462782030972134c2c38ab500722e4435a8691037a04e407783bd0afa331c1228b88837b03bc3e240c58b0a077c11c81ed04760b1c16185870b1204e45338ab50afa03a424040bf8cc204da041c0cd00a2020c05f80710c9203140e382f101cb12c440440c38952241205fc4750a62080c0ef84d3096e08ec11c82b305860b1c0f680bf0402092c40487d3116a242c13381c1192604ec36486dd0d621a6c5c88033007a053a041c0cd00a211d425e81bd0106039423a81bd0106010c25c84b70aba15fc3248657018a030c0e380210142029c17881b707460b0c191814c8abb192402180c50186071c194822905e106f623a853103be12dc11d8239058602fc0de8200817f195c007801900ce01ac05f81c718d506f62be81bc88eb11d403ac7d3119e01d461683c9120901d6404807509630acc16182c704a5120617a8673026e1ea223ac649018a071c0cb84a706cb04e42be836503c904e609c88c907721f120fbc54103ee15820c3c041030d07de39987370dfa1adc3858b90837f0ebc46e41bd8b0a161c3618a6681cb010c05189e901c904e61e583b30f9103360668139039614920cdcafb05062f120c4cc0d155e0e4c5fa418798ae0ff20bcc0bb030e06f209cc4a9027105a606386bb014a1bfc2424139819a072c02881690432085c05884b9096e195c0fb890503120b8c16f8837118606fc0cd815d02f21a8c34c81830afe035c16b80430d7606dc09c88090246053a0c4c1f700a205a432480cd17c224140e58217097612e425b864f0cae243432f818908ea15fc0c580d705ca0b5c02186bb05b606dc14f85b288eb07dc48281838afa060c4744189839612f425c84b70ae20b7405d80bd030e230c0de860f0afe0cdc0a1856b031222d2232c1df145a28dc1418a58861b0ed44018bd911c507de0b4825f019a12dc18681f7039612dc16b84358c92072c5f08043018e1aec05286ff17ad0c3605d8187037a07de45083c1113106f60e5864917c2035437f8c96833b) (ReplayFast.packedGroup 6 0x43c2e380510b5e2ba20c1c89b04c21f2a034c069033606fc2be88e9030624141a98077119d11963a58904888f04ec21fc2b904d7174413541bf83361f4c0cd857d037e23a221ac2b3185910c600b8025018d0f960e78c9487a3160c5fb4365954a0f745f6435b827617440dd826a86a7022c2e5432597be2f3c1c98a9e86330c640e0826a8633174413581270b5e06ec2f687af0e820b7436982910f85059e3a181670b462582135c1270b5e0a520cdc4a90afa066c13583b311cd09ae1e3819b80d215f40cd41fb858e06f20fac2c318f207d461e41bd8c92194c29986088337066c46688e7077206f20cdc3b5079a23240cd87c8837b1f440cdc08b07bd06063c6878f09a105e6021809282cf174c0a0864f0ca61c4436d83d081bb0a1c593408f838604945ed895c80df2f7410d8b2c80d301bc03488090afa05e2034c06f0afa01a4474807787522372034c1810af6192406e81cb00de0ccc034803303ce0c345f08537011e01dc0fd806f006603743248be1061a15ec0e5833300d2060404780770a42079c29b82c906ca05a459f829d0d82066a047c57b066614dc3248653088e038c159857d059221bc0b3808f0cc2219c0de85cf0e1e1cfc2f841fb858a07220bcc3b31005059e21f830107ca1bd20acc12702b1023e28e852310d901ee18c81c880df037418680d5039619245f0857b0066194c0c0806f0a6e1e0437a8167119a023c071885f119e1ffc32482b30592234428f866100f604fc46583531059023e06e806f10be1ffc019857b0a6e079c0388431011e048c0bc882c82cf01bc2be835a81c716d4300406f81ba19243a5818101ba0c3401981e70c922f842bd806f0f2e202443689050dea038c16285b5116a059c232860b11f605e441b81230649038e019830d0f2e1bd42c5824b01c209ac3638809038615f4474849510da1e543c8864903962f8415981e701aa15ec2b885350592242c33180e300f605a447d82510b9e04f4622813912de135c28d821b0d2a1c844d98b190a861c8a071c86d101200cc0f3857b00e210c4047812302f220da037c18101ba15f403780e310060ed440340e38c922f8407182c502ce0c3401981e70af6072418d81fb0f1e22cc37a846511f20c9409184b510690c9632481cb17c20acc06a81550d2a1b643058c9b0072081455e41fb8c922f842bd831b056615f433281fb076a182c0bc812310610c360ed81d9090907ee0e180d5039605542988699069a182c38d8039185e115421441c98c9e195c324836509ba05a627581fa82cf19240e5803303ce2f842bd8071041e0864047817902d2003c0ff8b0e81c719240e58be1056600cc0f380d50af614d4164832500f60d9404381c90f1a1e3c48388f90a3e19846228b3f0376081441a8b6905c6038c0b386fe83930c943248be1056615f40e4407b8cae052c1eb8c15036e0bf41f2807b03b21bd20e4c1c30cca161c1da88eb188a2392037c57d00dd05662d781588303060406e81cb01aa15ec30581c9086a03fa0c0c0dd090200cc0f3830d1012241447981270a4a049c3248be1056615ec0aa86970c1610ac0588179030220da186c4a10c922f8427d82c5039600cc0f380d50c9e195c1868807024e149429884dd0c1600e455e8205158914c606a81cb011e00e45184525839603540388219011e00e455e44eb843613aa186c6650c922f8415980d5039615ec2be830c894315f425044b582f2182a218c1cb01aa12d2186c3b50c1603fc0bc8071061a20c21e8c43112b60f4413785a089f715f43248be1006615ec29a82c909f623ac1da890689f719240e58be10066079c2bd851f167e08145b486ff053a2f141418afb030a025a275c20516d112d603882190446023c01c8abe896301cc10c8154894323c41da88e2890315f423ac06f10d9037625480dc884f17cc31f85ee81bb15f406e842688cb193c32983e5085e10ec2d083a50362051412a82d104f111463b1876109a1111e3b6876f0de910be1f2843681bb03742c682630d99109e372890484cb1744132441d8b5e17a2205c71b0e321d0c39c85ed0c821c120dec86310de06f443343f188e216c431543cb8b5a0b9a1b2ca410436298a1afc35f06870d0c47383a911b50d0e1dd834286bf23341adc8c90756231a1a9c1bb18890d0e1d888d2864b088c18cc219167d0b9e32d846b03861cf432089e685af070c20e85ab0c821052166c1bb02460a5666685ec830311a40c0426585ce111a129c6d90dc20a5c12682cc847b052c158403380662024129803302cb201c1e08800817f048c093885080a3048c2c740338066051c02884a100650146028803309ce13bc05f81650292099427384f302920a5417a867304720ad40f6858700e2316c20542018c860efa0b2c1650afa0804028857d11ce0ee43e8420180a210ba05fc0510066139c2778201017e052416182d7047a242a16bc673047b0afc00540bf8066139c279857d047a02fc028826781ba241211ec2c303ea08da05fc051017d08063248653058a180a0b2c90500a215f406ec4b50fa502fe377806f82ca21aa028c1cb00a2099c3248be10066139c2778653017e080432481cb17c2014401984f109e6139c27784bf097a12ec25c84b70c9e195c162814705c60b7c31d806f0afe035c16b85250102021c6268039047a1aec01080a7036e))))) (q (q (q (ReplayFast.packedGroup 6 0x19243a5808f02c902c60ae8610811f04dc324874b00d2023c09b8c99033e023c034813719320f040ef408f80d204dc3248be1056603244528183032622dc09d808f05c60b7448788c511be156c32e860f04e2094c3a6862907e211ac47a813f120d023e0648649026e2f840348183032622dc0e582b3018620e461d81230276241c332808f11ea02c417a815b02be11540f089008193192409b81cb00d2030c26184c90afe035c06580c9094e065c07e40c9826e01a4065864905ba0b8c3308be1056603940c980cf1142242406488c10b4a22cc307827102761894129874c81cb067c0f283cb03bd032e09b81cb0c9230ec32481370396053c16f8be1056601a406180e50b6e056433081750276032c41a88c10376048c1388153191a0efa065c0cb055505d6459882b02460bd423688ac82b304dc0348649032606fc11c40e58cc2072c5f082b301ca0ac41558175019622ba0a7c1370396192461d8069026e19245f081cb029e05642e8813b05661984135883501920b320acc2b3039609ac459414f8cc22f841598193033e08e40f281c305d103960c98159033d032e0e1813b0cc2048c2c380e502a5030e06186490e9604da061c649026e2f8415980cb00d200cc327857104ca030c17182dd0b8609ec164814f114a241c45b890f118a199409d860f04e2124c12988fd0e9a0df4480845b0b0a323a0a7c649026e0b741718be1056601a42b886610402033e324813703962f8415983c7019e01c404581ed1155033e1da83c101fe035c46940c384ca192409b8be10566032c0348033019e22944838839116e0bac24881c30276048c0a782df118a057413880c303aa168c14886d70da2068436c824f052d030e0ae845508f605fc480869f0dc2058a058c0c3078e02c462988d0829f20e409189070cca243c23782f4819f0994324813703962f8415980cb00d2066c4508835116606ec09d812305ae0b7c460815d04e20efc36e86a50d36033c0bd814f11ce02c4038856285af032c1328649026e2f840cd8835024622cc2e8813b0376198415980c90529066e324813703962f8415982ab04d6192409b82df038619845f082b30c9e048c17a846d0336168c667831102ba0b5c45643118cc2048c17a845d08aa22a445f88bd05ae0f8c0ad844e8337192409b8be10566198409182f508aa00cc327819a85af07b406180710e1909ae155826b117207b403883b501fe035c47642ab905607b403883b501fe035c418426b8386198417442658c9204dc5f082b3019601a4019857105560b8c16e85c104f6099448388f5121e23142d8860f0829099633082650403228446088b31212032417582710c1e04ec2e889e5040109960e1826511ee09ac45c4265892216b416b88af04ca22ea155c649026e2f8415982ab120e23d441c866502e90aae3308649026e2f8415980cb0066171c02880970562070c1558311106609ac41543118c9204dc16f827b0cc22f84159864f05ea05d422a87890f0e22bc45d863d04e20db42c38ae2856323c441a835b116509ae09d826a85570aac47b817510750aae0e182d705d220ca0cdc19b0c790a4e0ec81dd0555059e2a8818a8197059c09b80690c922f840c982b30306032c11c82e303ca04fc03485ad033e0b9c0efc86104be2262065c0690c9204dc0c981830cc22f8401982b302ce194c0dd8123037e168c2e18ccf05be0c440a580cb0a1607f4158859f182906fe0348649026e064c5f081230376060c33081cb006606fc15986530632067c0cd829303ca16b40ef8ccf0622052c20784a68633048c0dd866100d200cc17481e505ea11540eac19b03a90c4644e825f10cd0bd60dd8c2f0e361c6434c842b0e4e054a174c46f0b5a102c6174239904a097c41441e590e2097c4534167826e01a401986490396064c0b3818302b2067c2e381270b5e06fc0ef855f094d077e2c38b02837f140c29a419f90d6097c450419b8a8e15a20c9c2c317c105663328be103960acc0b381830b5e161c1da842702b21d0403886d301fe01cc06b821910c5060e452825f10dd05d60e18123011e11a44ae819f0e3d059e44d825f10c904de0348149037e060c03484870ae219cc33081750472066c24881c303ca0c442e7813d03260bd417482b902ce1c942c383cd0e3604dc29587bf185e1d1c12784550342056c22281e10f9d064e03486490292121c0f28311027a19cc2e781750472070c33082c305e2071c0ef86e90246064c0a941e580d219cc0ba819b098613242bf82390306194c1e381e5064610ba0bac18300d219240ba4311913a09843e64175985a0acc0e78487027e077c25381bb0246115423f84770cd205d40be815f113e09843e7419b80d200cc11c83b5079a066c3e4423b8af20c420efc82904c21eba0c1c0690292060c0dfc3e504720b1c0de823a833715e42ba8450830701a40c18149090e19cc330819b185a0acc16182f50276174418c419b80d219cc0c186490292121c3298239033606fc17a82c305e206940e382ad0b2a077a0dfc48703861984223419b80d2121c11c81c3030619cc33081bf033622c421f82f4833701a43248149090e00cc32982c305e206940e3819b055906fe0348673030608e433081c3037e111c17a41bf80d219240a480330ca6052c16182ad05e2071c0cdc6e90ce6060c16b8669071e) (ReplayFast.packedGroup 6 0x2d7223bc42f027f04fc19842438a9a090a238c4711616084459a4471843608145af446f88de086c1028b6488df2ce41088b0c88db0844540446b81ae10ee068836887db0bf4193814508760fb42684465859a2c241088b2e859b086c16644638736031a223c36f088d1186254888e88a31bac376844f983231b42308526888f0e1c554444581de2aba121c67b048602a412d443f87360b4a110c221042e2cfa21cca9f17ba01745964437827a015c3a4443581aa096a217c5d908750f961df8274847b178411e427197260a0c56e416384e2058c371895a80b70f9457a402f805e016a17bc2f70e8a0d9a0fbc4e1040a09342c281f68857139c2b243d988520f64212431589ea0c52213c427104220641d6881c884f345440a441d850e2c9220ac0d5090a09640db857b0bc9104e16285db0c110dae2a5836a816b31d405a440f870a302a205c4e707e21592204c38d070a2a8a0f1c1e315620dd460243f1898212e429a43e7898e12fc29a43e5982a0e921f1c4ff0a4d0f86422894908de251202dc0e900b50f2e1e088e6837b0dbc0de83fc8097012c66a416f89e232ca08ec16f02390f262ec8436877f16f42da84d086a3010c1a843a98cde18221c7c34f194a0d521b1c7bb078a223a14ac3e3052a1fcc21c864d0bbe06ac2b584d106c6114a1bec1cb036d0db61e2879a86bb186430e84d0825f035c1d34015802a009c097435b80ca0d24049435980ca0d3a1a9c0f7066d0d46053802a867f0294015432b8142029c615431b80aa305a18cc38f00721662189c479094501de0e580768623176c32c42f7815e33620fdc4cb097a15b20b4c16903f50b6616c855481b330cc06c836885eb166c2cb865881b3036412c405d800e086c02e4131846204c2175c4f70b910ba64f581b685cf175c2ea84d0839b073437842758bb21802132c66f17c1084e1328275043a084c58242d789f20c4a169c59d00562b9c031825a859b081410b8b5a856310a417b8420839307245d342af8efe1e040154265973e099458e427382960f5c60a81fd04e500de01b8a148557141c1a58536852f139c26085490b5214d202dc05b0b06135411184fd067e1a220efc4e503bd0a562ee842e85231384209427b8cda1d2a062c5e1018907f628981fc84c3010c130427596a2081c591426b98fa2c82132c20b1691098624180c6843308641c2838d06e62a82100c57d05fe0804071425397e62ab41bd8c028037004c00d8092849f0e0c1b88ba48473234c46d83b511b9086610c8375070e2fba10ccaa706de2aaa100c0230de9007600a801d012507ee5908bbb04162d320f8c4e70ad107be5908bbf051e2b5a0f6cc1307760ea44af41eb88c611b44b341e59532082c54141e3871a0dcc55441e180e6204a0c1c1831249073e12681ce83bf137c26c8b4483ab136c27084e517f9073e10a81ea83932efc2048ad6837f004c1f041bd98be0d720ddca53169a082459041b194a62eec10a8b4c8337066c49141a3875624b207cc1dd01f102e65de8bb117762ed42c080b883430dcc1c28ba4833f11744a1419b925624d20c9c4e5030d060e1da891c82ff2e6c5dd85e7177d0496092832a82fb0bf417d835082f72b141268acc81f303e401541759016208413087aa82cb0bc40d282ae80e70594039881082cb0f1c1d9881c81f3195c08980f882c3073406b80fc82bf070c09c415d8a160cc20adc36f030d056606b83a281ff188c03f828301fd05561f3843a82a7161c2c28c0c829f2e141268b66827f072c19b40ff978a160c5e340e5870a061a067c1a5019d038e2a783688197165433b40c9814602840db408f822e0b4c13c40858346319a03dc1a501c901de06b86a880c301840a64073876a203a034cced069d00e603980c91932023c01c88cf01961e5c3c9807300661924329807711d215e42ba853701c6134201cc073027e3264065813f00e6023c3cb87930066192432981cb00d215e42ba80d709a203f407f85b5007218041a5834d0746109465b842880d301a404788a310da01cc324813f17c20b1445a81ef0066079c03d850306361c242bf8b0f16da1324142828f16a60214562413f80e601a40fd81488197023c40488f3019201a404788a300e619245f08c9905660b1443688b503de119409d81270386054c34a86990db21c6c0f882970c7e09c44ae868e8193023c039806902921f4c1f282c7120a0f240de88ce80f701ec11181c8816308645244073819201cc047890a80e7032c32480b1027e032c21a80cb0162023c034864900e5030e26184c90afd01ce4798c2d05c60b74486841d1186196c30781270186237423887050ea61a6436a815500e60a4410c88b5032621b2061c1490fa60b0c0e080c3116904de47188d506b223ba058c0cb0c92073c05884a50162032c0e7808f0c9220dc48681bb0246129c22a847711fe057c306817d0d4e1c12061c13b0ba20a52058c0cb185a0acc047883711e606ec09280c310da04dc16f88dd118611cc05886a30d321b542584137811e23cc04b85c504e9030e15980c28197023c404808f1216023c0658904819f06c407f40cb8196023c06740e5836203f2067c64917c20acc067883705c624342d682e711b9033e3248be10566198c09182f508da2372065c0cb011e2412065c08f03c50326047880881870b0c0b0408f826e)) (q (ReplayFast.packedGroup 6 0x3c40728b91000200f456184ff0582074a072c6b3089e1ac2050c021018a0864672811b014203941b98389032e2faa050c0a101e32d840788aee8237056c23d8bfc818b31fc07180c481e313fc01e832081b712e4665409785b20bbc32c403380ae02bc032800718fe096c329815d0aee00cc1f64089910a0edc44740578696054c00480db08ee04943fd80f1023621cc159831700e2022402b888a8113002406d84770696049408d80070692002c03a81450ff60ccc09c8891012e02240888889024e04ca09cc5e3059104962548125011623ec191826682672af457e80e515d5049600482c70249015e2e9813d00ae1d5a092c08b0236002406d82b306960d240058075062e01c409288230f5a20342e784a9028205d43ab86630e261c3c36f873f053217b42f883c3050a0012092c13d024a10dc48c85d3026504960e181c109521fc208dc0090586002406d8007020611dc159831700e21fec44580f1058a10dc4484103847a046c60a40f18386118206dc22903f903166198256815f07640138006812f051421740898bb2055203ac1d503be2cdc26a8b348013002c1a4834b0666019417e84a9001201d41018089093e08dc28985ff018a036c64a866f034e071c20986091972194c2ec85d503e609640578557123e0efc26985b9012e030424680f1064a06242078587075203bc538828914f503c60818623030e03c2081c94710362554092884c8083010408140f187a203c2062c34b02a60312081cc57061503c62c28bfc818b01d4005834b0692242c10183330d0a2f3c5ef8b2d03be039203ac00900ca03c41a583a500ea02a6337841280eb07f4125800900160d2c0548043018a10e411086ac801312a417e80870116072c5f086470c92192c335866f00ea07640fe83a501aa182c3f0839b033a002203ac08706960bf423b80070042009c62a8153011601c40818891111e224c43981c30ba204ec15c85ad0271002e17e81d7008e100c03a808b018a2f84323866f02a207f423b8007020622440108c5510e60ae40058c2282a319d430540c58696054a03ac07100ca0d2c023840303b6089c003815300ea002c2b740758752202401081d705fa07040a882b7018a07d403a8c550072043c13b86470a1e0bc419881a7038e30ac12482bf10b6244c091817a82a30c5c64a866f03ee071c2098609027a173421987130d3a054415a823483ef19bc20986090bb20ad448b41db808e02a20abc119001203f2099c2e102ad01fe091807e820b21f443d83b510fd03c60038013011902a6032808c80eb009c010801305510016003847706920ccc599800501520242002cb33066601d4184803f000a03c2081c08b0ff503c61798b0f14fe2af427f844b0222043c293824b049a2cf4593872916321644390853d031502a607886eb162630641f1407586661bac60c852709fe2c3a003c34b02a602a403a800709b211dc199810316822dac02084ff0641040e26c8477066603941c280f1161e29fc225824d00122c62054c075000e136423b833300ca0bf40eb8047005602a42c1838501e2040c225891106522a1a081c3850b060ccc23b80f1008e13642288607060a00fc1fc813302f6002453940f1870a160c26c8451012102ae28785d9066102a65b580750b0e0bf403281d7008e00ac00384d908ee0ccc27f85270e5e19e40488ab106a20294050830508960c241fc824d007e04cc56740a186de3012048c38700760c22003c00706922fda004c1db00ca0bf4021833e800f001c03a858309aa11dc1a4833308f213fc293872f0e5a1c1c636800903b60284048840d1661028600481db00ea11dc2c184d5066611e427f85270e5a31b41a4806505fa011c01580af081a2fa2004c47700ea160c23c84d5066613fc29387290dfa2f94004834916fd0026126854103a6002411f409186920ccc03282fd06a2119c53d8ce701de2c5c1e78397186500b61178ca2800f01d42c184d508ee0d24199800717221ac460c852709fe2d72003c03d05fa0194199834908ee01d4003802d1586010c081402d86920ccc27f80910e521cb45f28c6d18421034126802d03b60414565402d8086019417e8351005602945be400789aa02840038b91150a00b427f80910e521cb45f28c6d184210341268aa109022a32050c58309aa1acc3588c6d1832149c25584ff19620e34542407588ee0d241a5833300ea07540508189030e2ff455280ef0b0a03c414840a186920d2c03a84770666019417e8043015200ac0ed80ab04ae09541868649034e30ec0508b5f17fa2e042c281f70ed20f0c3d340a1899e12fc10080a081570754055815b81ca3032055c1db16be2ff45c08585049a1e62054c0a5014e02845af8bfd170211ec0fb40a183aa02840ad8c06814311ec0c3407586920d2c2438075015202840a980a7014a2da46068b87049a11ec48840a980ca0bf424881d70c4102860a98189090611143f340758922121c1a5834900ca0bf40eb8047005602a405080ab0432237403a8898890f0bf4243849103ae011c573449186962cfa243c34b04b62cfc02380330add120e0e580fc88f70e1423d43a98f5a0ad415f87db0fea176c1d44477869611dc0b4448183b602bc015447f88fe084410d8b1288ff2d141028b7088ef080c38a413f88ee0b2411e813e88f70dcc5f644798692) (ReplayFast.packedGroup 6 0x1a820a2c1df092e12640f4819f109502de0ef8455035206bc05b8199028a20ba0f5c64b03521d3a0a2c49903be051422e81f5134905164d28455035e06a405b819903be125c4258123103102de4d2814508aa125c05b8d11040207ac2d289e3040e0a0c68989b683d711540a280b7040212640ef81ea840f278c1438a1e84031944325863d05f20b8c0df41fb93c207de14189b4816f07dc24c849d016d07de50581df09321a0a0fac123102d07ae46c845b11c105160a382e303e607ac22a849b093206fc1fb84230289067e1da884d08ba25420a2c1df093205140fa8469033d07d64248457108907ce26484bb0ad107ae31b814683d3077c24b8499093a24e449d845d1085077e0ef83711405077e67f8499093a112450b83951319051624b8499028a213c425845f10b1051624b8499080e05144a2401180221c5a0edc04318d1005e276801683ab13a42fe829a83a712a40e987690f4e0f0c3ce41d383a60f341b641d38ece0f043b241d1824629ba0e2cadd15a20a1455d412b87d604ac210415d8a5e14b40ae41c387721a0200bc23103d1002e00b800a8383005c1f241a7802e0efa0d2c01706a1067600b835c8337005c14a4187802e0b4a0c0c017088105f600b8c6282f7005c17340f9802e03e20bac0170475034e00b80d282e7005c0b9416b802e1bea0b0c01707d1050e00b81428057005c015415d802e1342043c017010e10fc07e415b883a2c6a0abc1d703b205a209ec1d703b204f40b4415580760c1a012c4df0049054605282d880ab015416b414f8686066a0a2c47303d504f626784bf0bfa170a09dc1dd03b204ec09e8771047a1dd20a0c4cf097e1724300413f8f061df41868793078a1d8209cc957127e0ed433e41358a1208b439a4133882e2f02094c4ff09b6082c2944125879a0f043e341118bae1452078c24f176e0dbc5d440c188a6113430b848c812319ac5f040298052085c1068b0e80532c841038b4c804b0cd41cc809118be33ba00fc33506822ffa00bc2fb05fe1e1400b801f004a2fcc1b78c02804b03c426684bd099613143c584a908b2060200fc01f032e005a00fc785097a132c17d82ff024a337410c401780520bec00b8301003e04cc088801f8f0a133417d82ff003e10c409286350431007e18082fb0f0a04d421082ff0c72007c0fd8218803f133425e86390b8604a400f802505f6005c17e80c101ee325433782f1012617f41a7412584a604945f4837f154504d60148017025904ce09684248223005c014813502221e22094c2fd05f60cf40be8029003e009400b82ae824b0ddc1c88aa8823b137c1bc40b186ae0814058411b83262c82088c2fb0602042e52d8bf915fe100460440f38142084a078c16b190103be16285db055a06941b04041874a31fa000c04100020252020c001008201940bc860a817f072c1b040418002010404a407585ea0fd2020c001008201d442f83c710d901d600080650126011c05f8074808300040328093008e02fc0fe8169000201940bc804102c221aa020c86b00020194196850f098633f40208039003607f407d8671185a1964164823d05aa09fa072c3b510e903362358218817f01040008538815f2264430825f11b9028616686bd08c901d60fe816880af015c102846c80af2a2410d8a7680830004032827b039605e41fd807b000f0cdc1af40018082015c0038001069601941718149010e072c31b81d10ca602ac06b8c2b0eba03f202ec63703a1016e2a385490cb1001e02d800708ee21b202dc00700b6017406a803904b5017602d800708ee000403883170d1a12a4435885d0386051c437803903960b8c33582df0c7618bc1788243029e0acc16482cb086e19642f0886680b70524020c0070002015c01c825705be090a019c4e50081001e1a5805700ca001c0468043002624840008d050a2617fc1a482e300b618dc06682450065016e335831880af051c000403d95fe2af41428ae08067001c49081fd04960d2c019803d017e04a43fb403d94e62bec02e8abc8067001c49087ef100a214409180ef14e5001e17e806503b2144c2ff808701160e940fe80d50016001c0e58be10c1619243ae87e1059e055c02d400b98c607140db80fd0176050a003c001011607f406a80650a2617fc1ed8007004200e43f0867b02da0df2004c5470a9a1f82003c08b03fa021c03281d905fa0022000c06505fa02bc02b8001010e001c004c02b00720e6c30540078042001c000808b00ae00240058513095e0f6c019811d00b60bdc16740338016144c03285ff00ae000406a81cb0231002e02b800101aa00ca003c05700020354045800900ca001c088810f02160434005825b0a1604fa005c08b00b60d4c305400780ae000406a808b010e0024057806505fa001c096851307b6318c0e285ff036d00061a58153000100161e283ad0fd50006004805700020194022808d045231fc254826680030024159831700e2000423b85130482001400584a9058a1f9c482853b10120edc21b88e9064623ea005c0f30fcd00163e984a907862412000c009000208a443f87bd078612a41b1400180ae0d2c1a4800b00ea0ccc003802100022cfc00280c5007a2cdc1b78b3a807b0e141b98b30800331fc12580a1030e00045768bfd007a2e4435986cb18da09a42b080ef0a7a14fc1b24001830e))) (q (q (ReplayFast.packedGroup 6 0x21f2103c25d04c6244202dc4ef0c62016a102cb4b04162c7a0e7cb9516922e5c5ba81cf1731080603181f901aa1432009c0130f3d07fe3f3851f0fd1064e46e88610a3e237a0c2cb2d179e2e6c0378192821b2b645918283171d01e6086818500f105961628164839f0cd40e7412b88fa04aa0b5c16b061a074a065c547019507ee1478ba2813f2ec45bb8bb5013e2d320fbca9706ea2ed2086c19f021a01e2012ca97174e2ef45d88025176907d646d87c7076e234a0b8c40917ee0e1c55840eb82e203aa0f5cba7164200a40c941e9966608145ae41e7975e2c7c1478ad483cb07943ad8a9a83cb0e341c38bac82e30e0c1c48bd281d72f8c1c28bd0804300840b880ea83bf2e541c38a90837711bc1b78470836f13d401e4115805e0454030413d827a1dda098c42100fa0ac203ac07d00e9047e08f813081fb03f4005816c82f32ec419a8ba6824305e40db8058817b02ec05e802a816302c40dd4029805204820aac20302d22d345dd8715042a294a05ac03b016a0552078c0f107c22d3c5bc8bb71752073c5d9417380b205ca00fc01f17ce0cec5fa41db80920d6a0eac1e514f100ce019807d0849073e1b7809f8a8a027c1cc86f712d106be5dd8341174d043e087838706de2a520b3c0430e2e059a0cdc4290336122a0b3c18f035d052e20586330296102a0aec61f0c36057204bc0a502ce025a0a5c14b0e3906de21e808480b7016c2b441b58ca619243024181817606020d9c113013506be02184b3000505b606480c6829b05b4017811305b5006600c814c835300e43f0411989821cd2056c2ed01590376000834e80ab01540ff403d807a046406e8b428107020c3f041a780fa0fca0d0c24b027e15ec2bb8199834e169a0cac553006105f62fa85fb00610536010814c82b7092c09f854d04a2056a0bdc62f0c6600c20adc15b0acd050e0ff817d028600ba0b9c14d005d056e0bd8036826304c40ad416380be09b20b0c289051a2c920a5c62f01650516089814c82630a3c138412197362cb41028b588137026c13e411d96422b5c1418b8c823300f414782831791043e5498375174903960d08bb906de2eb2035c06b021e1ed443b812f01c9043e1e383b30f7604bc441406b90f2223c3de83b1025e2212033c06b00ce00ba084c3ad079500d60228034815b0a8c1508097015a00ba081c5e1029609cc081802b01a605c401740038006076a02dc00300b501d60018074812f000c04b400b8006002a07dc003082903a600183468193000c06440cb80060a5a05bc003062102ce00183d48137000c2cc4099800605ca03ec003023101e60018c7080b3000c395405580061442029c00309b900fe00185a8806f000c0b04035800630da019c003186100c60018658805f000c0db402d8ab225a200bc063045a3122007c3cd1105003625d8534800700340018403016500360598003026202cc001800d005a192c32a8a150c0226f4362822500fa19d4164829d001d00364ea8003002e0c6c10780b3000606644d28031005a003424d8499143227844f984e31a0e01e40988a14802f02cc00184031301003e059800303322694016800d12f6081c4c5802f1395000e00689e1006a269408780b71426065401b8981136a02cc2af800f00da0fe420c898d13e6000c0f4801713f626f40ef8209006500de00680b7142600d44f089a5021e06540cf4035805a286414789b4805b03ec4da80b3016e284c31c810903aa285404d80370b2a016402a80e90912014c01680cb05d600d42f183f9013225f44bc84d9042200fa04cca15042a02644ea4109801a278202ac0fb016e284c31c800d0666042420b84f500aa17242ca89ac821303ec05b8a130c7202cc00689e1136a27cc0ea802d0242285207dc11d142a03ec02c810913e604861a28980821304844f940fb81f601644f940fb823a285418181210666042407d4121823a00dc50a820b01d202dc509805314161004019411d816e284c31c80b3001a07544f040e9816e284c24489a4807f31cc18540178456336a006c1eb036a06cc0d481af05d2003413781fb0806003400b803f09ee079c006811f006e02dc5098053142a080c02c803513aa260404cc09909b227ca04cc9f300f3026c1a2844302420ffa02cc0b7063e284a01fc017142a0a1c1378985007e080c11289c313b6047430a899300b20c6c4fc405981d2016426c8345039e01e41bd8098823b026c26984f309f2081c4fc8583068a149c18e872f049a19e408e8098807f005c50a809b050e09bc3098675188e27e44c98207068a0e4c1f786eb1832058a00bc13103ed00364d281eb007e00340a289ae801b003401f80171369003e0078c7a807f02dc5098489007d003605b8a130912003401fc2851431003600689b4806b07d401f803512e907d64ce803112f907a624d849d0a0e0cc20efc981067227ca0cfc0450259066600b800c82ef130462641638836276a07dc0fb13f5051663084ed001902de0ef849711b602dc0bb81e903be12640cf40b7828a125c0ef819912aa127449d85730932253c24d894b016e047c32581a905c6051c2d2895912e619740c882dd1322246c001851703ea0bc415982c502c624520fac4970932253c306849b1296123c4ab85cf0b5a14020ccc1df093212740cc83b51272116c17189408333077c24b849905c6) (ReplayFast.packedGroup 6 0x5dc0494013811a018c050801e8023007400283d30c26010400d8011185a011411084748023007400280490022004c0c3401b808230b4054801d000a01241e9861300820024008808d00c6028400d8bcb10fd007600286130082007401d8047185a011423a82bb084d011e0248a91163a0e2c1c68b9d1742347409981fb15a500ee00e800500920f4c3098041011a018c079801e803b010400e8c2d008a01ec00283d30c2609ac23a401d800a01240ed83d30c2601040048011011a018c079820b003705bc1b5831304110016020801b003a011c002826507e20332002c01b008e07940048041003a08cc01d805909520154002820d042e037c23380171625011e00481b9003900ee0dc8324803b007402280570035007600d805f003a000406f8148803b006c02081df03ca0364682801d043a007e6168054803b29e41c38b1e803700ec00084a90036011404e401b8036010400480ed04ca120c1f8843a803700ec00084a900820d3c00f8095003a006c0708be1008a034c3248069008e01ac15d81848077010405a804502320254199803b0696037c00b81ea807702d4020800906660d3c032839d073e120c08c80730cde1ae401d81ea80e70d3c00480b5073e120c254807101120894039834e816b12a411c409381e611d203dc041173501e658e8ad305062e2a02bc00900be182c24180d108d633dc26084b903ca0624626875f0b0e015c436405f8012004467b81e50312161c3e983af11d101060498041012a0fec03d84a903960cdc49581ed0346053a02cc0010556139c0f240418126016425482c50082184c1e9805f07f601ec30581cb03f2058a02fc04903b60f4c00481d3011a001402f80b68083016416284a90126002402083fb00f6182c0e5848303f20cdc068846b08ea038c67b84b90aa607943af803f00ad010602c82c50cde12a404980090022046402a8005008201e40fc8103069e17f42fb80ef07b2031425481c9016a201417181e701960e1c0e8410380020d2c0ea8387038502de1d380b7062a169a05ac1e508560d3a02cc009095201641fd807b0c16072c241833708d611d426084b907e231343af816880b312a4049811900b205c405a800102960d3a05aca97070e2e9a02cc05507a6012402c4093816a024a077c54f032903b625481f4819721443d883cd109d02de2a78579033102d625480a980f60fec0e583370471027606f8209040e1f9c12f87d8812712a410940798026067c0e3807881130ccc00481db073e120c5d38119023501ce254831706460e7c2418bbb152e14ec0ff851f01da206c21b894c80d30784039881f0762208202cc08d00c605a202ac36307860f043de402582c22aec1458adc801f071410f40098952003c004802503b60f4c30580a903f2184c0ac8030807702dc02a402d976a2d345dd8b2117620cec4b48c1f025100960078025005a086430580ae805b00b4007800909ce0222016c02500020d3c00f8059001d00960878025007608cc03481790059022613280cb0ad101a601d800f0a0a011606b84828077009408780090bc62e9c54b8b4d177606bc01d84ff09b20c243758c1902aa14a2012c10f0012003c0708ba7152e2ed404e80450466005c2848b21059e14140bc8bb1004a0e6427381bd0a8a056c5bb4045974e2a5c01d8bbb035e136463b4009801e0114000815900d2184c1e9803100d2003c04481e309e200242b44089801e011403483d30c16313425b84c10ad2054c46e4069808a0004007806903ae011c28c834f0036034a034c00f008a00040ac806901de003c022800102b208e2034c00f02ca003c0228001003e0d3c02cc60b01110116007807b07f602d40eb80470a3234143af8613008a086425b84f70c16072c0698059066e006c034809302720b240bf40b582ba003c0ed815907a62eec5d88bb503ee11d409c83990a3e24f2049c10303ba08f2022c10f001e0384031816b003e05641a78093008a2e9c54b8bb515ae078404e8123024e02d20b5c00f0c1607f20aec10f001e057429c834b06660594016cb21174e2ec45da8b4d005a0ff20b2c60b002d0576087800f00f60fec305815d0396058e19b803082bb07f400f8159069e060a007c4a9001e012404681630092023403183d3023200c60b48474801f12a408c800f0062086410240e98cde176c0b240318232003c0008095069e0854297803101d103be23a844703d103a60a481f319f205aa018c215012a04640078001069e004c0e981350bb600e433780ef006205740744215812a04640078001069e08540a58218842b04640078001042a07d2059c4e917e214d4335862d0165085601c83a08233025402385190c260852007c4a902320124046806307a6058c0074225857a14ea08cc4a90231071615d8804823f047c0e24119821e084a02ec05d028d00262608009189900161338125000903665d58387153103360668482818b00e400881490082031408c80d880af11fc238839300ad086e071836906ce18740be40418082037a0c3c039030e052210ac3590119084e46e812511b5034e069848284172a5c5de8bbb176205a420f8b208307060c49142058f8e218413188dc801b130c006400f82d2003a0e1c2051755022644b842d10bd01be110806e801f1a2c044868b0386003a0bac175074d082643f87b7079a)) (q (ReplayFast.packedGroup 6 0x1a007c8cf07822332006c00d07760ef4482400d91b60f1c46e400b8472042402e89048013084c004812507861f4a004c7d1078a2412002c08b0001000e0338c488003000404a800501ee0482000c001000a12b4004800d0006008c034818f0016004400e400b83220052001c005001600040048011000a0154040803100060004004800d0a5a14bc256834b069a010c00c81bf02da031c0d281ab014a0e8c00b800f007219bc074826502e600fc1e4819d00e9003e64e83330392004c333800f039e047c14f803a802f005c5fd81b5010d006605e801b0079004e24680f0801b0014005800100120034008c5f90bfa0bc2006c001000a0d34021800d0046031c0258404801b001402a80f5010200240068001193a14b429784ad06960d340218033005602f40648011007203a413280610bee04b401b819a802300cc0368011017e0062008c42507ae039c08f400d80020d34002804303b2018c00b8003011a00cc015808701460e040da4009800a0024005c0f702cd00260008009001a32a40028167010200041f881f1000600241f3800d095a0d2c1a683330086007c0188011007212a421a812f00be0f7400582c90041002e1eb800b01fa069c02881ab0182042c09b8af2802300940c5801300210096194825b01f2047a009c00b018e029c0094003835a03d4001401f800200141f3804300c604d400b808d01aa002c07e80c717f602940414009800200340598001000a015407a808100120f9c256834b069a010c019802b034a03241d180310952007c010c02908e9007e02082c88027039404f4009800200141f3834d0086018c4938017011a13a406a80330056021c051864907020bc2000c00500aa004c0008039004a009c00480f70cde19d401880e901ea010c35d802f0366007c0db838e803f009400480e90cde001402a80f7002600e407a80430d7600bc0d98435015e00040978111004e099433a8031061e008400f817d065e011c23f837308dd008602186bb04ea00840cb8018804f0374009c013000a009c0ed8055001219d401285e3071e12e427a85a7025e0f7401640278026076c012800901d219bc002805501ee010c01380190792104413a4027800a015407b80090cde010c00986bb061e076c1328031004a03a407a80bb05c6065c0a380210b6a10441e48173004e05d410d80b88043108c13a81148027001402a834f0012099407b866f0cea0204018802501d209ec07a80430d7600bc00980210bea007c02282e3028200d2022c0c70032029c19180e5047100d600280f501ee010c35d802f006206040a2811c804319bc33a80e90b4e06cc08f4013869e19bc13280e904f6012400985f50b6a16ec04b8021027a055c3b983c10ef1008601a80c700320b9419381c10c3e008201ac181017a065c09581308027169c3008013065602aa018c0f501ee019200cc0c7003205b2012c009000a010c031808d01ee19bc1b0805302a20802004c005006a076c02a80f701ea12a4004802505e219241d386130125009616480350c26076c00484a9000a015407a802500720e9c0184025806a184c002805501ea020402180250176002c0ee804b0239009601a80090952001402a80f503b6013c1d186130061002601a80550c26002402b8091028e054c0224009806a184c0ec800500aa03dc040805705e20244324805903f21cd401284b70986170c0044059800a03d40ed83a70086002c0a3804f0171015e002805501ea03dc04080430592076400582a102d90116037886c806b001402a8045010200d400080f505922f8432483a70cea30b40218475014207e410087350736130412382dd08c500d61648be10c9219140028675012230b407a80f700d6015c01a82e500b6002406d80710e6a03cc21a805903160532038c4b717a9015e15b82c917c219240028675012230b407a80f7008602ec16e8191028e015c079876d00b2006c08685810fbe0a0456d406b85922f8432480050cea024461680f501ee2e7c035803500b601c40798059003601e2038c04308c607e2035c091032e051c075819280b712fc0ee84cf0b86047a022c0dd008a001433a804300aa020407b80f517c2024432386450526051c00582e501fa06fc06386bb034a029407282db054e03cc430404580b60114034c13f0eda097c3c94045800a016c02a80f501ee0204021800b006a00e433a804500be01a403581bf01ee010c01581a501920a840dd80ae80d7209403f886c80d3010c07a800b01ee031c06482a502f6051a02dc00500aa03dc07a805b00cb064401a405b8566001433a807100b6076401184bf03ba133c11e8157023e1dec3b5813b0eea168c2e185cf04c2057c3bb405b80aa0204002804301ea002c0df80550102001402180f70cea00ac0d280c9053e0a9402d80e50326043202dc14700b6047a02cc005008600ac0d2832b028e0162012c0f501ee0264012405f8d1a202202ec3ab11d10166072810480af07640a1800b0982091c100405582ce0012024c1a10869011e07f886c808b00e40d480ad0869010614f803c807709f413c809b011e030c16880fa804b0804242401f8bea0172009c42500fa004a00ec1dd023d006e08b8113005d004e0f781d7005500461648009804a2e6a002c0090082001430983d3009200740088013185a182c241804508d6) (q (ReplayFast.packedGroup 2 0x41c00280130319002e0e680050396033c04283370015004e06b8474801f01340074007800a072c2548006801b0404002c4a9000a0032000c35503fa080c00081b10026088c1078b688027298c0d882111491003e1188518801b003400788c68023004403b82ef0e96002a008c2ef03961d2c003c085019e) (ReplayFast.packedGroup 1 0x4a90012002c002801100160034000800f000a0f7c0e58013010a000c0584001800e00141ef80010027))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19503 : (runProg 6 (evenMask 217) (s19503,get4 s19503 0) p19503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h40 h44 h76 h86 h88 h90 h94 h96 h102 h104 h108 h120
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s19503 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z969,Z6608,Z969,Z969⟩,⟨Z2145,Z7794,Z2145,Z2145⟩,(R Z3118 u108 108)⟩,⟨⟨Z174,Z5285,Z174,Z174⟩,⟨(R u26 Z1291 26),Z6914,(R u26 Z1291 26),(R u26 Z1291 26)⟩,Z2387,Z3333⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5410 u22 22) u86 86),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7170,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2610 49),Z3668⟩,⟨⟨(R Z696 u30 30),(R (R Z6012 u44 44) u108 108),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1934,Z7450,Z1934,Z1934⟩,(R u40 Z2871 40),(R (R Z4276 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5051 u76 76) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z988,Z6713,Z988,Z988⟩,(R Z2184 u108 108),(R u127 Z3166 127)⟩,⟨⟨(R u65 Z221 65),(R (R Z5323 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1375,Z6993,Z1375,Z1375⟩,(R (R Z2501 u104 104) u108 108),Z3452⟩,⟨⟨(R u26 Z469 26),(R Z5755 u102 102),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1789,(R (R (R Z7210 u44 44) u88 88) u108 108),Z1789,Z1789⟩,Z2666,Z3765⟩,⟨⟨(R u15 Z741 15),Z6140,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2024 u104 104),(R Z7510 u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z2961,(R Z4617 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5154 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1048 u22 22),(R (R Z6759 u44 44) u108 108),(R Z1048 u22 22),(R Z1048 u22 22)⟩,Z2295,(R u63 Z3237 63)⟩,⟨⟨(R Z295 u102 102),(R (R Z5359 u22 22) u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1414,Z7051,Z1414,Z1414⟩,(R u113 Z2530 113),Z3519⟩,⟨⟨(R u15 Z531 15),(R Z5795 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u40 Z1830 40),(R (R Z7285 u44 44) u108 108),(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u49 Z2707 49),Z3859⟩,⟨⟨(R u15 Z763 15),Z6288,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z2044 40),(R (R Z7573 u44 44) u108 108),(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z3012,(R (R Z4786 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5199 u22 22) u86 86) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1192,(R (R Z6851 u44 44) u108 108),Z1192,Z1192⟩,Z2355,(R u63 Z3269 63)⟩,⟨⟨Z353,(R (R (R Z5389 u22 22) u86 86) u102 102),Z353,Z353⟩,⟨(R u94 Z1536 94),(R (R Z7102 u44 44) u108 108),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u49 Z2548 49),Z3589⟩,⟨⟨(R u15 Z632 15),Z5833,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1912,Z7360,Z1912,Z1912⟩,(R Z2776 u22 22),(R (R Z3986 u22 22) u86 86)⟩,⟨⟨(R Z887 u22 22),(R (R Z6432 u44 44) u108 108),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2108,(R (R Z7681 u44 44) u108 108),Z2108,Z2108⟩,(R u127 Z3063 127),(R Z4868 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R (R (R Z4949 u22 22) u76 76) u86 86) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z973,Z6628,Z973,Z973⟩,⟨Z2156,(R (R Z7836 u44 44) u108 108),Z2156,Z2156⟩,(R Z3122 u108 108)⟩,⟨⟨Z183,(R Z5295 u120 120),Z183,Z183⟩,⟨(R u26 Z1302 26),Z6929,(R u26 Z1302 26),(R u26 Z1302 26)⟩,Z2397,Z3357⟩,⟨⟨(R u1 Z426 1),(R (R Z5414 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1735,Z7176,Z1735,Z1735⟩,(R u113 Z2624 113),Z3697⟩,⟨⟨(R u94 Z707 94),Z6035,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u40 Z1938 40),Z7486,(R u40 Z1938 40),(R u40 Z1938 40)⟩,(R u40 Z2879 40),(R (R Z4288 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5073 u22 22) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,Z6729,Z1004,Z1004⟩,(R Z2188 u108 108),(R Z3201 u30 30)⟩,⟨⟨(R u65 Z232 65),(R (R Z5340 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1388 u95 95),(R (R Z7011 u44 44) u108 108),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R (R Z2505 u104 104) u108 108),Z3460⟩,⟨⟨(R u26 Z478 26),Z5762,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1812,Z7224,Z1812,Z1812⟩,Z2671,Z3793⟩,⟨⟨(R u79 Z746 79),Z6164,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z2031 40),(R Z7527 u88 88),(R u40 Z2031 40),(R u40 Z2031 40)⟩,(R u26 Z2972 26),(R (R (R Z4735 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5160 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1075,(R (R Z6774 u44 44) u108 108),Z1075,Z1075⟩,Z2339,(R u127 Z3250 127)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z5374 u22 22) u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R Z1444 u76 76) u90 90),Z7067,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,(R u113 Z2534 113),Z3546⟩,⟨⟨(R u79 Z556 79),(R Z5801 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1848,(R Z7308 u88 88),Z1848,Z1848⟩,(R u113 Z2731 113),Z3866⟩,⟨⟨(R u79 Z788 79),Z6348,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 Z2048 40),(R (R Z7626 u44 44) u108 108),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R Z3016 u90 90),(R (R Z4791 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5203 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1205 u22 22),Z6882,(R Z1205 u22 22),(R Z1205 u22 22)⟩,Z2361,(R u127 Z3293 127)⟩,⟨⟨Z365,(R (R (R Z5394 u22 22) u86 86) u120 120),Z365,Z365⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7117,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2569 113),Z3632⟩,⟨⟨(R u79 Z647 79),Z5845,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1920 u102 102),(R (R Z7389 u44 44) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R (R Z2802 u86 86) u102 102) u120 120),(R Z4038 u120 120)⟩,⟨⟨(R Z914 u90 90),(R (R Z6475 u44 44) u108 108),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2115,(R (R Z7743 u44 44) u108 108),Z2115,Z2115⟩,(R Z3092 u44 44),(R Z4874 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5017 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z977,Z6672,Z977,Z977⟩,⟨Z2170,(R (R Z7848 u44 44) u108 108),Z2170,Z2170⟩,(R u63 Z3140 63)⟩,⟨⟨Z190,(R Z5310 u120 120),Z190,Z190⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z6947 u88 88),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,(R u63 (R u15 Z2411 15) 63),Z3378⟩,⟨⟨(R u65 Z441 65),(R (R Z5478 u102 102) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1761 u102 102),Z7185,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u113 Z2635 113),Z3719⟩,⟨⟨(R u94 Z714 94),Z6096,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1942,(R Z7499 u88 88),Z1942,Z1942⟩,(R u49 Z2932 49),(R (R (R Z4301 u22 22) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5080 u22 22) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1011,(R (R Z6743 u44 44) u108 108),Z1011,Z1011⟩,(R Z2212 u44 44),Z3214⟩,⟨⟨Z247,(R (R Z5346 u22 22) u86 86),Z247,Z247⟩,⟨(R Z1393 u95 95),(R (R Z7029 u44 44) u108 108),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u49 Z2521 49),Z3489⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5776 u120 120),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1817,Z7249,Z1817,Z1817⟩,Z2689,Z3800⟩,⟨⟨(R u79 Z751 79),Z6212,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z2035 40),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R u26 Z2984 26),Z4761⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5175 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1168,Z6792,Z1168,Z1168⟩,Z2345,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z5380 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 Z1478 94),(R Z7082 u88 88),(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R u113 Z2540 113),Z3563⟩,⟨⟨(R Z587 u44 44),(R (R Z5808 u102 102) u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7317 u88 88),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u113 Z2739 113),Z3875⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6372 u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2083,Z7648,Z2083,Z2083⟩,(R u63 Z3025 63),(R (R Z4795 u22 22) u86 86)⟩⟩,⟨⟨⟨Z141,(R (R Z5207 u22 22) u86 86),Z141,Z141⟩,⟨(R u26 Z1236 26),Z6891,(R u26 Z1236 26),(R u26 Z1236 26)⟩,Z2365,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u40 Z372 40),(R (R Z5399 u22 22) u86 86),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z7144,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,(R u113 Z2573 113),Z3639⟩,⟨⟨(R u79 Z658 79),(R (R Z5934 u44 44) u108 108),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u40 Z1926 40),Z7395,(R u40 Z1926 40),(R u40 Z1926 40)⟩,Z2806,Z4202⟩,⟨⟨Z940,Z6548,Z940,Z940⟩,⟨Z2131,(R (R Z7754 u44 44) u108 108),Z2131,Z2131⟩,(R Z3096 u44 44),(R Z4898 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5025 u76 76) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z982,(R (R Z6688 u44 44) u108 108),Z982,Z982⟩,Z2180,(R u127 Z3162 127)⟩,⟨⟨Z194,(R (R (R Z5318 u22 22) u86 86) u102 102),Z194,Z194⟩,⟨Z1364,(R Z6956 u88 88),Z1364,Z1364⟩,(R u127 (R u79 Z2443 79) 127),Z3434⟩,⟨⟨(R u65 Z450 65),(R Z5650 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1770,(R (R Z7197 u44 44) u108 108),Z1770,Z1770⟩,Z2655,Z3759⟩,⟨⟨Z719,(R Z6116 u88 88),Z719,Z719⟩,⟨(R u40 Z1978 40),(R Z7504 u88 88),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u113 Z2953 113),(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5086 u22 22) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1019 u88 88),Z6748,(R Z1019 u88 88),(R Z1019 u88 88)⟩,(R Z2237 u108 108),(R u94 Z3222 94)⟩,⟨⟨(R Z272 u22 22),(R (R Z5351 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1404,Z7037,Z1404,Z1404⟩,(R u113 Z2526 113),Z3498⟩,⟨⟨Z512,(R Z5791 u102 102),Z512,Z512⟩,⟨Z1822,Z7269,Z1822,Z1822⟩,(R Z2698 u120 120),Z3823⟩,⟨⟨Z758,Z6232,Z758,Z758⟩,⟨(R u40 Z2040 40),(R Z7544 u88 88),(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3002,Z4776⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5183,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1179 u88 88) u95 95),Z6817,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,Z2350,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 Z1482 94),(R Z7092 u88 88),(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R u49 Z2544 49),Z3572⟩,⟨⟨(R Z591 u44 44),(R Z5813 u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1873,(R (R Z7338 u44 44) u108 108),Z1873,Z1873⟩,Z2753,Z3880⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6396 u88 88),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2095,(R (R Z7673 u44 44) u108 108),Z2095,Z2095⟩,(R u127 Z3050 127),(R Z4804 u102 102)⟩⟩,⟨⟨⟨Z163,(R Z5274 u120 120),Z163,Z163⟩,⟨(R Z1282 u90 90),(R Z6903 u88 88),(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2377,Z3322⟩,⟨⟨(R Z400 u88 88),(R (R Z5404 u22 22) u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7163 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2577 113),Z3651⟩,⟨⟨Z689,(R Z5976 u88 88),Z689,Z689⟩,⟨Z1930,(R Z7407 u88 88),Z1930,Z1930⟩,(R u127 Z2849 127),(R Z4242 u120 120)⟩,⟨⟨Z964,Z6568,Z964,Z964⟩,⟨Z2136,(R (R Z7762 u44 44) u108 108),Z2136,Z2136⟩,Z3108,(R (R (R Z4921 u22 22) u76 76) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z970,(R (R Z6612 u44 44) u108 108),Z970,Z970⟩,⟨Z2146,(R (R Z7808 u44 44) u108 108),Z2146,Z2146⟩,Z3119⟩,⟨⟨Z177,Z5288,Z177,Z177⟩,⟨(R u26 Z1296 26),(R Z6918 u88 88),(R u26 Z1296 26),(R u26 Z1296 26)⟩,Z2390,Z3341⟩,⟨⟨Z406,(R (R Z5411 u22 22) u86 86),Z406,Z406⟩,⟨Z1712,Z7171,Z1712,Z1712⟩,(R u113 Z2621 113),Z3670⟩,⟨⟨(R Z697 u30 30),Z6024,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u40 Z1935 40),Z7452,(R u40 Z1935 40),(R u40 Z1935 40)⟩,Z2872,(R (R (R Z4278 u22 22) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5054 u76 76) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z989,Z6714,Z989,Z989⟩,(R Z2185 u108 108),Z3194⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5324 u22 22) u86 86) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1376,(R (R Z6996 u44 44) u108 108),Z1376,Z1376⟩,(R (R Z2502 u104 104) u108 108),Z3454⟩,⟨⟨(R u26 Z471 26),(R Z5757 u102 102),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1796,(R Z7212 u88 88),Z1796,Z1796⟩,Z2667,Z3769⟩,⟨⟨(R u79 Z742 79),Z6148,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2025 u104 104),(R Z7511 u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z2965,(R Z4620 u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5157 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1071 u86 86),Z6761,(R Z1071 u86 86),(R Z1071 u86 86)⟩,Z2300,(R u63 Z3247 63)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R Z5360 u22 22) u86 86) u120 120),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u96 Z1425 96),Z7058,(R u96 Z1425 96),(R u96 Z1425 96)⟩,(R u113 Z2531 113),Z3524⟩,⟨⟨(R u79 Z550 79),(R Z5797 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u40 Z1831 40),(R (R Z7286 u44 44) u108 108),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u49 Z2718 49),Z3860⟩,⟨⟨(R u15 Z765 15),Z6292,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 Z2045 40),Z7604,(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R Z3013 u90 90),(R (R Z4787 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5200 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1201,(R (R Z6875 u44 44) u108 108),Z1201,Z1201⟩,Z2357,(R u63 Z3270 63)⟩,⟨⟨Z356,(R (R Z5390 u22 22) u86 86),Z356,Z356⟩,⟨(R u96 (R u94 Z1542 94) 96),Z7104,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,(R u49 Z2549 49),Z3593⟩,⟨⟨(R u15 Z634 15),(R Z5835 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1917,Z7361,Z1917,Z1917⟩,(R Z2778 u22 22),(R (R Z3988 u22 22) u86 86)⟩,⟨⟨Z906,Z6444,Z906,Z906⟩,⟨Z2110,Z7683,Z2110,Z2110⟩,Z3071,(R Z4871 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4962 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z974,(R (R Z6656 u44 44) u108 108),Z974,Z974⟩,⟨(R Z2157 u44 44),(R (R Z7844 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R Z3123 u108 108)⟩,⟨⟨Z186,(R Z5300 u120 120),Z186,Z186⟩,⟨(R u26 Z1303 26),Z6930,(R u26 Z1303 26),(R u26 Z1303 26)⟩,(R Z2398 u102 102),Z3359⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5415 u22 22) u86 86) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1736,Z7178,Z1736,Z1736⟩,(R u113 Z2632 113),Z3703⟩,⟨⟨(R u94 Z709 94),Z6052,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u40 Z1939 40),(R Z7489 u88 88),(R u40 Z1939 40),(R u40 Z1939 40)⟩,Z2912,(R (R Z4296 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5075 u22 22) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1005,Z6730,Z1005,Z1005⟩,Z2189,(R Z3203 u30 30)⟩,⟨⟨(R u65 Z233 65),(R (R Z5342 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1389 u95 95),Z7014,(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u49 Z2514 49),Z3463⟩,⟨⟨Z492,Z5764,Z492,Z492⟩,⟨Z1813,Z7225,Z1813,Z1813⟩,Z2673,Z3794⟩,⟨⟨(R u79 Z747 79),Z6168,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z2032 40),(R Z7528 u88 88),(R u40 Z2032 40),(R u40 Z2032 40)⟩,Z2977,(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5161 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,Z6777,Z1129,Z1129⟩,Z2342,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z308 15),(R (R Z5376 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1447,Z7072,Z1447,Z1447⟩,(R u113 Z2535 113),Z3547⟩,⟨⟨(R u79 Z557 79),(R Z5803 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1854,(R Z7310 u88 88),Z1854,Z1854⟩,(R u113 Z2732 113),Z3868⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z6352 u88 88),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u40 Z2049 40),Z7630,(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R Z3017 u90 90),(R (R Z4792 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5204 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1206 u22 22) u32 32),Z6883,(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,Z2362,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u40 Z366 40),(R (R Z5395 u22 22) u86 86),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7132 u44 44) u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2570 113),Z3633⟩,⟨⟨(R u79 Z648 79),Z5848,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1922 u102 102),(R (R Z7390 u44 44) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R (R (R Z2803 u86 86) u102 102) u120 120),(R Z4054 u76 76)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z6476 u44 44) u108 108),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2116,Z7744,Z2116,Z2116⟩,Z3093,Z4879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5018 u76 76) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,(R (R Z6676 u44 44) u108 108),Z979,Z979⟩,Z2171,(R u127 Z3151 127)⟩,⟨⟨(R Z191 u76 76),(R Z5311 u120 120),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R u26 Z1314 26) u30 30),(R Z6949 u88 88),(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,(R u63 (R u15 Z2420 15) 63),Z3380⟩,⟨⟨(R u65 Z446 65),(R Z5506 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1762,Z7186,Z1762,Z1762⟩,(R u113 Z2636 113),Z3724⟩,⟨⟨Z715,Z6100,Z715,Z715⟩,⟨Z1943,(R Z7500 u88 88),Z1943,Z1943⟩,(R u113 Z2946 113),(R (R (R Z4302 u22 22) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5081 u22 22) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1012,Z6745,Z1012,Z1012⟩,(R Z2214 u44 44),(R u94 Z3218 94)⟩,⟨⟨(R Z268 u22 22),(R (R Z5348 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1394,(R (R Z7030 u44 44) u108 108),Z1394,Z1394⟩,(R u49 Z2522 49),Z3491⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5780 u120 120),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1818,(R (R Z7252 u44 44) u108 108),Z1818,Z1818⟩,Z2693,Z3810⟩,⟨⟨(R u79 Z753 79),(R (R Z6213 u44 44) u108 108),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z2036 40),(R Z7535 u88 88),(R u40 Z2036 40),(R u40 Z2036 40)⟩,Z2986,(R (R Z4768 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5176,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1174,(R (R (R Z6801 u44 44) u88 88) u108 108),Z1174,Z1174⟩,Z2347,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 Z1479 94),(R Z7083 u88 88),(R u94 Z1479 94),(R u94 Z1479 94)⟩,Z2541,Z3564⟩,⟨⟨(R Z588 u44 44),(R Z5810 u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1868 u108 108),(R (R Z7327 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u113 Z2743 113),Z3876⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6380 u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2084,Z7650,Z2084,Z2084⟩,(R u63 Z3037 63),(R (R (R Z4796 u22 22) u86 86) u120 120)⟩⟩,⟨⟨⟨Z158,(R Z5244 u120 120),Z158,Z158⟩,⟨(R u26 Z1239 26),(R (R Z6896 u44 44) u108 108),(R u26 Z1239 26),(R u26 Z1239 26)⟩,Z2366,Z3317⟩,⟨⟨(R u40 Z373 40),(R (R (R Z5400 u22 22) u86 86) u120 120),(R u40 Z373 40),(R u40 Z373 40)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7147 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2574 113),Z3641⟩,⟨⟨(R u79 Z659 79),Z5946,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u40 Z1927 40),Z7396,(R u40 Z1927 40),(R u40 Z1927 40)⟩,(R u63 Z2814 63),(R Z4218 u102 102)⟩,⟨⟨Z941,(R (R Z6552 u44 44) u108 108),Z941,Z941⟩,⟨Z2133,(R (R Z7759 u44 44) u108 108),Z2133,Z2133⟩,(R Z3097 u44 44),Z4899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z983,Z6696,Z983,Z983⟩,Z2181,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z200 1),(R (R Z5320 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1366,(R Z6957 u88 88),Z1366,Z1366⟩,(R u127 (R u79 Z2446 79) 127),Z3437⟩,⟨⟨(R u65 Z452 65),(R Z5676 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1771,(R Z7202 u88 88),Z1771,Z1771⟩,Z2656,Z3760⟩,⟨⟨(R u15 Z726 15),Z6120,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 Z1984 40),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R u113 Z2955 113),(R Z4606 u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5087 u22 22) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1022 u88 88),Z6749,(R Z1022 u88 88),(R Z1022 u88 88)⟩,(R Z2238 u108 108),(R u94 Z3223 94)⟩,⟨⟨Z275,(R (R Z5356 u22 22) u86 86),Z275,Z275⟩,⟨(R u26 Z1408 26),(R Z7039 u88 88),(R u26 Z1408 26),(R u26 Z1408 26)⟩,(R u113 Z2527 113),Z3500⟩,⟨⟨(R u15 Z518 15),(R Z5792 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u40 Z1824 40),Z7270,(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R Z2699 u120 120),Z3847⟩,⟨⟨(R u15 Z759 15),Z6256,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z2041 40),(R (R (R Z7558 u44 44) u88 88) u108 108),(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z3003,Z4780⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5190 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z6824 u44 44) u108 108),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,Z2351,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1499 u95 95),(R Z7093 u88 88),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u49 Z2545 49),Z3575⟩,⟨⟨Z618,(R (R Z5814 u102 102) u120 120),Z618,Z618⟩,⟨Z1887,Z7340,Z1887,Z1887⟩,Z2767,Z3881⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6400 u88 88),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2096,(R (R Z7678 u44 44) u108 108),Z2096,Z2096⟩,(R u127 Z3051 127),(R Z4835 u120 120)⟩⟩,⟨⟨⟨Z164,(R Z5277 u102 102),Z164,Z164⟩,⟨(R Z1283 u90 90),Z6907,(R Z1283 u90 90),(R Z1283 u90 90)⟩,Z2380,Z3324⟩,⟨⟨(R Z401 u104 104),(R (R (R Z5405 u22 22) u86 86) u120 120),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7164 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2593,Z3661⟩,⟨⟨(R Z692 u30 30),Z5980,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1931,(R (R Z7429 u44 44) u108 108),Z1931,Z1931⟩,(R u127 Z2850 127),Z4246⟩,⟨⟨Z965,(R (R Z6584 u44 44) u108 108),Z965,Z965⟩,⟨Z2141,Z7764,Z2141,Z2141⟩,Z3110,(R (R Z4934 u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4945 u22 22) u76 76) u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z971,Z6616,Z971,Z971⟩,⟨Z2153,(R (R Z7810 u44 44) u108 108),Z2153,Z2153⟩,(R Z3120 u108 108)⟩,⟨⟨Z179,(R Z5289 u120 120),Z179,Z179⟩,⟨(R u26 Z1297 26),Z6922,(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R Z2395 u102 102),Z3351⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5412 u22 22) u86 86) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1733,(R Z7174 u88 88),Z1733,Z1733⟩,(R u113 Z2622 113),Z3690⟩,⟨⟨(R u94 Z703 94),Z6028,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u40 Z1936 40),(R (R Z7479 u44 44) u108 108),(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u40 Z2875 40),(R (R (R Z4280 u22 22) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5057 u22 22) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z998,Z6721,Z998,Z998⟩,(R Z2186 u108 108),(R Z3199 u30 30)⟩,⟨⟨(R u65 Z226 65),(R (R Z5325 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1377,Z6998,Z1377,Z1377⟩,(R Z2503 u108 108),Z3456⟩,⟨⟨Z472,(R (R Z5758 u102 102) u120 120),Z472,Z472⟩,⟨Z1798,(R Z7214 u88 88),Z1798,Z1798⟩,Z2668,Z3773⟩,⟨⟨(R u79 Z743 79),(R (R Z6152 u44 44) u108 108),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2027 u104 104),(R Z7523 u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z2966,(R Z4637 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5158 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u86 86),Z6762,(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2305,(R u127 Z3248 127)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5361 u22 22) u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u96 Z1427 96),(R (R Z7063 u44 44) u108 108),(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u113 Z2532 113),Z3525⟩,⟨⟨(R u79 Z551 79),(R Z5798 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1834,Z7290,Z1834,Z1834⟩,(R u49 Z2719 49),Z3861⟩,⟨⟨(R u79 Z786 79),(R Z6296 u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 Z2046 40),(R (R Z7624 u44 44) u108 108),(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R Z3014 u90 90),(R (R Z4789 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5201 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z6877 u44 44) u108 108),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,Z2358,(R u63 Z3272 63)⟩,⟨⟨Z359,(R (R Z5391 u22 22) u86 86),Z359,Z359⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z7106,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,(R u49 Z2551 49),Z3613⟩,⟨⟨(R u79 Z645 79),(R Z5840 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1918 u102 102),Z7374,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R (R Z2800 u102 102) u120 120),(R Z4014 u102 102)⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z6447,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z2112,Z7685,Z2112,Z2112⟩,Z3082,(R Z4872 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4988 u76 76) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z975,Z6660,Z975,Z975⟩,⟨Z2168,(R (R Z7846 u44 44) u108 108),Z2168,Z2168⟩,(R u63 Z3127 63)⟩,⟨⟨(R Z188 u76 76),(R Z5304 u120 120),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u26 Z1304 26),Z6936,(R u26 Z1304 26),(R u26 Z1304 26)⟩,(R Z2400 u102 102),Z3372⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5416 u22 22) u86 86) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1737,Z7180,Z1737,Z1737⟩,(R u113 Z2633 113),Z3713⟩,⟨⟨Z710,(R (R Z6084 u44 44) u108 108),Z710,Z710⟩,⟨(R u40 Z1940 40),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u49 Z2920 49),(R (R Z4298 u22 22) u86 86)⟩⟩,⟨⟨⟨Z35,(R (R Z5078 u22 22) u86 86),Z35,Z35⟩,⟨Z1006,Z6731,Z1006,Z1006⟩,Z2204,(R u94 Z3210 94)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1390 u95 95),(R (R Z7027 u44 44) u108 108),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u49 Z2515 49),Z3465⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5765 u120 120),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1814,(R (R Z7233 u44 44) u108 108),Z1814,Z1814⟩,Z2681,Z3795⟩,⟨⟨(R u79 Z748 79),Z6184,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z2033 40),(R Z7529 u88 88),(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R u26 Z2978 26),(R (R Z4748 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5162 u102 102) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1130,Z6778,Z1130,Z1130⟩,Z2343,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z5378 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1469 u30 30),(R (R Z7077 u44 44) u108 108),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u113 Z2537 113),Z3550⟩,⟨⟨(R Z562 u76 76),(R (R Z5804 u102 102) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1860,(R (R (R Z7315 u44 44) u88 88) u108 108),Z1860,Z1860⟩,(R u113 Z2733 113),Z3873⟩,⟨⟨(R u79 Z793 79),(R Z6364 u88 88),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u40 Z2050 40),Z7631,(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z3018,(R (R Z4793 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5205 u22 22) u86 86) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1208 u22 22) u32 32),Z6884,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,Z2363,(R u127 Z3296 127)⟩,⟨⟨(R u40 Z368 40),(R (R Z5396 u22 22) u86 86),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z7134,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,(R u113 Z2571 113),Z3635⟩,⟨⟨(R u79 Z656 79),Z5852,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1923,(R (R Z7391 u44 44) u108 108),Z1923,Z1923⟩,(R (R Z2804 u86 86) u102 102),(R (R Z4190 u22 22) u86 86)⟩,⟨⟨Z917,Z6536,Z917,Z917⟩,⟨Z2125,Z7745,Z2125,Z2125⟩,(R Z3094 u44 44),Z4881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5021 u76 76) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,(R (R Z6680 u44 44) u108 108),Z980,Z980⟩,Z2172,(R u127 Z3152 127)⟩,⟨⟨(R Z192 u76 76),(R (R Z5314 u22 22) u86 86),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1341,(R Z6951 u88 88),Z1341,Z1341⟩,(R u63 (R u15 Z2421 15) 63),Z3432⟩,⟨⟨(R u65 Z447 65),(R Z5621 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1763 u102 102),Z7189,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2645,Z3756⟩,⟨⟨(R u94 Z716 94),Z6108,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1944,(R Z7502 u88 88),Z1944,Z1944⟩,(R u113 Z2947 113),(R (R (R Z4303 u22 22) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5084 u22 22) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1016,Z6746,Z1016,Z1016⟩,Z2230,Z3220⟩,⟨⟨Z269,(R (R (R Z5349 u22 22) u86 86) u120 120),Z269,Z269⟩,⟨(R u26 Z1397 26),Z7034,(R u26 Z1397 26),(R u26 Z1397 26)⟩,(R u49 Z2524 49),Z3495⟩,⟨⟨(R Z510 u90 90),(R Z5783 u120 120),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u40 Z1819 40),Z7254,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R Z2695 u120 120),Z3813⟩,⟨⟨(R u79 Z755 79),(R (R Z6216 u44 44) u108 108),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z2038 40),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z2994,Z4774⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5178,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z6815,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,Z2348,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5383 u22 22) u86 86) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 Z1480 94),(R Z7085 u88 88),(R u94 Z1480 94),(R u94 Z1480 94)⟩,(R u49 Z2542 49),Z3566⟩,⟨⟨(R Z589 u44 44),(R (R Z5811 u102 102) u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1869 u104 104) u108 108),Z7329,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u113 Z2744 113),Z3878⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2086,(R (R Z7655 u44 44) u108 108),Z2086,Z2086⟩,(R u127 Z3045 127),(R (R Z4797 u22 22) u86 86)⟩⟩,⟨⟨⟨Z159,Z5269,Z159,Z159⟩,⟨(R u26 Z1242 26),Z6898,(R u26 Z1242 26),(R u26 Z1242 26)⟩,Z2367,Z3318⟩,⟨⟨Z380,(R (R Z5401 u22 22) u86 86),Z380,Z380⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7158 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2575 113),Z3642⟩,⟨⟨(R u79 Z660 79),Z5960,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u40 Z1928 40),(R Z7399 u88 88),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u127 Z2846 127),Z4230⟩,⟨⟨Z948,Z6556,Z948,Z948⟩,⟨Z2134,(R (R Z7760 u44 44) u108 108),Z2134,Z2134⟩,Z3101,(R Z4901 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5032 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z985,Z6700,Z985,Z985⟩,Z2182,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z201 1),(R (R Z5321 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1369,Z6968,Z1369,Z1369⟩,(R u127 (R u79 Z2447 79) 127),Z3439⟩,⟨⟨Z455,(R Z5753 u102 102),Z455,Z455⟩,⟨Z1783,(R Z7203 u88 88),Z1783,Z1783⟩,Z2664,Z3763⟩,⟨⟨(R u15 Z727 15),Z6132,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2015,(R Z7508 u88 88),Z2015,Z2015⟩,(R u113 Z2956 113),(R (R Z4610 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5124 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1045 u22 22),Z6751,(R Z1045 u22 22),(R Z1045 u22 22)⟩,(R Z2240 u108 108),Z3224⟩,⟨⟨Z284,(R (R Z5357 u22 22) u86 86),Z284,Z284⟩,⟨(R u26 Z1409 26),(R (R Z7048 u44 44) u108 108),(R u26 Z1409 26),(R u26 Z1409 26)⟩,(R u113 Z2528 113),Z3501⟩,⟨⟨(R u15 Z519 15),(R (R Z5793 u102 102) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u40 Z1825 40),(R (R Z7278 u44 44) u108 108),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2700,Z3854⟩,⟨⟨(R u15 Z760 15),(R (R Z6276 u44 44) u108 108),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z2042 40),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z3005,(R Z4781 u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5193 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1188,(R (R Z6843 u44 44) u108 108),Z1188,Z1188⟩,Z2352,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z343 79),(R (R (R (R Z5387 u22 22) u86 86) u102 102) u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z7094 u88 88),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,(R u49 Z2546 49),Z3578⟩,⟨⟨(R u15 Z621 15),(R (R Z5815 u102 102) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1894,(R (R Z7357 u44 44) u108 108),Z1894,Z1894⟩,Z2774,Z3883⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6412,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2104,(R (R Z7679 u44 44) u108 108),Z2104,Z2104⟩,(R u127 Z3056 127),(R Z4859 u102 102)⟩⟩,⟨⟨⟨Z165,(R Z5281 u102 102),Z165,Z165⟩,⟨(R Z1285 u90 90),Z6909,(R Z1285 u90 90),(R Z1285 u90 90)⟩,Z2381,Z3325⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5406 u22 22) u86 86),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7165 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2597 49),Z3663⟩,⟨⟨(R Z694 u30 30),Z5992,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1932,Z7445,Z1932,Z1932⟩,(R u127 Z2852 127),(R (R Z4254 u22 22) u86 86)⟩,⟨⟨Z966,Z6588,Z966,Z966⟩,⟨Z2143,Z7766,Z2143,Z2143⟩,Z3112,(R (R (R Z4937 u22 22) u76 76) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z972,Z6624,Z972,Z972⟩,⟨Z2155,Z7815,Z2155,Z2155⟩,(R Z3121 u108 108)⟩,⟨⟨Z180,Z5294,Z180,Z180⟩,⟨(R u26 Z1298 26),(R (R Z6927 u44 44) u108 108),(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R Z2396 u102 102),Z3352⟩,⟨⟨(R u1 Z424 1),(R (R Z5413 u22 22) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1734,Z7175,Z1734,Z1734⟩,(R u113 Z2623 113),Z3694⟩,⟨⟨(R u94 Z705 94),Z6032,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u40 Z1937 40),(R (R Z7480 u44 44) u108 108),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u40 Z2878 40),(R (R Z4286 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5070 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z999,Z6728,Z999,Z999⟩,Z2187,(R Z3200 u30 30)⟩,⟨⟨(R u65 Z227 65),(R (R Z5326 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1381,Z6999,Z1381,Z1381⟩,(R Z2504 u104 104),Z3458⟩,⟨⟨(R u26 Z475 26),(R Z5760 u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1799,(R (R Z7222 u44 44) u108 108),Z1799,Z1799⟩,Z2670,Z3774⟩,⟨⟨(R u79 Z744 79),Z6156,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2028 u104 104),(R (R (R Z7526 u44 44) u88 88) u108 108),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z2968,(R Z4710 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5159 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1074 u86 86),Z6763,(R Z1074 u86 86),(R Z1074 u86 86)⟩,Z2326,(R u127 Z3249 127)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z5373 u22 22) u86 86) u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u96 Z1438 96),Z7065,(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R u113 Z2533 113),Z3545⟩,⟨⟨(R u79 Z555 79),(R (R Z5799 u102 102) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u40 Z1837 40),Z7291,(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u113 Z2727 113),Z3863⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R Z6332 u44 44) u108 108),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u40 Z2047 40),(R (R Z7625 u44 44) u108 108),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R Z3015 u90 90),(R (R (R Z4790 u22 22) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5202 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1204 u22 22) u32 32),Z6881,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,Z2360,(R u127 Z3291 127)⟩,⟨⟨(R u40 Z360 40),(R (R Z5393 u22 22) u86 86),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7113 u44 44) u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2568 113),Z3620⟩,⟨⟨(R u79 Z646 79),Z5843,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1919 u102 102),(R (R Z7388 u44 44) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R Z2801 u86 86) u120 120),Z4034⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R (R Z6473 u44 44) u108 108),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z2113,(R (R Z7736 u44 44) u108 108),Z2113,Z2113⟩,Z3086,(R (R Z4873 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5013 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z976,Z6668,Z976,Z976⟩,⟨Z2169,(R (R Z7847 u44 44) u108 108),Z2169,Z2169⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z189 u76 76),(R Z5307 u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u26 Z1308 26),Z6944,(R u26 Z1308 26),(R u26 Z1308 26)⟩,Z2401,Z3375⟩,⟨⟨(R u65 Z440 65),(R (R Z5417 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1752,(R (R Z7183 u44 44) u108 108),Z1752,Z1752⟩,(R u113 Z2634 113),Z3716⟩,⟨⟨(R u94 Z711 94),Z6088,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1941,(R Z7498 u88 88),Z1941,Z1941⟩,(R u49 Z2921 49),(R (R Z4300 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1010,Z6735,Z1010,Z1010⟩,(R Z2211 u44 44),(R u94 Z3212 94)⟩,⟨⟨(R u65 Z239 65),(R (R Z5345 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1392 u95 95),(R (R Z7028 u44 44) u108 108),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u49 Z2518 49),Z3488⟩,⟨⟨(R Z507 u76 76),Z5775,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1815,Z7235,Z1815,Z1815⟩,Z2687,Z3799⟩,⟨⟨(R u79 Z750 79),Z6188,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z2034 40),(R Z7530 u88 88),(R u40 Z2034 40),(R u40 Z2034 40)⟩,(R u26 Z2981 26),(R (R Z4752 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5174,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1135,Z6785,Z1135,Z1135⟩,Z2344,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5379 u22 22) u86 86) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1470 u30 30),Z7080,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u113 Z2538 113),Z3551⟩,⟨⟨Z586,(R Z5807 u102 102),Z586,Z586⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z7316 u88 88),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u113 Z2738 113),Z3874⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z6368 u88 88),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u40 Z2053 40),(R (R Z7647 u44 44) u108 108),(R u40 Z2053 40),(R u40 Z2053 40)⟩,(R u63 Z3024 63),(R (R Z4794 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5206 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1235,(R Z6887 u88 88),Z1235,Z1235⟩,Z2364,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u40 Z369 40),(R (R Z5398 u22 22) u86 86),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R u96 (R u94 Z1645 94) 96),Z7135,(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,(R u113 Z2572 113),Z3637⟩,⟨⟨(R u79 Z657 79),(R Z5869 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u40 Z1925 40),Z7394,(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R Z4192 u22 22) u86 86)⟩,⟨⟨Z922,Z6540,Z922,Z922⟩,⟨Z2130,Z7746,Z2130,Z2130⟩,(R Z3095 u44 44),(R Z4886 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5024 u76 76) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z981,(R (R Z6684 u44 44) u108 108),Z981,Z981⟩,Z2179,(R u127 Z3153 127)⟩,⟨⟨(R Z193 u76 76),(R (R Z5317 u22 22) u86 86),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1362,(R (R (R Z6954 u44 44) u88 88) u108 108),Z1362,Z1362⟩,(R u127 (R u79 Z2437 79) 127),Z3433⟩,⟨⟨(R u65 Z449 65),(R Z5640 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1765,Z7192,Z1765,Z1765⟩,Z2647,Z3758⟩,⟨⟨(R u94 Z717 94),Z6112,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1977,(R Z7503 u88 88),Z1977,Z1977⟩,(R u113 Z2952 113),(R (R (R Z4304 u22 22) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5085 u22 22) u86 86) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1018 u88 88),Z6747,(R Z1018 u88 88),(R Z1018 u88 88)⟩,(R Z2236 u108 108),(R u94 Z3221 94)⟩,⟨⟨(R Z270 u22 22),(R (R Z5350 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u26 Z1398 26),Z7035,(R u26 Z1398 26),(R u26 Z1398 26)⟩,(R u113 Z2525 113),Z3496⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5786 u120 120),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1821,Z7255,Z1821,Z1821⟩,(R Z2696 u120 120),Z3817⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z6228,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u40 Z2039 40),(R Z7542 u88 88),(R u40 Z2039 40),(R u40 Z2039 40)⟩,Z2997,(R Z4775 u102 102)⟩⟩,⟨⟨⟨Z88,Z5179,Z88,Z88⟩,⟨(R (R Z1177 u88 88) u95 95),Z6816,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,Z2349,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 Z1481 94),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u49 Z2543 49),Z3569⟩,⟨⟨(R Z590 u44 44),(R Z5812 u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1870 u104 104) u108 108),Z7331,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R u113 Z2745 113),Z3879⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6388 u88 88),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2089,(R (R Z7662 u44 44) u108 108),Z2089,Z2089⟩,(R u127 Z3049 127),(R (R Z4798 u22 22) u86 86)⟩⟩,⟨⟨⟨Z161,Z5273,Z161,Z161⟩,⟨Z1273,Z6901,Z1273,Z1273⟩,Z2375,Z3320⟩,⟨⟨Z390,(R (R Z5402 u22 22) u86 86),Z390,Z390⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7159,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2576 113),Z3644⟩,⟨⟨Z671,Z5963,Z671,Z671⟩,⟨Z1929,(R (R (R Z7406 u44 44) u88 88) u108 108),Z1929,Z1929⟩,(R u127 Z2847 127),Z4238⟩,⟨⟨Z960,Z6564,Z960,Z960⟩,⟨Z2135,(R (R Z7761 u44 44) u108 108),Z2135,Z2135⟩,Z3106,(R (R Z4918 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5033 u76 76) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z986,Z6712,Z986,Z986⟩,(R Z2183 u108 108),(R u127 Z3165 127)⟩,⟨⟨(R u1 Z213 1),(R (R Z5322 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1370,(R (R Z6977 u44 44) u108 108),Z1370,Z1370⟩,(R Z2477 u44 44),Z3451⟩,⟨⟨Z459,(R Z5754 u102 102),Z459,Z459⟩,⟨Z1788,(R Z7205 u88 88),Z1788,Z1788⟩,Z2665,Z3764⟩,⟨⟨(R u15 Z731 15),Z6136,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2016,(R Z7509 u88 88),Z2016,Z2016⟩,(R u113 Z2958 113),(R (R Z4611 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5148 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1046 u22 22),Z6755,(R Z1046 u22 22),(R Z1046 u22 22)⟩,Z2241,(R u63 Z3233 63)⟩,⟨⟨(R Z294 u86 86),(R (R Z5358 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u26 Z1410 26),Z7050,(R u26 Z1410 26),(R u26 Z1410 26)⟩,(R u113 Z2529 113),Z3517⟩,⟨⟨(R u15 Z525 15),(R Z5794 u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1828,(R (R Z7284 u44 44) u108 108),Z1828,Z1828⟩,(R u49 Z2706 49),Z3858⟩,⟨⟨(R u15 Z762 15),Z6280,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 Z2043 40),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u40 Z2043 40),(R u40 Z2043 40)⟩,Z3008,(R (R Z4784 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5198 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1189,Z6847,Z1189,Z1189⟩,Z2353,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z7098,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,(R u49 Z2547 49),Z3579⟩,⟨⟨(R u15 Z622 15),(R Z5832 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1896,Z7359,Z1896,Z1896⟩,(R Z2775 u22 22),Z3886⟩,⟨⟨Z864,Z6428,Z864,Z864⟩,⟨Z2107,(R (R Z7680 u44 44) u108 108),Z2107,Z2107⟩,(R u127 Z3061 127),(R Z4865 u120 120)⟩⟩,⟨⟨⟨Z173,(R (R Z5282 u102 102) u120 120),Z173,Z173⟩,⟨(R Z1286 u90 90),(R (R Z6912 u44 44) u108 108),(R Z1286 u90 90),(R Z1286 u90 90)⟩,Z2386,Z3326⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R (R Z5409 u22 22) u86 86) u120 120),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7166 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2598 49),Z3666⟩,⟨⟨(R Z695 u30 30),Z6008,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1933,(R (R Z7448 u44 44) u108 108),Z1933,Z1933⟩,(R Z2855 u120 120),(R (R Z4274 u22 22) u86 86)⟩,⟨⟨Z967,Z6596,Z967,Z967⟩,⟨Z2144,(R (R Z7788 u44 44) u108 108),Z2144,Z2144⟩,Z3115,(R (R (R Z4942 u22 22) u76 76) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19503 ok19503)
